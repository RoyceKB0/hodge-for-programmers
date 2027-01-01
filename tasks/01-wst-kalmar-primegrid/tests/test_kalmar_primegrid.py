#!/usr/bin/env python3
"""End-to-end verification suite for HodgeKalmarPrimeGridTarget.lean."""

import hashlib
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
ORIG_DRAFTS = ROOT / "upstream_orig" / "labs" / "wst-hodge-lab" / "lean" / "drafts"
TARGET_FILE = ROOT / "labs" / "wst-hodge-lab" / "lean" / "drafts" / "HodgeKalmarPrimeGridTarget.lean"
TEST_LEAN = ROOT / "tests" / "HodgeKalmarPrimeGridTest.lean"
PATCH_FILE = ROOT / "wst-kalmar-primegrid.patch"

DEFAULT_LEAN = Path(r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe")
DEFAULT_LEANCHECKER = Path(r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\leanchecker.exe")
DEFAULT_MATHLIB = Path(r"R:\hodge-work\mathlib-56a00585")
DEFAULT_V_TMP = Path(r"V:\hodge-work\temp")
DEFAULT_RAMDISK_TMP = Path(r"R:\Temp")

PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "native_decide",
    "sorryAx",
    "ofReduceBool",
    "implemented_by",
    "csimp",
    "extern",
    "unsafe",
)

_OLEAN_READ_ERR_RE = re.compile(
    r"error: failed to read file '([^']+\.olean(?:\.server|\.private)?)'"
)
_SINGLE_LINE_AUDIT_RE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
)


def preferred_temp_dir() -> str | None:
    """Prefer V:\\hodge-work\\temp or R:\\Temp on Windows so scratch builds avoid C:\\."""
    if os.name == "nt":
        for candidate in (DEFAULT_V_TMP, DEFAULT_RAMDISK_TMP):
            if candidate.is_dir():
                return str(candidate)
    return None


def is_win32_olean_aslr_textmode_bug(returncode: int, output: str, is_nt: bool | None = None) -> bool:
    """Detect Lean 4.35.0 Windows module.cpp:460 _open_osfhandle(_O_RDONLY) ASLR fallback bug.

    On Windows x86_64 Lean 4.35.0, `lean_compacted_region_read` opens the fallback CRT
    descriptor without `_O_BINARY`. When one of ~28,000 `MapViewOfFileEx(..., base_addr)`
    calls under `import Mathlib` collides with a per-process ASLR heap/thread-stack region,
    Lean falls back to `readn(fd, buffer, size)` in CRT text mode, truncates on `0x1A` / CRLF,
    and emits `error: failed to read file '<path>.olean*'`. Retrying is valid if and only if
    that is the sole error in output and the referenced `.olean*` file exists and is non-empty.
    """
    if is_nt is None:
        is_nt = os.name == "nt"
    if not is_nt or returncode == 0:
        return False
    error_lines = [ln for ln in output.splitlines() if ": error:" in ln]
    if len(error_lines) != 1:
        return False
    m = _OLEAN_READ_ERR_RE.search(error_lines[0])
    if not m:
        return False
    olean_path = Path(m.group(1))
    return olean_path.is_file() and olean_path.stat().st_size > 0


def run_lean_resilient(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout: int = 300,
    max_attempts: int = 8,
) -> tuple[subprocess.CompletedProcess[str], int]:
    """Run lean/leanchecker, retrying only on verified Win32 ASLR .olean fallback collisions."""
    for attempt in range(1, max_attempts + 1):
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        out = proc.stdout + proc.stderr
        if proc.returncode == 0 or not is_win32_olean_aslr_textmode_bug(proc.returncode, out):
            return proc, attempt
    return proc, max_attempts


def git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def euler_totient(n: int) -> int:
    if n <= 0:
        return 0
    result = n
    p = 2
    x = n
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


class KalmarRecurrenceOracle:
    """Exact memoized reference implementation of WST.Hodge.KalmarTwist.eval."""

    def __init__(self, z: int) -> None:
        self.z = z
        self._memo = {0: 0, 1: 1}
        self._phi: dict[int, int] = {}

    def phi(self, d: int) -> int:
        if d not in self._phi:
            self._phi[d] = euler_totient(d)
        return self._phi[d]

    def eval(self, n: int) -> int:
        if n in self._memo:
            return self._memo[n]
        acc = 0
        d = 2
        while d * d <= n:
            if n % d == 0:
                acc += self.z * self.phi(d) * self.eval(n // d)
                other = n // d
                if other != d and other > 1:
                    acc += self.z * self.phi(other) * self.eval(n // other)
            d += 1
        acc += self.z * self.phi(n) * self.eval(1)
        self._memo[n] = acc
        return acc


class TestKalmarPrimeGrid(unittest.TestCase):
    def test_01_upstream_pristine_digests(self) -> None:
        expected = {
            "HodgeKalmarTwistedRecurrence.lean": (7033, "b7a5d1a4da69c03b2571ec069794629ef1546497"),
            "HodgeKalmarBoundaryConvolution.lean": (7373, "5367d58e41550b15834a2a666d82afd78e8cb6c5"),
            "HodgeKalmarPrimeGridCandidate.lean": (2378, "8289419017342809e11af6d2cc6e42d5fadc1f02"),
            "HodgeKalmarPrimeGridTarget.lean": (895, "adbc52fc51694f465a7230bb94a1ea997dd89519"),
        }
        for fname, (size, blob_sha) in expected.items():
            raw = (ORIG_DRAFTS / fname).read_bytes()
            self.assertEqual(len(raw), size, fname)
            self.assertEqual(git_blob_sha1(raw), blob_sha, fname)

    def test_02_token_hygiene_and_definition_preservation(self) -> None:
        for path in (TARGET_FILE, TEST_LEAN):
            raw = path.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF line endings found in {path.name}")
            text = raw.decode("utf-8")
            for tok in FORBIDDEN_TOKENS:
                self.assertNotIn(tok, text, f"Forbidden token {tok!r} found in {path.name}")
            self.assertIsNone(
                re.search(r"^\s*axiom\s+", text, flags=re.MULTILINE),
                f"Custom axiom declaration found in {path.name}",
            )
        orig_text = (ORIG_DRAFTS / "HodgeKalmarPrimeGridTarget.lean").read_text(encoding="utf-8")
        target_text = TARGET_FILE.read_text(encoding="utf-8")
        def_snippet = (
            "def signedEvalPrimeGridTarget\n"
            "    (K : ℕ → ℤ) (p q i j : ℕ) : Prop :=\n"
            "  K (p ^ i * q ^ j) =\n"
            "    (if i = 0 then (1 : ℤ) else 1 - (p : ℤ)) *\n"
            "    (if j = 0 then (1 : ℤ) else 1 - (q : ℤ))"
        )
        self.assertIn(def_snippet, orig_text)
        self.assertIn(def_snippet, target_text)

    def test_03_exact_recurrence_oracle_on_conductor_pairs_and_edge_cases(self) -> None:
        oracle = KalmarRecurrenceOracle(-1)
        self.assertEqual(oracle.eval(0), 0)
        self.assertEqual(oracle.eval(1), 1)
        prime_pairs = [
            (2, 3), (2, 5), (2, 7), (2, 11), (2, 19),
            (3, 7), (3, 19), (5, 7), (5, 11),
            (17, 19), (97, 101),
        ]
        checked = 0
        for p, q in prime_pairs:
            self.assertEqual(math.gcd(p, q), 1)
            i = 0
            while p ** i <= 200000:
                j = 0
                while (p ** i) * (q ** j) <= 200000:
                    lhs = oracle.eval((p ** i) * (q ** j))
                    rhs = (1 if i == 0 else 1 - p) * (1 if j == 0 else 1 - q)
                    self.assertEqual(lhs, rhs, f"Mismatch at p={p}, q={q}, i={i}, j={j}")
                    if i <= 4 and j <= 4:
                        conv = 0
                        for a in range(i + 1):
                            for b in range(j + 1):
                                conv += oracle.phi((p ** a) * (q ** b)) * oracle.eval(
                                    (p ** (i - a)) * (q ** (j - b))
                                )
                        expected_delta = 1 if (i == 0 and j == 0) else 0
                        self.assertEqual(conv, expected_delta)
                    checked += 1
                    j += 1
                i += 1
        self.assertGreater(checked, 450)
        # Hypothesis-sharpness negative checks
        self.assertNotEqual(oracle.eval(2 ** 1 * 2 ** 1), (1 - 2) * (1 - 2))
        self.assertNotEqual(oracle.eval(1 ** 1 * 2 ** 1), (1 - 1) * (1 - 2))
        self.assertNotEqual(oracle.eval(6 ** 1 * 5 ** 0), (1 - 6) * 1)
        oracle_unsigned = KalmarRecurrenceOracle(1)
        self.assertEqual(oracle_unsigned.eval(6), 6)
        self.assertNotEqual(oracle_unsigned.eval(2 ** 1 * 3 ** 1), (1 - 2) * (1 - 3))

    def test_04_patch_applies_cleanly_to_pristine_upstream(self) -> None:
        self.assertTrue(PATCH_FILE.is_file(), f"Missing patch file {PATCH_FILE}")
        self.assertNotIn(b"\r\n", PATCH_FILE.read_bytes(), "CRLF found in patch file")
        git_exe = shutil.which("git")
        self.assertIsNotNone(git_exe)
        with tempfile.TemporaryDirectory(prefix="kalmar-patch-check-", dir=preferred_temp_dir()) as tmp:
            troot = Path(tmp)
            subprocess.run([git_exe, "init"], cwd=troot, check=True, capture_output=True)
            subprocess.run(
                [git_exe, "config", "core.autocrlf", "false"],
                cwd=troot,
                check=True,
                capture_output=True,
            )
            rel = Path("labs/wst-hodge-lab/lean/drafts/HodgeKalmarPrimeGridTarget.lean")
            dest = troot / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes((ORIG_DRAFTS / "HodgeKalmarPrimeGridTarget.lean").read_bytes())
            subprocess.run(
                [git_exe, "apply", "--check", str(PATCH_FILE)],
                cwd=troot,
                check=True,
                capture_output=True,
            )
            subprocess.run(
                [git_exe, "apply", str(PATCH_FILE)],
                cwd=troot,
                check=True,
                capture_output=True,
            )
            self.assertEqual(dest.read_bytes(), TARGET_FILE.read_bytes())

    def test_05_win32_olean_aslr_fallback_classifier(self) -> None:
        with tempfile.TemporaryDirectory(prefix="kalmar-cls-check-", dir=preferred_temp_dir()) as tmp:
            ok_olean = Path(tmp) / "Sample.olean.private"
            ok_olean.write_bytes(b"\x1a\x0d\x0anonempty")
            empty_olean = Path(tmp) / "Empty.olean"
            empty_olean.write_bytes(b"")
            missing_olean = Path(tmp) / "Missing.olean"

            msg_ok = f"Foo.lean:1:0: error: failed to read file '{ok_olean}'\n"
            self.assertTrue(is_win32_olean_aslr_textmode_bug(1, msg_ok, is_nt=True))
            self.assertFalse(is_win32_olean_aslr_textmode_bug(0, msg_ok, is_nt=True))
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_ok, is_nt=False))

            msg_empty = f"Foo.lean:1:0: error: failed to read file '{empty_olean}'\n"
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_empty, is_nt=True))

            msg_missing = f"Foo.lean:1:0: error: failed to read file '{missing_olean}'\n"
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_missing, is_nt=True))

            msg_real_err = msg_ok + "Foo.lean:12:2: error: type mismatch\n"
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_real_err, is_nt=True))

    def test_06_lean_compile_r1_parser_compat_and_full_leanchecker(self) -> None:
        lean = Path(os.environ.get("LEAN_EXE", str(DEFAULT_LEAN)))
        leanchecker = Path(os.environ.get("LEANCHECKER_EXE", str(DEFAULT_LEANCHECKER)))
        mproj = Path(os.environ.get("MATHLIB_PROJECT", str(DEFAULT_MATHLIB)))
        self.assertTrue(lean.is_file(), f"Lean binary not found at {lean}")
        self.assertTrue(leanchecker.is_file(), f"leanchecker not found at {leanchecker}")
        libs = [
            mproj / ".lake" / "build" / "lib" / "lean",
            *sorted(mproj.glob(".lake/packages/*/.lake/build/lib/lean")),
        ]
        self.assertTrue(
            any((p / "Mathlib.olean").is_file() for p in libs),
            f"Mathlib.olean not found under {mproj}",
        )
        with tempfile.TemporaryDirectory(prefix="kalmar-bridge-qualify-", dir=preferred_temp_dir()) as tmp:
            work = Path(tmp)
            for dep in (
                "HodgeKalmarTwistedRecurrence.lean",
                "HodgeKalmarPrimeGridCandidate.lean",
                "HodgeKalmarBoundaryConvolution.lean",
            ):
                (work / dep).write_bytes((ORIG_DRAFTS / dep).read_bytes())
            (work / "HodgeKalmarPrimeGridTarget.lean").write_bytes(TARGET_FILE.read_bytes())
            (work / "HodgeKalmarPrimeGridTest.lean").write_bytes(TEST_LEAN.read_bytes())

            tmp_dir = preferred_temp_dir() or str(work)
            env = {
                **os.environ,
                "ELAN_HOME": str(lean.parents[3]),
                "LEAN_PATH": os.pathsep.join(map(str, [work, *libs])),
                "TEMP": tmp_dir,
                "TMP": tmp_dir,
            }

            expected_audits = {
                "HodgeKalmarTwistedRecurrence": 4,
                "HodgeKalmarPrimeGridCandidate": 0,
                "HodgeKalmarBoundaryConvolution": 7,
                "HodgeKalmarPrimeGridTarget": 4,
                "HodgeKalmarPrimeGridTest": 15,
            }
            for mod, exp_count in expected_audits.items():
                proc, _attempts = run_lean_resilient(
                    [str(lean), "-o", str(work / f"{mod}.olean"), str(work / f"{mod}.lean")],
                    cwd=work,
                    env=env,
                    timeout=300,
                )
                out = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 0, f"{mod} failed:\n{out}")
                self.assertTrue((work / f"{mod}.olean").is_file(), f"Missing {mod}.olean")
                self.assertNotIn("sorryAx", out, mod)
                self.assertNotIn("Lean.ofReduceBool", out, mod)
                self.assertNotIn("declaration uses 'sorry'", out, mod)
                if mod in ("HodgeKalmarPrimeGridTarget", "HodgeKalmarPrimeGridTest"):
                    self.assertNotIn("warning:", out, f"Unexpected warning in {mod}:\n{out}")

                # 1. Strict line-by-line single-line audit accounting (no wrapped/skipped lines)
                audit_lines = [
                    line
                    for line in out.splitlines()
                    if "depends on axioms" in line or "does not depend on any axioms" in line
                ]
                self.assertEqual(len(audit_lines), exp_count, f"{mod} audits:\n{out}")
                for line in audit_lines:
                    m_single = _SINGLE_LINE_AUDIT_RE.match(line)
                    self.assertIsNotNone(
                        m_single,
                        f"Multi-line or malformed #print axioms line in {mod}: {line!r}\nFull:\n{out}",
                    )
                    axs = (
                        {x.strip() for x in m_single.group(2).split(",") if x.strip()}
                        if m_single.group(2)
                        else set()
                    )
                    self.assertTrue(axs <= PERMITTED_AXIOMS, f"Disallowed axioms {axs} in {mod}")

                # 2. Exact compatibility check with R1 tools/run_bridge_lean.py parser
                r1_bridge_matches = [
                    re.search(r"\[([^\]]*)\]", line)
                    for line in audit_lines
                    if "depends on axioms" in line
                ]
                r1_bridge_clean = all(
                    m is not None
                    and {x.strip() for x in m.group(1).split(",") if x.strip()} <= PERMITTED_AXIOMS
                    for m in r1_bridge_matches
                )
                self.assertTrue(r1_bridge_clean, f"R1 run_bridge_lean.py parser rejected {mod}:\n{out}")

                # 3. Exact compatibility check with R1 src/qualify_tame_blocks.py parser
                r1_tame_audits = {
                    m[1]: (m[3].split(", ") if m[3] else [])
                    for m in re.finditer(
                        r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                        out,
                    )
                }
                self.assertEqual(len(r1_tame_audits), exp_count, f"R1 tame parser mismatch on {mod}")
                self.assertTrue(
                    all(set(x) <= PERMITTED_AXIOMS for x in r1_tame_audits.values()),
                    f"R1 qualify_tame_blocks.py parser rejected {mod}: {r1_tame_audits}",
                )

            # Replay every compiled Kalmar module in dependency order with `leanchecker -v`
            for mod in expected_audits:
                chk, _attempts = run_lean_resilient(
                    [str(leanchecker), "-v", mod],
                    cwd=work,
                    env=env,
                    timeout=300,
                )
                chk_out = chk.stdout + chk.stderr
                self.assertEqual(
                    chk.returncode,
                    0,
                    f"leanchecker -v {mod} failed:\n{chk_out}",
                )
                self.assertIn(f"replaying {mod}", chk_out, f"Missing replay confirmation for {mod}")


if __name__ == "__main__":
    unittest.main()
