#!/usr/bin/env python3
"""End-to-end verification suite for HodgeSpanningDescentAssembly.lean (Task 4a)."""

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
ORIG_LEAN = ROOT / "upstream_orig" / "labs" / "wst-hodge-lab" / "lean"
ORIG_DOCS = ROOT / "upstream_orig" / "labs" / "wst-hodge-lab" / "docs"
TARGET_FILE = ROOT / "labs" / "wst-hodge-lab" / "lean" / "HodgeSpanningDescentAssembly.lean"
TEST_LEAN = ROOT / "tests" / "HodgeSpanningDescentAssemblyTest.lean"
PATCH_FILE = ROOT / "wst-spanning-assembly.patch"

DEFAULT_LEAN = Path(r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe")
DEFAULT_LEANCHECKER = Path(r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\leanchecker.exe")
DEFAULT_MATHLIB = Path(r"R:\hodge-work\mathlib-56a00585")
DEFAULT_V_TMP = Path(r"V:\hodge-work\temp")
DEFAULT_R_TMP = Path(r"R:\Temp")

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
    """Prefer V:\\hodge-work\\temp or R:\\Temp on Windows to keep scratch files off C:\\."""
    if os.name == "nt":
        for candidate in (DEFAULT_V_TMP, DEFAULT_R_TMP):
            if candidate.is_dir():
                return str(candidate)
    return None


def is_win32_olean_aslr_textmode_bug(returncode: int, output: str, is_nt: bool | None = None) -> bool:
    """Detect Lean 4.35.0 Windows module.cpp:460 _open_osfhandle(_O_RDONLY) ASLR fallback bug."""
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


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


class TestSpanningAssembly(unittest.TestCase):
    def test_01_upstream_pristine_digests(self) -> None:
        expected_lean = {
            "HodgeSpanning.lean": (2822, "30b1e552b1dd7788de54e969bec482fe21e81de7"),
            "HodgeDescent.lean": (4254, "9f10292e7773a5be8a6a4b633281945123a7b3bf"),
            "HodgeSpanningClosure.lean": (7279, "311700aca7617470a935556092d07b6a2af35ea8"),
            "HodgeGramBlockDet.lean": (10705, "c4fd197c22ec3763e4b7c88295f54d0c1e4f8065"),
            "HodgeSpanningDescentAssembly.lean": (13066, "626fac26c08733f895754f7adfa416410138874c"),
        }
        for fname, (size, blob_sha) in expected_lean.items():
            raw = (ORIG_LEAN / fname).read_bytes()
            self.assertEqual(len(raw), size, fname)
            self.assertEqual(git_blob_sha1(raw), blob_sha, fname)
        doc_raw = (ORIG_DOCS / "SPANNING-DESCENT-FORMAL-OBLIGATION-20261231.md").read_bytes()
        self.assertEqual(len(doc_raw), 24368)
        self.assertEqual(git_blob_sha1(doc_raw), "dcec831474fae61f12834846c60ad3ed64f9ce8d")

    def test_02_token_hygiene_and_wired_finite_layer(self) -> None:
        for path in (TARGET_FILE, TEST_LEAN):
            raw = path.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF line endings found in {path.name}")
            stripped = strip_lean_comments(raw.decode("utf-8"))
            for tok in FORBIDDEN_TOKENS:
                self.assertIsNone(
                    re.search(rf"\b{re.escape(tok)}\b", stripped),
                    f"Forbidden token {tok!r} found in {path.name}",
                )
            self.assertIsNone(
                re.search(r"^\s*axiom\s+", stripped, flags=re.MULTILINE),
                f"Custom axiom declaration found in {path.name}",
            )

        target_code = strip_lean_comments(TARGET_FILE.read_text(encoding="utf-8"))
        m_struct = re.search(
            r"structure\s+SpanningDescentInput\b(.*?)namespace\s+SpanningDescentInput",
            target_code,
            flags=re.S,
        )
        self.assertIsNotNone(m_struct, "SpanningDescentInput structure block not found")
        struct_body = m_struct.group(1)

        # Verify finite properties are NO LONGER assumed as raw struct fields
        for discharged_field in (
            "residue_finrank",
            "period_finrank",
            "residue_independent",
            "quot_prime_support",
        ):
            self.assertIsNone(
                re.search(rf"^\s*{discharged_field}\s*:", struct_body, flags=re.M),
                f"{discharged_field} must be discharged as a theorem, not assumed as a struct field",
            )
            self.assertIsNotNone(
                re.search(rf"\btheorem\s+{discharged_field}\b", target_code),
                f"Missing discharged theorem {discharged_field}",
            )

        # Verify HodgeSpanning + HodgeSpanningClosure + HodgeDescent are genuinely wired
        for wired_sym in (
            "spanningRankTotal",
            "lexSmallerCount",
            "fixedCount",
            "blockDet_product",
            "saturationDisc",
            "discRatio",
            "finite_quotient_trivial",
        ):
            self.assertIn(wired_sym, target_code, f"Expected wired symbol {wired_sym}")

    def test_03_independent_python_certificate_oracle(self) -> None:
        # 1. Census orbit counts on {1..5}^6 with sum 18
        fixed = smaller = greater = 0
        for a0 in range(1, 6):
            for a1 in range(1, 6):
                for a2 in range(1, 6):
                    for a3 in range(1, 6):
                        for a4 in range(1, 6):
                            a5 = 18 - (a0 + a1 + a2 + a3 + a4)
                            if 1 <= a5 <= 5:
                                tup = (a0, a1, a2, a3, a4, a5)
                                neg = tuple(6 - x for x in tup)
                                self.assertEqual(sum(neg), 18)
                                if tup == neg:
                                    fixed += 1
                                elif tup < neg:
                                    smaller += 1
                                else:
                                    greater += 1
        self.assertEqual((fixed, smaller, greater), (1, 875, 875))
        self.assertEqual(smaller + fixed, 876)
        self.assertEqual(smaller * 2 + fixed, 1751)
        self.assertEqual(1001 + 720 + 30, 1751)

        # 2. Parse blockDets from HodgeSpanningClosure.lean and gramSchurDets from HodgeGramBlockDet.lean
        closure_src = (ORIG_LEAN / "HodgeSpanningClosure.lean").read_text(encoding="utf-8")
        m_bd = re.search(r"def\s+blockDets\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", closure_src, re.S)
        self.assertIsNotNone(m_bd)
        block_dets = [int(x.strip()) for x in m_bd.group(1).split(",") if x.strip()]
        self.assertEqual(len(block_dets), 125)
        self.assertTrue(all(0 < d < 109 for d in block_dets))
        self.assertEqual(math.prod(block_dets) % 109, 74)

        gram_src = (ORIG_LEAN / "HodgeGramBlockDet.lean").read_text(encoding="utf-8")
        m_gs = re.search(r"def\s+gramBlockSizes\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", gram_src, re.S)
        m_gd = re.search(r"def\s+gramSchurDets\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", gram_src, re.S)
        self.assertIsNotNone(m_gs)
        self.assertIsNotNone(m_gd)
        gram_sizes = [int(x.strip()) for x in m_gs.group(1).split(",") if x.strip()]
        gram_dets = [int(x.strip()) for x in m_gd.group(1).split(",") if x.strip()]
        self.assertEqual(len(gram_sizes), 125)
        self.assertEqual(sum(gram_sizes), 1751)
        self.assertEqual(len(gram_dets), 125)
        self.assertTrue(all(0 < d < 109 for d in gram_dets))
        self.assertEqual(math.prod(gram_dets) % 109, 62)
        galois_prod = (59 * pow(7, 875, 109)) % 109
        self.assertEqual(galois_prod, 103)
        self.assertEqual((74 * 74 * galois_prod) % 109, 62)

        # 3. Exact saturation discriminant arithmetic
        sat_index = (2 ** 21) * (3 ** 606)
        disc_sat = (2 ** 1698) * (3 ** 1281)
        disc_full = (2 ** 1740) * (3 ** 2493)
        disc_prim = (2 ** 1741) * (3 ** 2494)
        self.assertEqual((sat_index ** 2) * disc_sat, disc_full)
        self.assertEqual(6 * disc_full, disc_prim)
        for bad_prime in (5, 7, 11, 109):
            self.assertNotEqual(disc_prim % bad_prime, 0)

    def test_04_patch_applies_cleanly_to_pristine_upstream(self) -> None:
        self.assertTrue(PATCH_FILE.is_file(), f"Missing patch file {PATCH_FILE}")
        self.assertNotIn(b"\r\n", PATCH_FILE.read_bytes(), "CRLF found in patch file")
        git_exe = shutil.which("git")
        self.assertIsNotNone(git_exe)
        with tempfile.TemporaryDirectory(prefix="spanning-patch-check-", dir=preferred_temp_dir()) as tmp:
            troot = Path(tmp)
            subprocess.run([git_exe, "init"], cwd=troot, check=True, capture_output=True)
            subprocess.run([git_exe, "config", "core.autocrlf", "false"], cwd=troot, check=True, capture_output=True)
            rel = Path("labs/wst-hodge-lab/lean/HodgeSpanningDescentAssembly.lean")
            dest = troot / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes((ORIG_LEAN / "HodgeSpanningDescentAssembly.lean").read_bytes())
            subprocess.run([git_exe, "apply", "--check", str(PATCH_FILE)], cwd=troot, check=True, capture_output=True)
            subprocess.run([git_exe, "apply", str(PATCH_FILE)], cwd=troot, check=True, capture_output=True)
            self.assertEqual(dest.read_bytes(), TARGET_FILE.read_bytes())

    def test_05_win32_olean_aslr_fallback_classifier(self) -> None:
        with tempfile.TemporaryDirectory(prefix="spanning-cls-check-", dir=preferred_temp_dir()) as tmp:
            ok_olean = Path(tmp) / "Sample.olean.private"
            ok_olean.write_bytes(b"\x1a\x0d\x0anonempty")
            empty_olean = Path(tmp) / "Empty.olean"
            empty_olean.write_bytes(b"")
            missing_olean = Path(tmp) / "Missing.olean"

            msg_ok = f"Foo.lean:1:0: error: failed to read file '{ok_olean}'\n"
            self.assertTrue(is_win32_olean_aslr_textmode_bug(1, msg_ok, is_nt=True))
            self.assertFalse(is_win32_olean_aslr_textmode_bug(0, msg_ok, is_nt=True))
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_ok, is_nt=False))
            self.assertFalse(
                is_win32_olean_aslr_textmode_bug(
                    1, f"Foo.lean:1:0: error: failed to read file '{empty_olean}'\n", is_nt=True
                )
            )
            self.assertFalse(
                is_win32_olean_aslr_textmode_bug(
                    1, f"Foo.lean:1:0: error: failed to read file '{missing_olean}'\n", is_nt=True
                )
            )
            self.assertFalse(
                is_win32_olean_aslr_textmode_bug(
                    1, msg_ok + "Foo.lean:12:2: error: type mismatch\n", is_nt=True
                )
            )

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
        with tempfile.TemporaryDirectory(prefix="spanning-s10-qualify-", dir=preferred_temp_dir()) as tmp:
            work = Path(tmp)
            for dep in (
                "HodgeSpanning.lean",
                "HodgeDescent.lean",
                "HodgeSpanningClosure.lean",
                "HodgeGramBlockDet.lean",
            ):
                (work / dep).write_bytes((ORIG_LEAN / dep).read_bytes())
            (work / "HodgeSpanningDescentAssembly.lean").write_bytes(TARGET_FILE.read_bytes())
            (work / "HodgeSpanningDescentAssemblyTest.lean").write_bytes(TEST_LEAN.read_bytes())

            tmp_dir = preferred_temp_dir() or str(work)
            env = {
                **os.environ,
                "ELAN_HOME": str(lean.parents[3]),
                "LEAN_PATH": os.pathsep.join(map(str, [work, *libs])),
                "TEMP": tmp_dir,
                "TMP": tmp_dir,
            }

            expected_audits = {
                "HodgeSpanning": 6,
                "HodgeDescent": 7,
                "HodgeSpanningClosure": 11,
                "HodgeGramBlockDet": 12,
                "HodgeSpanningDescentAssembly": 19,
                "HodgeSpanningDescentAssemblyTest": 17,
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
                if mod in ("HodgeSpanningDescentAssembly", "HodgeSpanningDescentAssemblyTest"):
                    self.assertNotIn("warning:", out, f"Unexpected warning in {mod}:\n{out}")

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
                        f"Multi-line or malformed #print axioms line in {mod}: {line!r}",
                    )
                    axs = (
                        {x.strip() for x in m_single.group(2).split(",") if x.strip()}
                        if m_single.group(2)
                        else set()
                    )
                    self.assertTrue(axs <= PERMITTED_AXIOMS, f"Disallowed axioms {axs} in {mod}")

                r1_tame_audits = {
                    m[1]: (m[3].split(", ") if m[3] else [])
                    for m in re.finditer(
                        r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                        out,
                    )
                }
                self.assertEqual(len(r1_tame_audits), exp_count, f"R1 tame parser mismatch on {mod}")
                self.assertTrue(all(set(x) <= PERMITTED_AXIOMS for x in r1_tame_audits.values()))

            for mod in expected_audits:
                chk, _attempts = run_lean_resilient(
                    [str(leanchecker), "-v", mod],
                    cwd=work,
                    env=env,
                    timeout=300,
                )
                chk_out = chk.stdout + chk.stderr
                self.assertEqual(chk.returncode, 0, f"leanchecker -v {mod} failed:\n{chk_out}")
                self.assertIn(f"replaying {mod}", chk_out)


if __name__ == "__main__":
    unittest.main()
