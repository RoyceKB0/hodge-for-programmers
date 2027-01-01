#!/usr/bin/env python3
"""End-to-end verification suite for CB1-finite carrier & 154/154 Tame DFT Blocks (Task 5)."""

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
ORIG = ROOT / "upstream_orig" / "labs" / "wst-hodge-lab"
TARGET_SKELETON = ROOT / "labs" / "wst-hodge-lab" / "lean" / "drafts" / "HodgeChowBettiSexticSkeleton.lean"
TARGET_QUALIFIER = ROOT / "labs" / "wst-hodge-lab" / "src" / "qualify_tame_blocks.py"
LEDGER_154 = ROOT / "labs" / "wst-hodge-lab" / "witnesses" / "tame-blocks-154-qualification.json"
RECEIPT_P2 = ROOT / "labs" / "wst-hodge-lab" / "witnesses" / "tame-blocks-p2-receipt.json"
RECEIPT_P3 = ROOT / "labs" / "wst-hodge-lab" / "witnesses" / "tame-blocks-p3-receipt.json"
TEST_LEAN = ROOT / "tests" / "HodgeCB1TameTest.lean"
PATCH_FILE = ROOT / "wst-cb1-tame.patch"

DEFAULT_LEAN = Path(r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe")
DEFAULT_LEANCHECKER = Path(r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\leanchecker.exe")
DEFAULT_MATHLIB = Path(r"R:\hodge-work\mathlib-56a00585")
DEFAULT_V_TMP = Path(r"V:\hodge-work\temp")
DEFAULT_R_TMP = Path(r"R:\Temp")

PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

_OLEAN_READ_ERR_RE = re.compile(
    r"error: failed to read file '([^']+\.olean(?:\.server|\.private)?)'"
)
_SINGLE_LINE_AUDIT_RE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
)


def preferred_temp_dir() -> str | None:
    if os.name == "nt":
        for candidate in (DEFAULT_V_TMP, DEFAULT_R_TMP):
            if candidate.is_dir():
                return str(candidate)
    return None


def git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def is_win32_olean_aslr_textmode_bug(returncode: int, output: str) -> bool:
    if os.name != "nt" or returncode == 0:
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


def py_row_check(p: int, n: int, trace: list[tuple[int, tuple[int, int]]], i: int, r: tuple[int, int]) -> bool:
    """Exact Python BitVec oracle of WST.Hodge.PackedRowTrace.rowCheck."""
    mask = (1 << n) - 1
    r0, r1 = r[0] & mask, r[1] & mask
    if p == 2:
        if r1 != 0:
            return False
    else:
        if (r0 & r1) != 0:
            return False

    def coeff(a: tuple[int, int], idx: int) -> int:
        return ((a[0] >> idx) & 1) + 2 * ((a[1] >> idx) & 1)

    def scale(c: int, a: tuple[int, int]) -> tuple[int, int]:
        if c == 0:
            return (0, 0)
        if c == 1:
            return a
        return (a[1], a[0])

    def plus(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        if p == 2:
            return ((a[0] ^ b[0]) & mask, 0)
        a0 = (~(a[0] | a[1])) & mask
        b0 = (~(b[0] | b[1])) & mask
        c0 = ((a0 & b[0]) | (a[0] & b0) | (a[1] & b[1])) & mask
        c1 = ((a0 & b[1]) | (a[1] & b0) | (a[0] & b[0])) & mask
        return (c0, c1)

    cur = (r0, r1)
    for j, pr_raw in trace:
        pr = (pr_raw[0] & mask, pr_raw[1] & mask)
        v = coeff(cur, j)
        if i == j:
            if v == 0 or v >= p:
                return False
            if scale(v, cur) != pr:
                return False
            cur = pr
        else:
            cur = plus(cur, scale((p - v) % p, pr))
    return cur == (1 << i, 0)


def parse_tame_block_lean(text: str) -> tuple[int, int, list[tuple[int, tuple[int, int]]], list[tuple[int, tuple[int, int]]]]:
    m_dim = re.search(r"def\s+trace\s*:\s*Trace\s+(\d+)\s*:=\s*\[(.*?)\]\s*def\s+rows", text, re.S)
    m_rows = re.search(r"def\s+rows\s*:\s*List\s*\(Fin\s+\d+\s*×\s*Row\s+\d+\)\s*:=\s*\[(.*?)\]\s*theorem", text, re.S)
    m_p = re.search(r"rowCheck\s+(\d+)\s+trace", text)
    assert m_dim and m_rows and m_p
    n = int(m_dim.group(1))
    p = int(m_p.group(1))
    item_re = re.compile(r"\((\d+),\s*\((\d+),\s*(\d+)\)\)")
    trace = [(int(a), (int(b), int(c))) for a, b, c in item_re.findall(m_dim.group(2))]
    rows = [(int(a), (int(b), int(c))) for a, b, c in item_re.findall(m_rows.group(1))]
    return p, n, trace, rows


class TestCB1AndTameBlocks(unittest.TestCase):
    def test_01_upstream_pristine_digests_and_154_block_sources(self) -> None:
        expected = {
            "lean/drafts/HodgeChowBettiSexticSkeleton.lean": (9185, "02331f14971c2b42c8317e73ce26ddd60fe90c68"),
            "src/qualify_tame_blocks.py": (4261, "85ded38e3ff8d243de2b1f4faaf066c66ea4c0c7"),
            "lean/HodgePackedAtom.lean": (1143, "3cea3775c35c9c3377ac07dff0aa42e1b4a46860"),
            "lean/HodgePackedRowTrace.lean": (2011, "42b8bdde0dba909ff0be55f44a8d2da0a1ba61d6"),
            "lean/HodgeTameManifestSelectors.lean": (39832, "2ebdc7db2f915595675ae3bfb1dc4854724e2420"),
            "lean/HodgeTameSourceDescriptorRegistry.lean": (40202, "77dbeebeb09f474170757832663aea030cb5d5a1"),
            "witnesses/tame-block-lean-manifest.json": (106350, "9e16580a19ed76f26c524fdf7a1679e32c0f0e2c"),
        }
        for rel, (size, blob_sha) in expected.items():
            raw = (ORIG / rel).read_bytes()
            self.assertEqual(len(raw), size, rel)
            self.assertEqual(git_blob_sha1(raw), blob_sha, rel)

        manifest = json.loads((ORIG / "witnesses/tame-block-lean-manifest.json").read_bytes())
        self.assertEqual(len(manifest["modules"]), 154)
        gen_dir = ORIG / "lean" / "tame-blocks-generated"
        for rec in manifest["modules"]:
            f = gen_dir / rec["source"]
            self.assertTrue(f.is_file(), rec["source"])
            self.assertEqual(sha256_bytes(f.read_bytes()), rec["source_sha256"], rec["source"])

    def test_02_token_hygiene_and_cb1_finite_carrier_discipline(self) -> None:
        for p in (TARGET_SKELETON, TARGET_QUALIFIER, TEST_LEAN, LEDGER_154, RECEIPT_P2, RECEIPT_P3):
            raw = p.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF in {p.name}")
            self.assertTrue(raw.endswith(b"\n"), f"Missing trailing newline in {p.name}")

        test_stripped = strip_lean_comments(TEST_LEAN.read_text(encoding="utf-8"))
        for tok in ("sorry", "admit", "native_decide", "sorryAx", "ofReduceBool", "unsafe"):
            self.assertIsNone(re.search(rf"\b{tok}\b", test_stripped), f"Forbidden {tok} in {TEST_LEAN.name}")

        skel_text = TARGET_SKELETON.read_text(encoding="utf-8")
        self.assertIn("abbrev NamedCycleCarrier : Type := Fin 2293 →₀ ℤ", skel_text)
        # Split before §4 explicit classical S1..S4 placeholders and confirm 0 sorry in §§1-3b!
        before_s1s4, s1s4_tail = skel_text.split("## §4. The geometric instantiation gaps", 1)
        before_stripped = strip_lean_comments(before_s1s4)
        for tok in ("sorry", "admit", "native_decide", "sorryAx", "ofReduceBool", "unsafe"):
            self.assertIsNone(
                re.search(rf"\b{tok}\b", before_stripped),
                f"Forbidden {tok} found in proved §§1-3b of HodgeChowBettiSexticSkeleton.lean",
            )
        tail_stripped = strip_lean_comments(s1s4_tail)
        self.assertEqual(len(re.findall(r"\bsorry\b", tail_stripped)), 4)

    def test_03_full_154_tame_ledger_and_bitvec_row_trace_oracle(self) -> None:
        ledger = json.loads(LEDGER_154.read_text(encoding="utf-8"))
        p2_rec = json.loads(RECEIPT_P2.read_text(encoding="utf-8"))
        p3_rec = json.loads(RECEIPT_P3.read_text(encoding="utf-8"))
        manifest = json.loads((ORIG / "witnesses/tame-block-lean-manifest.json").read_text(encoding="utf-8"))

        self.assertTrue(ledger["all_qualified"])
        self.assertEqual(ledger["total_blocks"], 154)
        self.assertEqual(ledger["prime2_blocks"], 122)
        self.assertEqual(ledger["prime3_blocks"], 32)
        self.assertEqual(ledger["qualified_blocks"], 154)
        self.assertEqual(ledger["sorryAx_count"], 0)
        self.assertEqual(ledger["native_decide_count"], 0)
        self.assertTrue(p2_rec["qualified_shard"])
        self.assertTrue(p3_rec["qualified_shard"])

        dim_p2 = dim_p3 = 0
        for rec, mrec in zip(ledger["modules"], manifest["modules"], strict=True):
            self.assertEqual(rec["source"], mrec["source"])
            self.assertEqual(rec["source_sha256"], mrec["source_sha256"])
            self.assertEqual(rec["returncode"], 0)
            self.assertTrue(rec["qualified"])
            self.assertEqual(rec["leanchecker_rc"], 0)
            self.assertTrue(rec["olean_sha256"] and len(rec["olean_sha256"]) == 64)
            self.assertNotIn("sorryAx", rec["output"])
            self.assertNotIn("Lean.ofReduceBool", rec["output"])
            self.assertEqual(len(rec["axioms"]), 2)
            for axs in rec["axioms"].values():
                self.assertTrue(set(axs) <= PERMITTED_AXIOMS)
            if rec["prime"] == 2:
                dim_p2 += rec["dimension"]
            else:
                dim_p3 += rec["dimension"]
        # Both CRT+5-axis DFT block decompositions partition all 1,751 primitive characters!
        self.assertEqual(dim_p2, 1751)
        self.assertEqual(dim_p3, 1751)

        # Independent Python BitVec rowCheck oracle on smallest + largest blocks at p=2 and p=3
        gen_dir = ORIG / "lean" / "tame-blocks-generated"
        for sample_name in (
            "TameP2Block000.lean",
            "TameP2Block120.lean",
            "TameP3Block000.lean",
            "TameP3Block031.lean",
        ):
            p, n, trace, rows = parse_tame_block_lean((gen_dir / sample_name).read_text(encoding="utf-8"))
            self.assertEqual([idx for idx, _ in rows], list(range(n)))
            for idx, r in rows:
                self.assertTrue(py_row_check(p, n, trace, idx, r), f"Oracle failed on {sample_name} row {idx}")
            # Tamper first pivot row and confirm rejection
            bad_pivot = (trace[0][0], (trace[0][1][0] ^ 1, trace[0][1][1]))
            bad_trace = [bad_pivot, *trace[1:]]
            self.assertFalse(
                all(py_row_check(p, n, bad_trace, idx, r) for idx, r in rows),
                f"Tampered pivot was not rejected on {sample_name}",
            )

    def test_04_patch_applies_cleanly_to_pristine_upstream(self) -> None:
        self.assertTrue(PATCH_FILE.is_file())
        self.assertNotIn(b"\r\n", PATCH_FILE.read_bytes())
        git_exe = shutil.which("git")
        self.assertIsNotNone(git_exe)
        with tempfile.TemporaryDirectory(prefix="cb1-patch-check-", dir=preferred_temp_dir()) as tmp:
            troot = Path(tmp)
            subprocess.run([git_exe, "init"], cwd=troot, check=True, capture_output=True)
            subprocess.run([git_exe, "config", "core.autocrlf", "false"], cwd=troot, check=True, capture_output=True)
            for rel in (
                Path("labs/wst-hodge-lab/lean/drafts/HodgeChowBettiSexticSkeleton.lean"),
                Path("labs/wst-hodge-lab/src/qualify_tame_blocks.py"),
            ):
                dst = troot / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((ROOT / "upstream_orig" / rel).read_bytes())
            subprocess.run([git_exe, "apply", "--check", str(PATCH_FILE)], cwd=troot, check=True, capture_output=True)
            subprocess.run([git_exe, "apply", str(PATCH_FILE)], cwd=troot, check=True, capture_output=True)
            self.assertEqual(
                (troot / "labs/wst-hodge-lab/lean/drafts/HodgeChowBettiSexticSkeleton.lean").read_bytes(),
                TARGET_SKELETON.read_bytes(),
            )
            self.assertEqual(
                (troot / "labs/wst-hodge-lab/src/qualify_tame_blocks.py").read_bytes(),
                TARGET_QUALIFIER.read_bytes(),
            )

    def test_05_qualify_tame_blocks_live_parallel_shards_and_error_bounds(self) -> None:
        lean = Path(os.environ.get("LEAN_EXE", str(DEFAULT_LEAN)))
        self.assertTrue(lean.is_file(), f"Lean 4.35.0 not found at {lean}")
        spec = importlib.util.spec_from_file_location("qualify_tame_blocks", TARGET_QUALIFIER)
        assert spec and spec.loader
        qmod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(qmod)

        gen_no_manifest = ORIG / "lean" / "tame-blocks-generated"
        self.assertFalse((gen_no_manifest / "manifest.json").exists())

        with tempfile.TemporaryDirectory(prefix="tame-live-shard-", dir=preferred_temp_dir()) as tmp:
            tdir = Path(tmp)
            # Boundary / error checks
            with self.assertRaises(ValueError):
                qmod.run(lean, ORIG, gen_no_manifest, tdir / "bad_jobs0", 2, 0, 1, jobs=0)
            with self.assertRaises(ValueError):
                qmod.run(lean, ORIG, gen_no_manifest, tdir / "bad_jobs5", 2, 0, 1, jobs=5)
            with self.assertRaises(ValueError):
                qmod.run(lean, ORIG, gen_no_manifest, tdir / "bad_range", 2, 3, 2, jobs=1)

            # Live parallel qualification directly against manifest-less tame-blocks-generated dir
            rep2 = qmod.run(lean, ORIG, gen_no_manifest, tdir / "p2_shard", 2, start=0, stop=3, jobs=2, timeout=120)
            self.assertTrue(rep2["qualified_shard"])
            self.assertEqual(len(rep2["modules"]), 5)  # 2 core + 3 blocks
            self.assertNotIn(b"\r\n", (tdir / "p2_shard" / "receipt.json").read_bytes())

            rep3 = qmod.run(lean, ORIG, gen_no_manifest, tdir / "p3_shard", 3, start=0, stop=2, jobs=2, timeout=120)
            self.assertTrue(rep3["qualified_shard"])
            self.assertEqual(len(rep3["modules"]), 4)  # 2 core + 2 blocks
            self.assertNotIn(b"\r\n", (tdir / "p3_shard" / "receipt.json").read_bytes())

    def test_06_lean_compile_cb1_finite_carrier_and_leanchecker(self) -> None:
        lean = Path(os.environ.get("LEAN_EXE", str(DEFAULT_LEAN)))
        leanchecker = Path(os.environ.get("LEANCHECKER_EXE", str(DEFAULT_LEANCHECKER)))
        mproj = Path(os.environ.get("MATHLIB_PROJECT", str(DEFAULT_MATHLIB)))
        self.assertTrue(lean.is_file())
        self.assertTrue(leanchecker.is_file())
        libs = [
            mproj / ".lake" / "build" / "lib" / "lean",
            *sorted(mproj.glob(".lake/packages/*/.lake/build/lib/lean")),
        ]
        with tempfile.TemporaryDirectory(prefix="cb1-lean-qualify-", dir=preferred_temp_dir()) as tmp:
            work = Path(tmp)
            tmp_dir = preferred_temp_dir() or str(work)
            (work / "HodgeChowBettiSexticSkeleton.lean").write_bytes(TARGET_SKELETON.read_bytes())

            # 1. Standalone compile of HodgeChowBettiSexticSkeleton against Mathlib ONLY
            env_standalone = {
                **os.environ,
                "ELAN_HOME": str(lean.parents[3]),
                "LEAN_PATH": os.pathsep.join(map(str, libs)),
                "TEMP": tmp_dir,
                "TMP": tmp_dir,
            }
            p_skel, _ = run_lean_resilient(
                [
                    str(lean),
                    "-o",
                    str(work / "HodgeChowBettiSexticSkeleton.olean"),
                    str(work / "HodgeChowBettiSexticSkeleton.lean"),
                ],
                cwd=work,
                env=env_standalone,
                timeout=240,
            )
            out_skel = p_skel.stdout + p_skel.stderr
            self.assertEqual(p_skel.returncode, 0, out_skel)
            self.assertNotIn("sorryAx", out_skel)
            self.assertNotIn("Lean.ofReduceBool", out_skel)
            skel_audits = [
                ln
                for ln in out_skel.splitlines()
                if "depends on axioms" in ln or "does not depend on any axioms" in ln
            ]
            self.assertEqual(len(skel_audits), 18, out_skel)
            for ln in skel_audits:
                m = _SINGLE_LINE_AUDIT_RE.match(ln)
                self.assertIsNotNone(m, f"Wrapped audit line: {ln!r}")
                axs = {x.strip() for x in m.group(2).split(",") if x.strip()} if m.group(2) else set()
                self.assertTrue(axs <= PERMITTED_AXIOMS, f"Disallowed axioms {axs} in {ln}")

            # 2. Full registry + tame-block integration test compile & leanchecker
            for core_f in (
                "HodgePackedAtom.lean",
                "HodgePackedRowTrace.lean",
                "HodgeTameManifestSelectors.lean",
                "HodgeTameSourceDescriptorRegistry.lean",
            ):
                (work / core_f).write_bytes((ORIG / "lean" / core_f).read_bytes())
            for blk_f in ("TameP2Block000.lean", "TameP3Block000.lean"):
                (work / blk_f).write_bytes((ORIG / "lean" / "tame-blocks-generated" / blk_f).read_bytes())
            (work / "HodgeCB1TameTest.lean").write_bytes(TEST_LEAN.read_bytes())

            env_full = {
                **env_standalone,
                "LEAN_PATH": os.pathsep.join(map(str, [work, *libs])),
            }
            chain = [
                "HodgePackedAtom",
                "HodgePackedRowTrace",
                "TameP2Block000",
                "TameP3Block000",
                "HodgeTameManifestSelectors",
                "HodgeTameSourceDescriptorRegistry",
                "HodgeCB1TameTest",
            ]
            for mod in chain:
                proc, _ = run_lean_resilient(
                    [str(lean), "-o", str(work / f"{mod}.olean"), str(work / f"{mod}.lean")],
                    cwd=work,
                    env=env_full,
                    timeout=240,
                )
                out = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 0, f"{mod} failed:\n{out}")
                self.assertNotIn("sorryAx", out, mod)
                self.assertNotIn("Lean.ofReduceBool", out, mod)
                if mod == "HodgeCB1TameTest":
                    self.assertNotIn("warning:", out, out)
                    t_audits = [
                        ln
                        for ln in out.splitlines()
                        if "depends on axioms" in ln or "does not depend on any axioms" in ln
                    ]
                    self.assertEqual(len(t_audits), 10, out)
                    for ln in t_audits:
                        m = _SINGLE_LINE_AUDIT_RE.match(ln)
                        self.assertIsNotNone(m, ln)
                        axs = {x.strip() for x in m.group(2).split(",") if x.strip()} if m.group(2) else set()
                        self.assertTrue(axs <= PERMITTED_AXIOMS)

            all_mods = ["HodgeChowBettiSexticSkeleton", *chain]
            chk, _ = run_lean_resilient(
                [str(leanchecker), "-v", *all_mods],
                cwd=work,
                env=env_full,
                timeout=300,
            )
            chk_out = chk.stdout + chk.stderr
            self.assertEqual(chk.returncode, 0, chk_out)
            for mod in all_mods:
                self.assertIn(f"replaying {mod}", chk_out)


if __name__ == "__main__":
    unittest.main()
