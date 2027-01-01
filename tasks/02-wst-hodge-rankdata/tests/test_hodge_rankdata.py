#!/usr/bin/env python3
"""Comprehensive verification suite for the core Lean 4 Init-only `rfl` refactor
of `labs/wst-hodge-lab/lean/HodgeRankData.lean` and `labs/wst-hodge-lab/tools/run_geometry.py`.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import io
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

BASE_DIR = pathlib.Path(__file__).resolve().parents[1]
LEAN_REL = pathlib.Path("labs/wst-hodge-lab/lean/HodgeRankData.lean")
TOOL_REL = pathlib.Path("labs/wst-hodge-lab/tools/run_geometry.py")
REFACTORED_LEAN = BASE_DIR / LEAN_REL
REFACTORED_TOOL = BASE_DIR / TOOL_REL
UPSTREAM_LEAN = BASE_DIR / "upstream_orig" / LEAN_REL
UPSTREAM_TOOL = BASE_DIR / "upstream_orig" / TOOL_REL
COMPAT_TEST_LEAN = BASE_DIR / "tests" / "HodgeRankDataCompatTest.lean"

sys.path.insert(0, str(REFACTORED_TOOL.parent))
import run_geometry as rg  # noqa: E402


EXPECTED_ZERO_AXIOM_LINES = [
    "'WST.Hodge.RankData.blocksNonzero' does not depend on any axioms",
    "'WST.Hodge.RankData.blockRankTotal' does not depend on any axioms",
    "'WST.Hodge.RankData.blockCount' does not depend on any axioms",
]

_UPSTREAM_BLOCK_RE = re.compile(
    r"^⟨(\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(\d+)⟩$"
)


def _find_lean_435() -> pathlib.Path:
    candidates = [
        os.environ.get("LEAN435_BIN", ""),
        r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe",
        str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"),
        str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe"),
        r"V:\elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe",
    ]
    for c in candidates:
        if c and pathlib.Path(c).is_file():
            return pathlib.Path(c)
    raise RuntimeError("Lean 4.35.0 binary not found")


def _find_lean_433_optional() -> pathlib.Path | None:
    candidates = [
        os.environ.get("LEAN433_BIN", ""),
        r"V:\elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe",
        r"R:\hodge-work\elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe",
        str(pathlib.Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"),
    ]
    for c in candidates:
        if c and pathlib.Path(c).is_file():
            return pathlib.Path(c)
    return None


def _scratch_root() -> pathlib.Path | None:
    for candidate in (pathlib.Path(r"V:\hodge-work\temp"), pathlib.Path(r"R:\Temp")):
        if candidate.is_dir():
            return candidate
    return None


def _build_self_contained_876_witness() -> dict[str, object]:
    """Deterministically reconstruct a canonical 876-block witness JSON payload from UPSTREAM_LEAN."""
    orig_src = UPSTREAM_LEAN.read_text(encoding="utf-8")
    blocks_json: list[dict[str, object]] = []
    orbit_counter = 0
    for line in orig_src.splitlines():
        s = line.strip().rstrip(",")
        if not s.startswith("⟨"):
            continue
        m = _UPSTREAM_BLOCK_RE.match(s)
        assert m is not None, f"Unexpected upstream Block line: {s!r}"
        dim = int(m.group(1))
        a, bb, c, e = int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
        den = int(m.group(6))
        orbit = [[orbit_counter + k] for k in range(dim)]
        orbit_counter += dim
        if dim == 1:
            g00 = Fraction(a, den)
            gram = [[str(g00)]]
            det = str(g00)
        else:
            g00, g01, g10, g11 = Fraction(a, den), Fraction(bb, den), Fraction(c, den), Fraction(e, den)
            gram = [[str(g00), str(g01)], [str(g10), str(g11)]]
            det = str(Fraction(a * e - bb * c, den * den))
        blocks_json.append({"orbit": orbit, "gram": gram, "determinant": det})
    assert len(blocks_json) == 876 and orbit_counter == 1751
    result_obj = {"rational_blocks": {"blocks": blocks_json}}
    res_sha = rg.sha(rg.canon(result_obj))
    return {"claim_id": "synthetic_876_witness", "result": result_obj, "result_sha256": res_sha}


class TestHodgeRankDataSourcePurity(unittest.TestCase):
    """Static source, declaration-inventory, and line-ending checks on HodgeRankData.lean."""

    def test_init_only_zero_imports_and_zero_banned_tactics(self) -> None:
        for path in (REFACTORED_LEAN, REFACTORED_TOOL):
            raw = path.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"Expected LF-only line endings in {path.name}")
        src = REFACTORED_LEAN.read_text(encoding="utf-8")
        non_comment_lines = [
            line.split("--")[0]
            for line in src.splitlines()
            if not line.lstrip().startswith("--")
        ]
        code_only = "\n".join(non_comment_lines)

        self.assertIsNone(
            re.search(r"^\s*import\b", code_only, re.MULTILINE),
            "HodgeRankData.lean must be pure Init (zero imports)",
        )
        for banned in (
            "native_decide",
            "ofReduceBool",
            "sorry",
            "sorryAx",
            "admit",
            "axiom ",
            "maxRecDepth",
            "maxHeartbeats",
        ):
            self.assertNotIn(banned, code_only, f"Banned token {banned!r} found in HodgeRankData.lean")

    def test_public_declaration_inventory_preserved(self) -> None:
        src = REFACTORED_LEAN.read_text(encoding="utf-8")
        public_decls: list[tuple[str, str]] = []
        private_decls: list[tuple[str, str]] = []
        for line in src.splitlines():
            s = line.strip()
            m_priv = re.match(r"^private\s+(def|theorem|structure)\s+([A-Za-z0-9_.']+)", s)
            if m_priv:
                private_decls.append((m_priv.group(1), m_priv.group(2)))
                continue
            m_pub = re.match(r"^(def|theorem|structure)\s+([A-Za-z0-9_.']+)", s)
            if m_pub:
                public_decls.append((m_pub.group(1), m_pub.group(2)))

        self.assertEqual(
            public_decls,
            [
                ("structure", "Block"),
                ("def", "Block.valid"),
                ("def", "blocks"),
                ("theorem", "blocksNonzero"),
                ("theorem", "blockRankTotal"),
                ("theorem", "blockCount"),
            ],
        )
        # 3 combinators + 14 leaf chunks * (1 def + 3 thms) + 12 internal binary-tree nodes * (1 def + 3 thms)
        self.assertEqual(len(private_decls), 3 + 14 * 4 + 12 * 4)


class TestLeanKernelVerification(unittest.TestCase):
    """Deep kernel verification under Lean 4.35.0 (primary) and Lean 4.33.1 (port check)."""

    def test_lean_435_direct_and_olean_and_compat_consumer(self) -> None:
        lean435 = _find_lean_435()
        ver = subprocess.check_output([str(lean435), "--version"], text=True, encoding="utf-8").strip()
        self.assertIn("4.35.0", ver)

        with tempfile.TemporaryDirectory(prefix="rankdata-435-", dir=_scratch_root()) as tmp:
            work = pathlib.Path(tmp)
            lean_file = work / "HodgeRankData.lean"
            compat_file = work / "HodgeRankDataCompatTest.lean"
            lean_file.write_bytes(REFACTORED_LEAN.read_bytes())
            compat_file.write_bytes(COMPAT_TEST_LEAN.read_bytes())

            # 1. Direct `lean HodgeRankData.lean` acceptance check:
            r_plain = subprocess.run(
                [str(lean435), str(lean_file)],
                cwd=str(work),
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_plain.returncode, 0, f"lean HodgeRankData.lean failed:\n{r_plain.stdout}\n{r_plain.stderr}")
            self.assertEqual(r_plain.stderr.strip(), "")
            self.assertEqual(r_plain.stdout.strip().splitlines(), EXPECTED_ZERO_AXIOM_LINES)

            # 2. `.olean` compilation + downstream consumer import check:
            env = {**os.environ, "LEAN_PATH": str(work)}
            r_olean = subprocess.run(
                [str(lean435), "-o", str(work / "HodgeRankData.olean"), str(lean_file)],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_olean.returncode, 0)
            self.assertEqual(r_olean.stdout.strip().splitlines(), EXPECTED_ZERO_AXIOM_LINES)

            r_compat = subprocess.run(
                [str(lean435), "-o", str(work / "HodgeRankDataCompatTest.olean"), str(compat_file)],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_compat.returncode, 0, f"Compat consumer failed:\n{r_compat.stdout}\n{r_compat.stderr}")
            self.assertEqual(r_compat.stderr.strip(), "")
            compat_lines = r_compat.stdout.strip().splitlines()
            for thm in (
                "checkBlocksNonzeroSig",
                "checkBlockRankTotalSig",
                "checkBlockCountSig",
                "blocks_eq_upstreamFlatBlocks",
            ):
                self.assertIn(
                    f"'WST.Hodge.RankDataCompatTest.{thm}' does not depend on any axioms",
                    compat_lines,
                )

            # 3. Private helper encapsulation check: downstream consumer cannot access private chunk00 or tree_0_0
            for hidden in ("chunk00", "tree_0_0", "all_append_true"):
                priv_probe = work / f"PrivateLeak_{hidden}.lean"
                priv_probe.write_text(
                    f"import HodgeRankData\n#check WST.Hodge.RankData.{hidden}\n",
                    encoding="utf-8",
                )
                r_priv = subprocess.run(
                    [str(lean435), str(priv_probe)],
                    cwd=str(work),
                    env=env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertNotEqual(r_priv.returncode, 0, f"Private {hidden} unexpectedly leaked to consumer")

    def test_lean_433_backward_compatibility(self) -> None:
        lean433 = _find_lean_433_optional()
        if lean433 is None:
            self.skipTest("Lean 4.33.1 not installed")
        with tempfile.TemporaryDirectory(prefix="rankdata-433-", dir=_scratch_root()) as tmp:
            work = pathlib.Path(tmp)
            lean_file = work / "HodgeRankData.lean"
            compat_file = work / "HodgeRankDataCompatTest.lean"
            lean_file.write_bytes(REFACTORED_LEAN.read_bytes())
            compat_file.write_bytes(COMPAT_TEST_LEAN.read_bytes())
            env = {**os.environ, "LEAN_PATH": str(work)}

            r1 = subprocess.run(
                [str(lean433), "-o", str(work / "HodgeRankData.olean"), str(lean_file)],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r1.returncode, 0, f"Lean 4.33.1 failed:\n{r1.stdout}\n{r1.stderr}")
            self.assertEqual(r1.stdout.strip().splitlines(), EXPECTED_ZERO_AXIOM_LINES)

            r2 = subprocess.run(
                [str(lean433), "-o", str(work / "HodgeRankDataCompatTest.olean"), str(compat_file)],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r2.returncode, 0, f"Lean 4.33.1 compat failed:\n{r2.stdout}\n{r2.stderr}")


class TestGeneratorEdgeCasesAndAdversarialRejections(unittest.TestCase):
    """Test run_geometry.py synchronization, boundaries, 12,800-block scaling, main(), and tampered rejections."""

    def test_generator_matches_checked_in_lean_and_witness(self) -> None:
        orig_src = UPSTREAM_LEAN.read_text(encoding="utf-8")
        entries = []
        for line in orig_src.splitlines():
            s = line.strip().rstrip(",")
            if s.startswith("⟨"):
                m = re.match(r"^⟨(\d+),", s)
                assert m is not None
                entries.append((int(m.group(1)), s))
        self.assertEqual(len(entries), 876)
        generated = rg.format_rankdata_lean(entries, chunk_size=64)
        self.assertEqual(generated.encode("utf-8"), REFACTORED_LEAN.read_bytes())

        # Unconditional self-contained 876-block witness verification (zero dependency on volatile R:\):
        w_payloads = [_build_self_contained_876_witness()]
        witness_copy = pathlib.Path(r"R:\hodge-work\rankdata-test\witness_317b.json")
        if witness_copy.is_file():
            w_payloads.append(json.loads(witness_copy.read_text(encoding="utf-8")))

        for w_data in w_payloads:
            with tempfile.TemporaryDirectory(prefix="rg-mock-", dir=_scratch_root()) as tmp:
                mock_root = pathlib.Path(tmp)
                (mock_root / "results").mkdir()
                (mock_root / "witnesses").mkdir()
                claim_id = str(w_data["claim_id"])
                (mock_root / "witnesses" / f"{claim_id}.json").write_text(
                    json.dumps(w_data), encoding="utf-8"
                )
                (mock_root / "results" / "latest.json").write_text(
                    json.dumps(
                        {
                            "lanes": [
                                {
                                    "lane": "cycle-intersection",
                                    "claim_id": claim_id,
                                    "result_sha256": w_data["result_sha256"],
                                }
                            ]
                        }
                    ),
                    encoding="utf-8",
                )
                old_root = rg.ROOT
                try:
                    rg.ROOT = mock_root
                    gen_code, _, res_sha = rg.rankdata()
                finally:
                    rg.ROOT = old_root
                self.assertEqual(res_sha, w_data["result_sha256"])
                self.assertEqual(gen_code.encode("utf-8"), REFACTORED_LEAN.read_bytes())

    def test_boundary_and_large_scale_chunks_compile_zero_axioms_on_lean_435(self) -> None:
        lean435 = _find_lean_435()
        b2 = (2, "⟨2, 2, 1, 1, 2, 6⟩")
        b1 = (1, "⟨1, -3, 0, 0, 0, 4⟩")
        cases = [
            ("empty_0", []),
            ("singleton_1", [b1]),
            ("exact_chunk_64", [b2] * 63 + [b1]),
            ("two_chunks_65", [b2] * 64 + [b1]),
            ("three_chunks_odd_130", [b2] * 129 + [b1]),
            ("large_scale_200_chunks_12800", [b2] * (199 * 64 + 63) + [b1]),
        ]
        with tempfile.TemporaryDirectory(prefix="rankdata-bounds-", dir=_scratch_root()) as tmp:
            work = pathlib.Path(tmp)
            for name, entries in cases:
                code = rg.format_rankdata_lean(entries, chunk_size=64)
                f = work / f"{name}.lean"
                f.write_bytes(code.encode("utf-8"))
                res = subprocess.run(
                    [str(lean435), str(f)],
                    cwd=str(work),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertEqual(res.returncode, 0, f"Case {name} failed:\n{res.stdout}\n{res.stderr}")
                self.assertEqual(res.stdout.strip().splitlines(), EXPECTED_ZERO_AXIOM_LINES)

    def test_run_geometry_main_end_to_end_and_adversarial_failures(self) -> None:
        lean435 = _find_lean_435()
        w_data = _build_self_contained_876_witness()
        claim_id = str(w_data["claim_id"])

        with tempfile.TemporaryDirectory(prefix="rg-main-e2e-", dir=_scratch_root()) as tmp:
            base = pathlib.Path(tmp)
            mock_root = base / "labs" / "wst-hodge-lab"
            for sub in ("lean", "tools", "results", "witnesses"):
                (mock_root / sub).mkdir(parents=True)
            proj = base / "campaign" / "wst435" / "proj435"
            lib = proj / ".lake" / "build" / "lib" / "lean"
            lib.mkdir(parents=True)
            (lib / "Mathlib.olean").write_bytes(b"stub")
            (proj / "lake-manifest.json").write_text('{"version": 1}\n', encoding="utf-8")

            shutil.copy2(REFACTORED_TOOL, mock_root / "tools" / "run_geometry.py")
            # Seed HodgeRankData.lean with stale upstream native_decide version to verify overwrite:
            shutil.copy2(UPSTREAM_LEAN, mock_root / "lean" / "HodgeRankData.lean")
            (mock_root / "witnesses" / f"{claim_id}.json").write_text(json.dumps(w_data), encoding="utf-8")
            (mock_root / "results" / "latest.json").write_text(
                json.dumps(
                    {
                        "lanes": [
                            {
                                "lane": "cycle-intersection",
                                "claim_id": claim_id,
                                "result_sha256": w_data["result_sha256"],
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            # Stub sibling modules (including UTF-8 «prodSym_∏» and standard-axiom check):
            for mod in rg.FILES:
                (mock_root / "lean" / f"{mod}.lean").write_text(
                    f"namespace WST.{mod}\n"
                    "def «prodSym_∏» : Nat := 1\n"
                    "theorem ok_thm : «prodSym_∏» = 1 := rfl\n"
                    "#check «prodSym_∏»\n"
                    "#print axioms ok_thm\n"
                    f"end WST.{mod}\n",
                    encoding="utf-8",
                )

            old_state = (rg.ROOT, rg.PROJECT, rg.LEAN, list(sys.argv))
            try:
                rg.ROOT = mock_root
                rg.PROJECT = proj
                rg.LEAN = lean435
                sys.argv = ["run_geometry.py"]

                # 1. First run regenerates HodgeRankData.lean and passes all 4 modules:
                buf1 = io.StringIO()
                with redirect_stdout(buf1):
                    rc1 = rg.main()
                self.assertEqual(rc1, 0, f"rg.main() failed:\n{buf1.getvalue()}")
                self.assertEqual((mock_root / "lean" / "HodgeRankData.lean").read_bytes(), REFACTORED_LEAN.read_bytes())

                receipt_path = mock_root / "results" / "geometry-lean-latest.json"
                self.assertTrue(receipt_path.is_file())
                rep = json.loads(receipt_path.read_text(encoding="utf-8"))
                self.assertEqual(rep["status"], "passed")
                self.assertEqual(
                    sorted(rep["source_hashes"].keys()),
                    sorted(
                        [
                            "tools/run_geometry.py",
                            "lean/HodgeRankData.lean",
                            "lean/HodgeGeometry.lean",
                            "lean/HodgeProjectors.lean",
                            "lean/HodgeSchemeBridge.lean",
                        ]
                    ),
                )
                self.assertTrue((mock_root / "results" / f"geometry-lean-{rep['key']}.json").is_file())

                # 2. Second run without --force hits deterministic cache:
                buf2 = io.StringIO()
                with redirect_stdout(buf2):
                    rc2 = rg.main()
                self.assertEqual(rc2, 0)
                self.assertIn(f"GEOMETRY_CACHE_PASSED {rep['key']}", buf2.getvalue())

                # 3. Run with --force rebuilds cleanly:
                sys.argv = ["run_geometry.py", "--force"]
                buf3 = io.StringIO()
                with redirect_stdout(buf3):
                    rc3 = rg.main()
                self.assertEqual(rc3, 0)
                self.assertIn("GEOMETRY_STATUS passed", buf3.getvalue())

                # 4. Adversarial failure: nonstandard custom axiom in HodgeSchemeBridge must fail!
                (mock_root / "lean" / "HodgeSchemeBridge.lean").write_text(
                    "axiom fakeBridgeAxiom : 1 = 1\n"
                    "theorem bad_bridge : 1 = 1 := fakeBridgeAxiom\n"
                    "#print axioms bad_bridge\n",
                    encoding="utf-8",
                )
                sys.argv = ["run_geometry.py"]
                buf4 = io.StringIO()
                with redirect_stdout(buf4):
                    rc4 = rg.main()
                self.assertEqual(rc4, 1)
                rep_bad = json.loads(receipt_path.read_text(encoding="utf-8"))
                self.assertEqual(rep_bad["status"], "failed")
                self.assertEqual(rep_bad["modules"]["HodgeRankData"]["status"], "passed")
                self.assertEqual(rep_bad["modules"]["HodgeSchemeBridge"]["status"], "failed")
            finally:
                rg.ROOT, rg.PROJECT, rg.LEAN, sys.argv = old_state

    def test_adversarial_tampered_blocks_rejected_by_lean_435_kernel(self) -> None:
        lean435 = _find_lean_435()
        good = (2, "⟨2, 2, 1, 1, 2, 6⟩")
        bad_blocks = [
            ("zero_den", (2, "⟨2, 2, 1, 1, 2, 0⟩")),
            ("dim1_zero_a", (1, "⟨1, 0, 0, 0, 0, 6⟩")),
            ("dim2_zero_det", (2, "⟨2, 4, 6, 2, 3, 6⟩")),
            ("invalid_dim0", (0, "⟨0, 2, 1, 1, 2, 6⟩")),
            ("invalid_dim3", (3, "⟨3, 2, 1, 1, 2, 6⟩")),
        ]
        with tempfile.TemporaryDirectory(prefix="rankdata-tamper-", dir=_scratch_root()) as tmp:
            work = pathlib.Path(tmp)
            for label, bad in bad_blocks:
                # Place tampered block in second chunk (index 64) of a 66-block multi-chunk file
                entries = [good] * 64 + [bad, good]
                code = rg.format_rankdata_lean(entries, chunk_size=64)
                f = work / f"tamper_{label}.lean"
                f.write_bytes(code.encode("utf-8"))
                res = subprocess.run(
                    [str(lean435), str(f)],
                    cwd=str(work),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertNotEqual(res.returncode, 0, f"Tampered case {label} unexpectedly compiled!")

            # Tamper claimed rank total (1751 -> 1750) and claimed count (876 -> 875) on real 876-block file:
            real_code = REFACTORED_LEAN.read_text(encoding="utf-8")
            bad_rank_file = work / "tamper_rank_1750.lean"
            bad_rank_file.write_text(
                real_code.replace("foldl (· + ·) 0 = 1751", "foldl (· + ·) 0 = 1750"),
                encoding="utf-8",
            )
            r_bad_rank = subprocess.run(
                [str(lean435), str(bad_rank_file)],
                cwd=str(work),
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertNotEqual(r_bad_rank.returncode, 0, "Tampered rank 1750 unexpectedly compiled!")

            bad_cnt_file = work / "tamper_count_875.lean"
            bad_cnt_file.write_text(
                real_code.replace("blocks.length = 876", "blocks.length = 875"),
                encoding="utf-8",
            )
            r_bad_cnt = subprocess.run(
                [str(lean435), str(bad_cnt_file)],
                cwd=str(work),
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertNotEqual(r_bad_cnt.returncode, 0, "Tampered count 875 unexpectedly compiled!")

    def test_generator_python_validation_errors(self) -> None:
        for bad_cs in (0, -5, True, 64.0, "64"):
            with self.assertRaises(ValueError):
                rg.format_rankdata_lean([], chunk_size=bad_cs)  # type: ignore[arg-type]
        for bad_entry in [
            (-1, "⟨1, 1, 0, 0, 0, 1⟩"),
            (True, "⟨1, 1, 0, 0, 0, 1⟩"),
            (1, ""),
            (1, "   "),
            (2, "⟨2, 2, 1, 1, 2, 6⟩,"),  # trailing comma
            (2, "⟨1, 1, 0, 0, 0, 6⟩"),  # dim mismatch (2 vs 1)
            (2, "⟨2, 2, 1, 1, 2, -6⟩"),  # negative Nat denominator
            (2, "⟨2, 2, 1, 1, 2⟩"),  # wrong arity (5 instead of 6)
            (2, "⟨2, 2, 1, 1, 2, 6⟩]\naxiom pwn : False"),  # code injection attempt
            [2, "⟨2, 2, 1, 1, 2, 6⟩"],  # list instead of 2-tuple
            (2,),  # wrong tuple length
        ]:
            with self.assertRaises(ValueError, msg=f"Failed to reject {bad_entry!r}"):
                rg.format_rankdata_lean([bad_entry])  # type: ignore[list-item]

    def test_patches_apply_cleanly_to_upstream_baseline(self) -> None:
        full_patch = BASE_DIR / "wst-hodge-rankdata.patch"
        lean_only_patch = BASE_DIR / "HodgeRankData-only.patch"
        self.assertTrue(full_patch.is_file(), "wst-hodge-rankdata.patch missing")
        self.assertTrue(lean_only_patch.is_file(), "HodgeRankData-only.patch missing")

        for patch_file, check_tool in ((full_patch, True), (lean_only_patch, False)):
            self.assertNotIn(b"\r\n", patch_file.read_bytes(), f"CRLF in {patch_file.name}")
            with tempfile.TemporaryDirectory(prefix="patch-apply-", dir=_scratch_root()) as tmp:
                repo = pathlib.Path(tmp)
                (repo / LEAN_REL.parent).mkdir(parents=True, exist_ok=True)
                (repo / TOOL_REL.parent).mkdir(parents=True, exist_ok=True)
                shutil.copy2(UPSTREAM_LEAN, repo / LEAN_REL)
                shutil.copy2(UPSTREAM_TOOL, repo / TOOL_REL)
                subprocess.run(["git", "init", "-q"], cwd=str(repo), check=True)
                subprocess.run(["git", "config", "core.autocrlf", "false"], cwd=str(repo), check=True)
                r_chk = subprocess.run(
                    ["git", "apply", "--check", str(patch_file)],
                    cwd=str(repo),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertEqual(r_chk.returncode, 0, f"git apply --check failed for {patch_file.name}:\n{r_chk.stderr}")
                subprocess.run(["git", "apply", str(patch_file)], cwd=str(repo), check=True)
                self.assertEqual(
                    hashlib.sha256((repo / LEAN_REL).read_bytes()).hexdigest(),
                    hashlib.sha256(REFACTORED_LEAN.read_bytes()).hexdigest(),
                )
                if check_tool:
                    self.assertEqual(
                        hashlib.sha256((repo / TOOL_REL).read_bytes()).hexdigest(),
                        hashlib.sha256(REFACTORED_TOOL.read_bytes()).hexdigest(),
                    )


if __name__ == "__main__":
    unittest.main(verbosity=2)
