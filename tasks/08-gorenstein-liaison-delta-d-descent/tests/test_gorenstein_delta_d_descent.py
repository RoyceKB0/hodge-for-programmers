#!/usr/bin/env python3
"""Comprehensive exact-Q/Z, GL_2(Z) LLL, degree-d Gorenstein descent, Galois-orbit
residual coupling, AST/LF/token hygiene, receipt, and Lean 4 + leanchecker -v
verification suite for tasks/08-gorenstein-liaison-delta-d-descent.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

BASE_DIR = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE_DIR))

import hodge_orbit_delta_d_lll_descent as mod  # noqa: E402

TARGET_LEAN = BASE_DIR / "GorensteinDeltaDDescent.lean"
TEST_LEAN = BASE_DIR / "tests" / "GorensteinDeltaDDescentTest.lean"
README_MD = BASE_DIR / "README.md"
PIPELINE_PY = BASE_DIR / "hodge_orbit_delta_d_lll_descent.py"
RECEIPT_JSON = BASE_DIR / "VERIFICATION_RECEIPT.json"

TOOLCHAIN_ENV_JSON = pathlib.Path(r"R:\ag-hodge\tmp\toolchain_env.json")

BANNED_MODULES = {"numpy", "np", "torch", "scipy", "sympy", "mpmath", "random"}
BANNED_CALLS = {
    "float",
    "complex",
    "round",
    "svd",
    "lstsq",
    "allclose",
    "isclose",
    "default_rng",
    "standard_normal",
    "uniform",
    "seed",
}

PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LEAN_TOKENS = (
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


def _preferred_temp_dir() -> str | None:
    if os.name == "nt":
        for candidate in (
            pathlib.Path(r"R:\ag-hodge\tmp"),
            pathlib.Path(r"R:\Temp"),
        ):
            if candidate.is_dir():
                return str(candidate)
    return None


def _git_blob_sha1(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode("ascii") + data).hexdigest()


def is_win32_olean_aslr_textmode_bug(
    returncode: int, output: str, is_nt: bool | None = None
) -> bool:
    """Detect Lean Windows MapViewOfFileEx ASLR CRT text-mode fallback bug.

    Retrying is valid iff returncode != 0 on Windows, there is exactly one `: error:`
    line matching `error: failed to read file '<existing nonempty .olean*>'`, and that
    file exists on disk with size > 0.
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
    olean_path = pathlib.Path(m.group(1))
    return olean_path.is_file() and olean_path.stat().st_size > 0


def run_lean_resilient(
    cmd: list[str],
    *,
    cwd: pathlib.Path,
    env: dict[str, str],
    timeout: int = 300,
    max_attempts: int = 8,
) -> tuple[subprocess.CompletedProcess[str], int]:
    """Run lean/leanchecker, retrying up to 8x ONLY on verified Win32 ASLR .olean fallback."""
    proc: subprocess.CompletedProcess[str] | None = None
    for attempt in range(1, max_attempts + 1):
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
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
    assert proc is not None
    return proc, max_attempts


def _discover_lean_toolchain() -> tuple[pathlib.Path, pathlib.Path, list[str]] | None:
    """Resolve (lean_exe, leanchecker_exe, lean_path_entries) if installed."""
    env_lean = os.environ.get("LEAN_EXE")
    env_chk = os.environ.get("LEANCHECKER_EXE")
    env_lp = os.environ.get("LEAN_PATH")
    if env_lean and env_chk and env_lp:
        p_lean, p_chk = pathlib.Path(env_lean), pathlib.Path(env_chk)
        if p_lean.is_file() and p_chk.is_file():
            return p_lean, p_chk, [x for x in env_lp.split(os.pathsep) if x]

    if TOOLCHAIN_ENV_JSON.is_file():
        data = json.loads(TOOLCHAIN_ENV_JSON.read_text(encoding="utf-8"))
        tc = data.get("toolchains", {}).get("lean_4_33_1")
        if tc:
            bins = tc.get("binaries_elan_junction") or tc.get("binaries_readonly_v") or tc.get("binaries") or {}
            p_lean = pathlib.Path(bins.get("lean", ""))
            p_chk = pathlib.Path(bins.get("leanchecker", ""))
            lp = list(tc.get("lean_path", []))
            if p_lean.is_file() and p_chk.is_file() and lp:
                return p_lean, p_chk, lp

    which_lean = shutil.which("lean")
    which_chk = shutil.which("leanchecker")
    if which_lean and which_chk and env_lp:
        return pathlib.Path(which_lean), pathlib.Path(which_chk), [x for x in env_lp.split(os.pathsep) if x]
    return None


class TestAstAndRuntimePurity(unittest.TestCase):
    """Enforce zero floats, zero numpy/torch/mpmath, stdlib-only imports, and <2.5s runtime."""

    def test_01_ast_purity_zero_floats_stdlib_only(self) -> None:
        src = PIPELINE_PY.read_text(encoding="utf-8")
        self.assertNotIn("1e-", src.lower(), "Float tolerance token found")
        tree = ast.parse(src, filename=PIPELINE_PY.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                self.assertFalse(
                    isinstance(node.value, (float, complex)),
                    f"Float/complex literal {node.value!r} at line {getattr(node, 'lineno', '?')}",
                )
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    self.assertNotIn(top, BANNED_MODULES)
                    self.assertIn(top, sys.stdlib_module_names)
            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    top = node.module.split(".")[0]
                    self.assertNotIn(top, BANNED_MODULES)
                    self.assertIn(top, sys.stdlib_module_names)
            elif isinstance(node, ast.Call):
                func_name = None
                if isinstance(node.func, ast.Name):
                    func_name = node.func.id
                elif isinstance(node.func, ast.Attribute):
                    func_name = node.func.attr
                if func_name is not None:
                    self.assertNotIn(func_name, BANNED_CALLS, f"Banned call {func_name}()")

    def test_02_subprocess_numpy_torch_blocked_under_2_5s(self) -> None:
        with tempfile.TemporaryDirectory(prefix="task08-cli-", dir=_preferred_temp_dir()) as tmp:
            out_json = pathlib.Path(tmp) / "cert.json"
            runner = (
                "import runpy, sys; "
                "sys.modules['numpy'] = None; "
                "sys.modules['torch'] = None; "
                "sys.modules['mpmath'] = None; "
                "sys.modules['scipy'] = None; "
                "sys.modules['random'] = None; "
                f"sys.argv = [{str(PIPELINE_PY)!r}, '--json-out', {str(out_json)!r}]; "
                f"runpy.run_path({str(PIPELINE_PY)!r}, run_name='__main__')"
            )
            t0 = time.perf_counter()
            res = subprocess.run(
                [sys.executable, "-B", "-c", runner],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            elapsed = time.perf_counter() - t0
            self.assertEqual(res.returncode, 0, f"CLI failed:\n{res.stdout}\n{res.stderr}")
            self.assertLess(elapsed, 2.5, f"Pipeline took {elapsed:.3f}s (> 2.5s budget)")
            self.assertIn("[PASS] Certificate SHA-256:", res.stdout)
            self.assertIsNone(
                re.search(r"\d(?:\.\d+)?e[+-]\d+", res.stdout, re.IGNORECASE),
                f"Float scientific notation in stdout:\n{res.stdout}",
            )
            raw_json = out_json.read_bytes()
            self.assertNotIn(b"\r\n", raw_json, "CRLF in exported JSON certificate")
            parsed = json.loads(raw_json.decode("utf-8"))
            self.assertEqual(parsed["target_degrees"], [4, 6, 33, 50, 114])
            self.assertEqual(parsed["composite_degrees"], [6, 33, 50, 114])


class TestGl2GaussLLLReduction(unittest.TestCase):
    """Exact GL_2(Z) Gauss/Lagrange + Lovasz LLL (delta = 3/4) tests."""

    def test_03_gl2_unimodular_congruence_and_hermite_across_all_degrees(self) -> None:
        for d in (4, 6, 33, 50, 114):
            anchors = mod.canonical_anchors_xd(d)
            g_can = [
                [anchors["P2_plane"]["delta_d"], d * d - 4],
                [d * d - 4, anchors["S22_quartic_scroll"]["delta_d"]],
            ]
            M = mod.SCRAMBLERS_BY_DEGREE[d]
            g_scr = mod._mat_mul_z(mod._mat_mul_z(mod._mat_transpose_z(M), g_can), M)
            g_red, U, steps = mod.gauss_lll_reduce_2x2(g_scr, delta_num=3, delta_den=4)
            det_u = U[0][0] * U[1][1] - U[0][1] * U[1][0]
            self.assertIn(det_u, (1, -1))
            rebuilt = mod._mat_mul_z(mod._mat_mul_z(mod._mat_transpose_z(U), g_scr), U)
            self.assertEqual(rebuilt, g_red)
            self.assertEqual(mod._det2_z(g_red), mod._det2_z(g_scr))
            self.assertEqual(mod._det2_z(g_red), mod._det2_z(g_can))
            self.assertEqual(g_red, g_can)
            self.assertLessEqual(2 * abs(g_red[0][1]), g_red[0][0])
            self.assertLessEqual(g_red[0][0], g_red[1][1])
            self.assertLessEqual(3 * g_red[0][0] ** 2, 4 * mod._det2_z(g_red))
            self.assertGreater(len(steps), 1)
            for st in steps:
                if st["op"] == "shear":
                    self.assertLess(st["shear_criterion_q_qa_minus_2b"], 0)
                    self.assertLess(st["c_after"], st["c_before"])

        # Reference d=4 15-shear witness
        g_red15, U15, steps15 = mod.gauss_lll_reduce_2x2([[27, 417], [417, 6499]])
        self.assertEqual(g_red15, [[27, 12], [12, 64]])
        self.assertIn(mod._det2_z(U15), (1, -1))
        self.assertEqual(steps15[0]["q"], 15)

    def test_04_gl2_negative_controls_and_validation(self) -> None:
        with self.assertRaises(ValueError):
            mod.gauss_lll_reduce_2x2([[2, 1], [0, 2]])  # non-symmetric
        with self.assertRaises(ValueError):
            mod.gauss_lll_reduce_2x2([[4, 4], [4, 4]])  # singular det = 0
        with self.assertRaises(ValueError):
            mod.gauss_lll_reduce_2x2([[1, 2], [2, 1]])  # indefinite det < 0
        with self.assertRaises(ValueError):
            mod.gauss_lll_reduce_2x2([[1]])  # non-2x2
        with self.assertRaises(ValueError):
            mod.gauss_lll_reduce_2x2([[27, 12], [12, 64]], delta_num=1, delta_den=4)  # delta <= 1/4
        with self.assertRaises(TypeError):
            mod.gauss_lll_reduce_2x2([[True, 0], [0, 1]])  # type: ignore[list-item]


class TestDeltaDChernAndGorensteinDescent(unittest.TestCase):
    """Exact degree-d Chern invariants, CI trapping, non-CI shift law, and 2D descent."""

    def test_05_canonical_anchors_closed_forms_d4_6_33_50_114(self) -> None:
        expected_plane = {4: 27, 6: 125, 33: 32768, 50: 117649, 114: 1442897}
        expected_quadric = {4: 36, 6: 200, 33: 63488, 50: 230496, 114: 2860256}
        expected_s12 = {4: 51, 6: 285, 33: 94272, 50: 343441, 114: 4277841}
        expected_s22 = {4: 64, 6: 368, 33: 125054, 50: 456384, 114: 5695424}

        for d in (4, 6, 33, 50, 114):
            anc = mod.canonical_anchors_xd(d)
            self.assertEqual(anc["CI_H2"]["delta_d"], 0)
            self.assertEqual(anc["P2_plane"]["delta_d"], expected_plane[d])
            self.assertEqual(anc["Q2_quadric"]["delta_d"], expected_quadric[d])
            self.assertEqual(anc["S12_cubic_scroll"]["delta_d"], expected_s12[d])
            self.assertEqual(anc["S22_quartic_scroll"]["delta_d"], expected_s22[d])
            self.assertLess(0, anc["P2_plane"]["delta_d"])
            self.assertLess(anc["P2_plane"]["delta_d"], anc["Q2_quadric"]["delta_d"])
            self.assertLess(anc["Q2_quadric"]["delta_d"], anc["S12_cubic_scroll"]["delta_d"])
            self.assertLess(anc["S12_cubic_scroll"]["delta_d"], anc["S22_quartic_scroll"]["delta_d"])

        # Additional arbitrary degrees
        for d in (7, 19, 1000):
            anc = mod.canonical_anchors_xd(d)
            self.assertEqual(anc["P2_plane"]["delta_d"], (d - 1) ** 3)
            self.assertEqual(anc["Q2_quadric"]["delta_d"], 2 * (d - 1) ** 2 * (d - 2))

    def test_06_ci_level_set_trapping_and_non_ci_shift_law(self) -> None:
        for d in (4, 6, 33, 50, 114):
            anc = mod.canonical_anchors_xd(d)
            for k in (-3, -1, 0, 1, 2, 5, 11):
                for name in ("P2_plane", "Q2_quadric", "S12_cubic_scroll", "S22_quartic_scroll"):
                    tr = mod.verify_ci_link_level_set(d, k, anc[name]["deg"], anc[name]["self_int"])
                    self.assertTrue(tr["ci_delta_g_zero"])
                    self.assertTrue(tr["level_set_trapped"])
                    self.assertEqual(tr["delta_after"], anc[name]["delta_d"])
                    self.assertEqual(tr["delta_shift"], 0)

    def test_07_2d_lexicographic_descent_trajectories_all_five_degrees(self) -> None:
        for d in (4, 6, 33, 50, 114):
            desc = mod.run_2d_descent_trajectory(d, d_cap=200)
            self.assertEqual(desc["total_steps"], 7)
            self.assertEqual(desc["ci_horizontal_steps"], 2)
            self.assertEqual(desc["non_ci_vertical_steps"], 5)
            self.assertTrue(desc["saw_degree_increase_on_vertical_drop"])
            self.assertTrue(desc["strict_phi_drop_every_step"])
            self.assertTrue(desc["reached_delta_zero_ci_anchor"])
            self.assertEqual(desc["end_delta_d"], 0)
            phis = [row["lex_potential"] for row in desc["trajectory"]]
            for i in range(len(phis) - 1):
                self.assertLess(phis[i + 1], phis[i])


class TestGaloisOrbitFourierResidualCoupling(unittest.TestCase):
    """Exact Q SPD LDL^T, Galois-orbit projector Pi_d = E_d P_K, and residual augmentation."""

    def test_08_galois_orbit_projector_spd_ldlt_and_sharp_sweep(self) -> None:
        # Negative SPD controls
        for bad_mat in (
            [[Fraction(2), Fraction(1)], [Fraction(0), Fraction(2)]],
            [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]],
            [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]],
        ):
            with self.assertRaises(ValueError):
                mod.verify_spd_ldlt(bad_mat)

        expected_omega = {4: 1, 6: 2, 33: 2, 50: 2, 114: 3}
        expected_phi = {4: 2, 6: 2, 33: 20, 50: 20, 114: 36}

        for d in (4, 6, 33, 50, 114):
            gc = mod.certify_galois_orbit_residual_for_degree(d)
            self.assertEqual(gc["omega_d"], expected_omega[d])
            self.assertEqual(gc["euler_phi_d"], expected_phi[d])
            self.assertEqual(gc["rank_Pi_d"], expected_phi[d])
            self.assertTrue(gc["ldlt_spd_certified"])
            self.assertTrue(gc["ker_L_d_eq_range_E_d"])
            self.assertTrue(gc["spectral_sweep_eq_E_d"])
            self.assertTrue(gc["spectral_sweep_strictly_sharp"])
            self.assertTrue(gc["Pi_d_idempotent"])
            self.assertTrue(gc["Pi_d_B_self_adjoint"])
            self.assertTrue(gc["residual_in_primitive_galois_orbit"])
            self.assertTrue(gc["pairing_preserved_and_nonzero"])
            self.assertEqual(gc["pairing_B_r_Pi_z0_q"], gc["pairing_B_r_z0_q"])
            self.assertNotEqual(gc["pairing_B_r_Pi_z0_q"], "0")
            self.assertTrue(gc["strict_rank_increase"])
            self.assertEqual(gc["initial_rank"], 2)
            self.assertEqual(gc["final_rank"], 3)
            self.assertTrue(gc["strict_residual_norm_drop"])
            self.assertTrue(gc["target_reconstructed"])
            self.assertEqual(gc["final_residual_norm_sq_q"], "0")
            self.assertEqual(gc["projected_laplacian_energy_q"], "0")
            self.assertGreater(Fraction(gc["seed_laplacian_energy_q"]), 0)

    def test_09_full_certificate_bundle_determinism_and_sha256(self) -> None:
        c1 = mod.build_gorenstein_delta_d_certificate()
        c2 = mod.build_gorenstein_delta_d_certificate()
        self.assertEqual(c1["certificate_sha256"], c2["certificate_sha256"])
        self.assertEqual(c1["target_degrees"], [4, 6, 33, 50, 114])
        self.assertEqual(c1["composite_degrees"], [6, 33, 50, 114])
        self.assertEqual(c1["baseline_degree"], 4)
        no_sha = {k: v for k, v in c1.items() if k != "certificate_sha256"}
        recomputed = hashlib.sha256(
            json.dumps(no_sha, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        self.assertEqual(c1["certificate_sha256"], recomputed)


class TestHygieneLeanAndReceipt(unittest.TestCase):
    """LF endings, Lean token hygiene, ASLR classifier, receipt bindings, and live Lean 4 replay."""

    def test_10_lf_token_hygiene_and_markdown_no_operatorname(self) -> None:
        for path in sorted(BASE_DIR.rglob("*")):
            if not path.is_file():
                continue
            if "__pycache__" in path.parts:
                continue
            raw = path.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF found in {path.relative_to(BASE_DIR)}")

        for lean_path in (TARGET_LEAN, TEST_LEAN):
            text = lean_path.read_text(encoding="utf-8")
            for tok in FORBIDDEN_LEAN_TOKENS:
                self.assertNotIn(tok, text, f"Forbidden token {tok!r} in {lean_path.name}")
            self.assertIsNone(
                re.search(r"^\s*axiom\s+", text, flags=re.MULTILINE),
                f"Custom axiom declaration in {lean_path.name}",
            )
            self.assertIsNone(
                re.search(r"^\s*import\s+Mathlib\s*$", text, flags=re.MULTILINE),
                f"Disallowed bare `import Mathlib` in {lean_path.name}",
            )

        banned_macro = "\\" + "operatorname{"
        self.assertNotIn(banned_macro, README_MD.read_text(encoding="utf-8"))

    def test_11_win32_aslr_fallback_classifier(self) -> None:
        with tempfile.TemporaryDirectory(prefix="task08-aslr-", dir=_preferred_temp_dir()) as tmp:
            ok_olean = pathlib.Path(tmp) / "Sample.olean.private"
            ok_olean.write_bytes(b"\x1a\x0d\x0anonempty")
            empty_olean = pathlib.Path(tmp) / "Empty.olean"
            empty_olean.write_bytes(b"")
            missing_olean = pathlib.Path(tmp) / "Missing.olean"

            msg_ok = f"Foo.lean:1:0: error: failed to read file '{ok_olean}'\n"
            self.assertTrue(is_win32_olean_aslr_textmode_bug(1, msg_ok, is_nt=True))
            self.assertFalse(is_win32_olean_aslr_textmode_bug(0, msg_ok, is_nt=True))
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_ok, is_nt=False))

            msg_empty = f"Foo.lean:1:0: error: failed to read file '{empty_olean}'\n"
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_empty, is_nt=True))

            msg_missing = f"Foo.lean:1:0: error: failed to read file '{missing_olean}'\n"
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_missing, is_nt=True))

            msg_real = msg_ok + "Foo.lean:8:2: error: type mismatch\n"
            self.assertFalse(is_win32_olean_aslr_textmode_bug(1, msg_real, is_nt=True))

    def test_12_verification_receipt_matches_disk(self) -> None:
        self.assertTrue(RECEIPT_JSON.is_file(), "Missing VERIFICATION_RECEIPT.json")
        raw_rcpt = RECEIPT_JSON.read_bytes()
        self.assertNotIn(b"\r\n", raw_rcpt, "CRLF in VERIFICATION_RECEIPT.json")
        receipt = json.loads(raw_rcpt.decode("utf-8"))
        self.assertIn("files", receipt)

        disk_files = sorted(
            p.relative_to(BASE_DIR).as_posix()
            for p in BASE_DIR.rglob("*")
            if p.is_file()
            and p.name != "VERIFICATION_RECEIPT.json"
            and "__pycache__" not in p.parts
        )
        self.assertEqual(sorted(receipt["files"].keys()), disk_files)

        for rel_str, meta in receipt["files"].items():
            fpath = BASE_DIR / rel_str
            data = fpath.read_bytes()
            self.assertNotIn(b"\r\n", data, f"CRLF in {rel_str}")
            self.assertEqual(len(data), meta["bytes"], f"Byte mismatch: {rel_str}")
            self.assertEqual(hashlib.sha256(data).hexdigest(), meta["sha256"], f"SHA-256 mismatch: {rel_str}")
            self.assertEqual(_git_blob_sha1(data), meta["git_blob_sha1"], f"Git blob SHA-1 mismatch: {rel_str}")

    def test_13_lean4_compile_single_line_axioms_and_leanchecker(self) -> None:
        tc = _discover_lean_toolchain()
        if tc is None:
            if os.environ.get("REQUIRE_LEAN") == "1":
                self.fail("REQUIRE_LEAN=1 is set, but no Lean 4 + Mathlib toolchain was found")
            self.skipTest("Lean 4 + Mathlib toolchain not present on this runner")
        lean_exe, leanchecker_exe, lean_path_list = tc

        with tempfile.TemporaryDirectory(prefix="task08-lean-", dir=_preferred_temp_dir()) as tmp:
            work = pathlib.Path(tmp)
            tmp_dir = _preferred_temp_dir() or str(work)
            env = {
                **os.environ,
                "LEAN_PATH": os.pathsep.join([str(work), *lean_path_list]),
                "TEMP": tmp_dir,
                "TMP": tmp_dir,
            }

            targets = [
                ("GorensteinDeltaDDescent", TARGET_LEAN, 0),
                ("GorensteinDeltaDDescentTest", TEST_LEAN, 29),
            ]
            for mod_name, src_path, exp_audits in targets:
                olean = work / f"{mod_name}.olean"
                proc, _att = run_lean_resilient(
                    [str(lean_exe), "-o", str(olean), str(src_path)],
                    cwd=src_path.parent,
                    env=env,
                    timeout=300,
                )
                out = proc.stdout + proc.stderr
                self.assertEqual(proc.returncode, 0, f"lean {mod_name} failed:\n{out}")
                self.assertTrue(olean.is_file(), f"Missing {olean}")
                self.assertNotIn("sorryAx", out, mod_name)
                self.assertNotIn("Lean.ofReduceBool", out, mod_name)
                self.assertNotIn("warning:", out, f"Unexpected compiler warning in {mod_name}:\n{out}")

                audit_lines = [
                    ln
                    for ln in out.splitlines()
                    if "depends on axioms" in ln or "does not depend on any axioms" in ln
                ]
                self.assertEqual(len(audit_lines), exp_audits, f"{mod_name} audit count:\n{out}")
                for line in audit_lines:
                    m_single = _SINGLE_LINE_AUDIT_RE.match(line)
                    self.assertIsNotNone(
                        m_single,
                        f"Multi-line or malformed #print axioms line in {mod_name}: {line!r}\nFull:\n{out}",
                    )
                    assert m_single is not None
                    axs = (
                        {x.strip() for x in m_single.group(2).split(",") if x.strip()}
                        if m_single.group(2)
                        else set()
                    )
                    self.assertTrue(axs <= PERMITTED_AXIOMS, f"Disallowed axioms {axs} in {mod_name}")

            for mod_name, _src_path, _exp in targets:
                chk, _att = run_lean_resilient(
                    [str(leanchecker_exe), "-v", mod_name],
                    cwd=work,
                    env=env,
                    timeout=300,
                )
                chk_out = chk.stdout + chk.stderr
                self.assertEqual(chk.returncode, 0, f"leanchecker -v {mod_name} failed:\n{chk_out}")
                self.assertIn(f"replaying {mod_name}", chk_out)


if __name__ == "__main__":
    unittest.main(verbosity=2)
