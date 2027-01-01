#!/usr/bin/env python3
"""
Unit & live-Lean verification test suite for Task 07:
  - PrimeFourierProjector.lean + tests/PrimeFourierProjectorTest.lean (Lean 4 + leanchecker -v)
  - OMAStreamPrefixReduction.lean audit & live replay when staged OMA deps are available
  - hodge_prime_fourier_residual.py exact Q projector, residual, and m in {6,30,33,114} sweep cert
  - verify_shioda_prime_symmetry.py exact Q + Q[x]/(Phi_n(x)) primes 3..43 & m=33 conductor shells
  - Hygiene (LF-only UTF-8, zero floats/numpy/mpmath, zero \\operatorname{, zero sorry/native_decide)
  - Byte-exact VERIFICATION_RECEIPT.json integrity
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import unittest
from fractions import Fraction

TASK_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(TASK_DIR) not in sys.path:
    sys.path.insert(0, str(TASK_DIR))

import hodge_prime_fourier_residual as pfr  # noqa: E402
import verify_shioda_prime_symmetry as sps  # noqa: E402

ALLOWED_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def _strip_lean_comments(src: str) -> str:
    # Strip block comments /- ... -/ (non-nested/nested iteratively) and line comments -- ...
    text = src
    prev = None
    while prev != text:
        prev = text
        text = re.sub(r"/-((?!/-|-\/).)*?-/", " ", text, flags=re.DOTALL)
    lines = []
    for ln in text.splitlines():
        idx = ln.find("--")
        lines.append(ln[:idx] if idx != -1 else ln)
    return "\n".join(lines)


def _is_aslr_olean_read_error(combined_out: str) -> bool:
    err_lines = [ln.strip() for ln in combined_out.splitlines() if ln.strip()]
    if not err_lines:
        return False
    pat = re.compile(r"^error: failed to read file '([^']+\.olean[^']*)'")
    matched = False
    for ln in err_lines:
        m = pat.match(ln)
        if m:
            fp = pathlib.Path(m.group(1))
            if fp.exists() and fp.stat().st_size > 0:
                matched = True
            else:
                return False
        elif ln.startswith("error:"):
            return False
    return matched


def _run_lean_resilient(
    cmd: list[str],
    env: dict[str, str],
    cwd: str | None = None,
    max_attempts: int = 8,
) -> tuple[int, str, str, int]:
    for attempt in range(1, max_attempts + 1):
        proc = subprocess.run(cmd, env=env, cwd=cwd, capture_output=True, text=True)
        if proc.returncode == 0:
            return proc.returncode, proc.stdout, proc.stderr, attempt
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        if _is_aslr_olean_read_error(combined) and attempt < max_attempts:
            time.sleep(0.5)
            continue
        return proc.returncode, proc.stdout, proc.stderr, attempt
    raise AssertionError("unreachable")


def _discover_lean_4331_toolchain() -> dict[str, object] | None:
    env_json = pathlib.Path(r"R:\ag-hodge\tmp\toolchain_env.json")
    if env_json.exists():
        data = json.loads(env_json.read_text(encoding="utf-8"))
        tc = data.get("toolchains", {}).get("lean_4_33_1")
        if tc:
            bins = tc.get("binaries_readonly_v") or tc.get("binaries") or {}
            lean_exe = bins.get("lean")
            lc_exe = bins.get("leanchecker")
            lean_path = tc.get("lean_path", [])
            if (
                lean_exe
                and lc_exe
                and pathlib.Path(lean_exe).exists()
                and pathlib.Path(lc_exe).exists()
                and lean_path
                and all(pathlib.Path(p).exists() for p in lean_path)
            ):
                return {
                    "lean": lean_exe,
                    "leanchecker": lc_exe,
                    "lean_path": lean_path,
                }
    # Fallback discovery on V:\elan + V:\hodge-work\r2-l92-build
    v_lean = pathlib.Path(r"V:\elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe")
    v_lc = pathlib.Path(r"V:\elan\toolchains\leanprover--lean4---v4.33.1\bin\leanchecker.exe")
    v_pkgs = pathlib.Path(r"V:\hodge-work\r2-l92-build\.lake\packages")
    if v_lean.exists() and v_lc.exists() and v_pkgs.exists():
        lp = [
            str(p / ".lake" / "build" / "lib" / "lean")
            for p in sorted(v_pkgs.iterdir())
            if (p / ".lake" / "build" / "lib" / "lean").exists()
        ]
        if lp:
            return {"lean": str(v_lean), "leanchecker": str(v_lc), "lean_path": lp}
    return None


class TestPrimeFourierResidual(unittest.TestCase):
    def test_self_test_and_m6_residual_reconstruction(self) -> None:
        report = pfr.run_self_test()
        self.assertEqual(report["status"], "PASSED")
        self.assertEqual(report["invalid_pairings_rejected"], 3)
        self.assertEqual(report["synthetic_control"]["initial_rank"], 2)
        self.assertEqual(report["synthetic_control"]["residual_norm_sq"], "4/3")
        self.assertEqual(report["synthetic_control"]["final_rank"], 3)
        self.assertEqual(report["synthetic_control"]["final_residual_norm_sq"], "0")

        m6 = report["prime_fourier_m6_kernel_Z2"]
        certs = m6["algebraic_certificates"]
        self.assertEqual(certs["order_m"], 6)
        self.assertEqual(certs["prime_factors"], [2, 3])
        self.assertEqual(certs["rank_Pi"], 2)
        self.assertTrue(certs["ker_L_m_eq_range_E_m"])
        self.assertTrue(certs["finite_step_spectral_sweep_eq_E_m"])

        res = m6["residual_projection_result"]
        self.assertTrue(res["residual_in_primitive_galois_orbit"])
        self.assertTrue(res["pairing_preserved_exactly"])
        self.assertTrue(res["detected_nonzero"])
        self.assertEqual(res["initial_rank"], 2)
        self.assertEqual(res["final_rank"], 3)
        self.assertTrue(res["target_reconstructed"])
        self.assertEqual(res["projected_laplacian_energy"]["energy_B_Lu_u"], "0")

    def test_fourier_sweep_certificate_moduli_6_30_33_114(self) -> None:
        cert1 = pfr.build_fourier_sweep_certificate()
        cert2 = pfr.build_fourier_sweep_certificate()
        self.assertEqual(cert1["certificate_sha256"], cert2["certificate_sha256"])
        self.assertTrue(cert1["all_cases_verified"])
        self.assertEqual(cert1["moduli"], [6, 30, 33, 114])

        expected = {
            6: (2, 2),
            30: (3, 8),
            33: (2, 20),
            114: (3, 36),
        }
        for case in cert1["cases"]:
            m = case["m"]
            omega, phi_m = expected[m]
            self.assertEqual(case["omega_m"], omega)
            self.assertEqual(case["totient_phi_m"], phi_m)
            self.assertEqual(case["rank_E_m"], phi_m)
            self.assertEqual(case["rank_L_m"], m - phi_m)
            self.assertTrue(all(case["certificates"].values()))
            self.assertTrue(case["damped_flow"]["monotone_nonincreasing"])
            self.assertGreater(Fraction(case["damped_flow"]["energy_at_omega_steps"]), 0)
            self.assertEqual(case["spectral_sweep"]["steps"], omega)
            self.assertEqual(case["spectral_sweep"]["final_energy"], "0")
            self.assertEqual(case["spectral_sweep"]["final_residual_norm_sq"], "0")
            self.assertTrue(case["spectral_sweep"]["exact_sweep_matches_E_m_u0"])

    def test_cli_self_test_and_sweep(self) -> None:
        script = str(TASK_DIR / "hodge_prime_fourier_residual.py")
        p1 = subprocess.run(
            [sys.executable, "-B", script, "--self-test"],
            capture_output=True,
            text=True,
            check=True,
        )
        d1 = json.loads(p1.stdout)
        self.assertEqual(d1["status"], "PASSED")

        p2 = subprocess.run(
            [sys.executable, "-B", script, "--sweep-certificate"],
            capture_output=True,
            text=True,
            check=True,
        )
        d2 = json.loads(p2.stdout)
        self.assertTrue(d2["all_cases_verified"])
        self.assertEqual(
            d2["certificate_sha256"],
            d1["fourier_sweep_certificate"]["certificate_sha256"],
        )


class TestShiodaPrimeSymmetryAndM33Shells(unittest.TestCase):
    def test_cyclotomic_polynomial_and_quotient_arithmetic(self) -> None:
        for n in (1, 2, 3, 4, 6, 10, 12, 30, 42):
            phi_n = sps.cyclotomic_poly(n)
            self.assertEqual(sps.poly_deg(phi_n), sps.euler_totient(n))
            prod: list[Fraction] = [Fraction(1)]
            for d in sps.divisors(n):
                prod = sps.poly_mul(prod, sps.cyclotomic_poly(d))
            expected = [Fraction(0)] * (n + 1)
            expected[0] = Fraction(-1)
            expected[n] = Fraction(1)
            self.assertEqual(prod, expected)

        # Invertibility and ZeroDivisionError check in Q[x]/(Phi_6(x)) = Q[x]/(x^2 - x + 1)
        phi_6 = sps.cyclotomic_poly(6)
        a = [Fraction(2), Fraction(3)]
        inv = sps.poly_inv_mod(a, phi_6)
        self.assertEqual(sps.poly_mul_mod(a, inv, phi_6), [Fraction(1)])
        self.assertNotEqual(sps.poly_norm_mod(a, phi_6), 0)
        with self.assertRaises(ZeroDivisionError):
            sps.poly_inv_mod([], phi_6)

    def test_all_odd_primes_through_43_and_m33_shells(self) -> None:
        cert1 = sps.build_shioda_certificate()
        # Deterministic digest check (pinned full-certificate hash + repeat small-slice hash)
        self.assertEqual(
            cert1["certificate_sha256"],
            "a7d7f5bfe243d5c4c83e099118342a2b7960d1fd6ea1c86c13d06a8670c98784",
        )
        sub1 = sps.build_shioda_certificate((3, 5, 7, 11, 13))
        sub2 = sps.build_shioda_certificate((3, 5, 7, 11, 13))
        self.assertEqual(sub1["certificate_sha256"], sub2["certificate_sha256"])
        self.assertTrue(cert1["summary"]["all_checks_passed"])
        self.assertEqual(cert1["primes_certified"], [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43])
        self.assertEqual(cert1["total_odd_characters_inverted"], 133)

        # Exact Lean PrimeSymmetryTracks.lean Burnside orbit count table
        lean_burnside_table = {
            1: 1,
            2: 2,
            3: 4,
            5: 7,
            6: 10,
            8: 15,
            9: 19,
            11: 26,
            14: 40,
            15: 46,
            18: 64,
            20: 77,
            21: 85,
        }
        for rep in cert1["prime_results"]:
            p = rep["p"]
            h = (p - 1) // 2
            self.assertEqual(rep["rank_K_p"], h)
            self.assertEqual(rep["rank_M_odd"], h)
            self.assertTrue(rep["full_rank_certified"])
            self.assertNotEqual(int(rep["det_M_odd"]), 0)
            self.assertTrue(rep["det_matches_odd_character_product"])
            self.assertTrue(rep["all_odd_characters_invertible"])
            self.assertEqual(rep["odd_characters_count"], h)
            for ch in rep["odd_characters"]:
                self.assertTrue(ch["lambda_mul_mu_eq_1"])
                self.assertTrue(ch["bernoulli_identity_2pB1_eq_lambda"])
                self.assertTrue(ch["nonzero_certified"])
                self.assertNotEqual(Fraction(ch["exact_norm_resultant"]), 0)
            add = rep["additive_cyclotomic_phi_p"]
            self.assertTrue(add["kernel_odd_symmetry_mod_phi_p"])
            self.assertTrue(add["closed_form_x_minus_1_K_eq_p_x_plus_1"])
            self.assertTrue(add["kernel_invertible_mod_phi_p"])
            self.assertTrue(add["sample_pair_symmetric_galois_palindromic"])
            self.assertEqual(rep["burnside_tracks"]["burnside_orbit_count"], lean_burnside_table[h])
            self.assertEqual(rep["burnside_tracks"]["direct_orbit_count"], lean_burnside_table[h])

        m33 = cert1["composite_m33_shells"]
        self.assertEqual(m33["totient_phi_33"], 20)
        self.assertEqual(m33["odd_unit_pairs_h"], 10)
        self.assertEqual(m33["unit_only_rank"], 9)
        self.assertEqual(m33["unit_only_det"], "0")
        self.assertEqual(m33["unit_only_kernel_dim"], 1)
        self.assertEqual(m33["unit_kernel_vector"], [1, -1, 1, 1, -1, -1, -1, -1, 1, 1])
        self.assertTrue(m33["unit_kernel_matches_legendre_mod_11"])
        self.assertEqual(m33["euler_factor_obstruction"]["legendre_3_over_11"], 1)
        self.assertEqual(
            m33["euler_factor_obstruction"]["euler_factor_1_minus_legendre_3_over_11"], 0
        )
        shell = m33["conductor_11_shell_d3"]
        self.assertEqual(shell["divisor_d"], 3)
        self.assertEqual(shell["B_1_legendre_mod_11"], "-1")
        self.assertEqual(shell["augmented_cols_rank"], 10)
        self.assertEqual(shell["augmented_rows_rank"], 10)
        self.assertEqual(shell["augmented_rows_kernel_dim"], 0)
        self.assertTrue(shell["full_rank_10_restored"])


class TestHygieneAndReceipt(unittest.TestCase):
    def test_lf_only_utf8_across_all_task_files(self) -> None:
        files = sorted(p for p in TASK_DIR.rglob("*") if p.is_file())
        self.assertGreaterEqual(len(files), 10)
        for fp in files:
            raw = fp.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF detected in {fp.relative_to(TASK_DIR)}")
            raw.decode("utf-8")

    def test_zero_floats_and_forbidden_libs_in_python_verifiers(self) -> None:
        forbidden_imports = {"numpy", "mpmath", "scipy", "torch", "sympy"}
        for name in ("hodge_prime_fourier_residual.py", "verify_shioda_prime_symmetry.py"):
            src = (TASK_DIR / name).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(alias.name.split(".")[0], forbidden_imports, name)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], forbidden_imports, name)
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal {node.value!r} forbidden in {name}")
                elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float", f"float() call forbidden in {name}")

    def test_readme_no_operatorname(self) -> None:
        readme = (TASK_DIR / "README.md").read_text(encoding="utf-8")
        self.assertNotIn(r"\operatorname{", readme)

    def test_lean_source_hygiene_and_targeted_imports(self) -> None:
        lean_files = [
            TASK_DIR / "PrimeFourierProjector.lean",
            TASK_DIR / "tests" / "PrimeFourierProjectorTest.lean",
            TASK_DIR / "OMAStreamPrefixReduction.lean",
        ]
        for fp in lean_files:
            code = _strip_lean_comments(fp.read_text(encoding="utf-8"))
            for tok in ("sorry", "admit", "sorryAx", "native_decide", "Lean.ofReduceBool"):
                self.assertNotRegex(
                    code,
                    rf"\b{re.escape(tok)}\b",
                    f"Forbidden token {tok!r} in {fp.name}",
                )
            self.assertNotRegex(code, r"(?m)^\s*axiom\s+", f"Custom axiom in {fp.name}")

        # Targeted Mathlib imports only (no bare `import Mathlib`)
        pfp_lines = (TASK_DIR / "PrimeFourierProjector.lean").read_text(encoding="utf-8").splitlines()
        self.assertFalse(
            any(re.match(r"^\s*import\s+Mathlib\s*$", ln) for ln in pfp_lines),
            "PrimeFourierProjector.lean must use targeted Mathlib.<Submodule> imports",
        )

    def test_verification_receipt_integrity(self) -> None:
        receipt_path = TASK_DIR / "VERIFICATION_RECEIPT.json"
        self.assertTrue(receipt_path.exists(), "VERIFICATION_RECEIPT.json is missing")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        recorded_files = receipt.get("files", {})
        actual_files = sorted(
            p.relative_to(TASK_DIR).as_posix()
            for p in TASK_DIR.rglob("*")
            if p.is_file() and p.name != "VERIFICATION_RECEIPT.json"
        )
        self.assertEqual(sorted(recorded_files.keys()), actual_files)
        for rel, meta in recorded_files.items():
            raw = (TASK_DIR / rel).read_bytes()
            self.assertEqual(meta["bytes"], len(raw), f"bytes mismatch for {rel}")
            self.assertEqual(
                meta["sha256"],
                hashlib.sha256(raw).hexdigest(),
                f"sha256 mismatch for {rel}",
            )
            self.assertEqual(
                meta["git_blob_sha1"],
                _git_blob_sha1(raw),
                f"git_blob_sha1 mismatch for {rel}",
            )


class TestLiveLeanVerification(unittest.TestCase):
    def test_live_lean_and_leanchecker_replay(self) -> None:
        require_lean = os.environ.get("REQUIRE_LEAN") == "1"
        tc = _discover_lean_4331_toolchain()
        if tc is None:
            if require_lean:
                self.fail("REQUIRE_LEAN=1 is set, but Lean 4.33.1 + Mathlib toolchain was not found")
            self.skipTest("Lean 4 toolchain not available on this runner")

        lean_exe = str(tc["lean"])
        lc_exe = str(tc["leanchecker"])
        base_lean_path: list[str] = list(tc["lean_path"])  # type: ignore[arg-type]

        tmp_root = pathlib.Path(r"R:\ag-hodge\tmp") if pathlib.Path(r"R:\ag-hodge\tmp").exists() else None
        with tempfile.TemporaryDirectory(dir=str(tmp_root) if tmp_root else None) as tmp_dir:
            env = os.environ.copy()
            if tmp_root:
                env["TEMP"] = str(tmp_root)
                env["TMP"] = str(tmp_root)
            env["LEAN_PATH"] = os.pathsep.join([tmp_dir] + base_lean_path)

            main_src = str(TASK_DIR / "PrimeFourierProjector.lean")
            main_olean = os.path.join(tmp_dir, "PrimeFourierProjector.olean")
            rc, out, err, _ = _run_lean_resilient(
                [lean_exe, "--root=" + str(TASK_DIR), "-o", main_olean, main_src],
                env,
                cwd=str(TASK_DIR),
            )
            self.assertEqual(rc, 0, f"lean PrimeFourierProjector failed:\n{out}\n{err}")
            self.assertEqual(out.strip(), "", f"Unexpected stdout/warnings:\n{out}")
            self.assertEqual(err.strip(), "", f"Unexpected stderr/warnings:\n{err}")

            rc_lc, out_lc, err_lc, _ = _run_lean_resilient(
                [lc_exe, "-v", "PrimeFourierProjector"],
                env,
                cwd=tmp_dir,
            )
            self.assertEqual(rc_lc, 0, f"leanchecker PrimeFourierProjector failed:\n{out_lc}\n{err_lc}")
            self.assertIn("replaying PrimeFourierProjector", out_lc + err_lc)

            tests_dir = TASK_DIR / "tests"
            test_src = str(tests_dir / "PrimeFourierProjectorTest.lean")
            test_olean = os.path.join(tmp_dir, "PrimeFourierProjectorTest.olean")
            rc_t, out_t, err_t, _ = _run_lean_resilient(
                [lean_exe, "--root=" + str(tests_dir), "-o", test_olean, test_src],
                env,
                cwd=str(tests_dir),
            )
            self.assertEqual(rc_t, 0, f"lean PrimeFourierProjectorTest failed:\n{out_t}\n{err_t}")
            self.assertEqual(err_t.strip(), "", f"Unexpected stderr/warnings:\n{err_t}")
            self.assertNotIn("warning:", out_t)

            pat = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flags=re.DOTALL)
            matches = list(pat.finditer(out_t))
            self.assertGreaterEqual(len(matches), 41)
            leftover = pat.sub("", out_t).strip()
            self.assertEqual(leftover, "", f"Unexpected non-axiom output:\n{leftover}")
            for m in matches:
                axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
                self.assertTrue(
                    axioms.issubset(ALLOWED_LEAN_AXIOMS),
                    f"Disallowed axioms in {m.group(1)}: {axioms}",
                )

            rc_tlc, out_tlc, err_tlc, _ = _run_lean_resilient(
                [lc_exe, "-v", "PrimeFourierProjectorTest"],
                env,
                cwd=tmp_dir,
            )
            self.assertEqual(
                rc_tlc, 0, f"leanchecker PrimeFourierProjectorTest failed:\n{out_tlc}\n{err_tlc}"
            )
            self.assertIn("replaying PrimeFourierProjectorTest", out_tlc + err_tlc)

            # Live replay of OMAStreamPrefixReduction.lean if staged OMA deps are built
            oma_stage = pathlib.Path(r"R:\ag-hodge\workers\task07\oma_stage")
            if (oma_stage / "OMAInfiniteToFiniteSetReduction.olean").exists():
                oma_env = env.copy()
                oma_env["LEAN_PATH"] = os.pathsep.join([tmp_dir, str(oma_stage)] + base_lean_path)
                oma_src = str(TASK_DIR / "OMAStreamPrefixReduction.lean")
                oma_olean = os.path.join(tmp_dir, "OMAStreamPrefixReduction.olean")
                rc_o, out_o, err_o, _ = _run_lean_resilient(
                    [lean_exe, "--root=" + str(TASK_DIR), "-o", oma_olean, oma_src],
                    oma_env,
                    cwd=str(TASK_DIR),
                )
                self.assertEqual(rc_o, 0, f"lean OMAStreamPrefixReduction failed:\n{out_o}\n{err_o}")
                self.assertEqual(err_o.strip(), "", f"Unexpected OMA stderr:\n{err_o}")
                self.assertNotIn("warning:", out_o)
                self.assertIn(
                    "'OMAStreamPrefixReduction.homogeneous_stream_stabilizes_at_finite_prefix' "
                    "depends on axioms:",
                    out_o,
                )
                self.assertNotIn("sorryAx", out_o)
                self.assertNotIn("ofReduceBool", out_o)

                rc_olc, out_olc, err_olc, _ = _run_lean_resilient(
                    [lc_exe, "-v", "OMAStreamPrefixReduction"],
                    oma_env,
                    cwd=tmp_dir,
                )
                self.assertEqual(
                    rc_olc, 0, f"leanchecker OMAStreamPrefixReduction failed:\n{out_olc}\n{err_olc}"
                )
                self.assertIn("replaying OMAStreamPrefixReduction", out_olc + err_olc)


if __name__ == "__main__":
    unittest.main()
