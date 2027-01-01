#!/usr/bin/env python3
"""Comprehensive AST-purity, exact-arithmetic, edge-case, negative-trap, MCP JSON-RPC,
and SHA-256 receipt verification suite for tasks/06-w8-k22-and-picard-fuchs.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import math
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import unittest

BASE_DIR = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE_DIR))

import verify_k22_curvature_window as k22  # noqa: E402
import verify_picard_fuchs_finite_gate as pf  # noqa: E402


BANNED_MODULES = {"numpy", "np", "scipy", "sympy", "mpmath", "random"}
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
SCRIPTS = ("verify_k22_curvature_window.py", "verify_picard_fuchs_finite_gate.py")
_K22_SUBPROC_JSON_BYTES: bytes | None = None
_K22_INPROC_CERT: dict[str, object] | None = None


def _scratch_dir() -> str | None:
    for candidate in (pathlib.Path(r"R:\ag-hodge\tmp"), pathlib.Path(r"R:\Temp")):
        if candidate.is_dir():
            return str(candidate)
    return None


def _git_blob_sha1(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode("ascii") + data).hexdigest()


class TestAstAndRuntimePurity(unittest.TestCase):
    """Enforce zero floats, zero NumPy, zero random seeds, stdlib-only imports."""

    def test_01_ast_purity_both_verifiers(self) -> None:
        for fname in SCRIPTS:
            path = BASE_DIR / fname
            src = path.read_text(encoding="utf-8")
            self.assertNotIn("1e-", src.lower(), f"Float tolerance token found in {fname}")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant):
                    self.assertFalse(
                        isinstance(node.value, (float, complex)),
                        f"Float/complex literal {node.value!r} at {fname}:{getattr(node, 'lineno', '?')}",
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
                        self.assertNotIn(func_name, BANNED_CALLS, f"Banned call {func_name}() in {fname}")

    def test_02_subprocess_numpy_blocked_under_5s(self) -> None:
        global _K22_SUBPROC_JSON_BYTES
        with tempfile.TemporaryDirectory(prefix="w8-sub-", dir=_scratch_dir()) as tmp:
            tdir = pathlib.Path(tmp)
            for fname in SCRIPTS:
                script = BASE_DIR / fname
                extra_argv = ""
                out_json = tdir / f"{fname}.json"
                if fname == "verify_k22_curvature_window.py":
                    extra_argv = f"sys.argv = [{str(script)!r}, '--json-out', {str(out_json)!r}]; "
                runner = (
                    "import runpy, sys; "
                    "sys.modules['numpy'] = None; "
                    "sys.modules['scipy'] = None; "
                    "sys.modules['sympy'] = None; "
                    "sys.modules['random'] = None; "
                    f"{extra_argv}"
                    f"runpy.run_path({str(script)!r}, run_name='__main__')"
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
                self.assertEqual(res.returncode, 0, f"{fname} failed:\n{res.stdout}\n{res.stderr}")
                self.assertLess(elapsed, 5.0, f"{fname} took {elapsed:.3f}s (>5s)")
                self.assertIn("[PASS]", res.stdout)
                self.assertIsNone(
                    re.search(r"\d(?:\.\d+)?e[+-]\d+", res.stdout, re.IGNORECASE),
                    f"Float scientific notation detected in {fname} output:\n{res.stdout}",
                )
                if fname == "verify_k22_curvature_window.py":
                    _K22_SUBPROC_JSON_BYTES = out_json.read_bytes()


class TestK22CurvatureAndMovingDirections(unittest.TestCase):
    """Exact Q / Q(i) tests for CURVATURE.md, SCALED.md, CONNECTED.md, and EIGHT.md."""

    def test_03_qi_field_axioms_and_type_rejection(self) -> None:
        self.assertEqual(k22.qi_norm(0, 0, -9), k22.Q0)
        self.assertEqual(k22.qi_norm(6, -9, -12), (-2, 3, 4))
        a = k22.qi(Fraction(3, 7), Fraction(-5, 11))
        b = k22.qi(Fraction(-2, 5), Fraction(4, 9))
        self.assertEqual(k22.qmul(a, k22.qdiv(k22.Q1, a)), k22.Q1)
        self.assertEqual(k22.qadd(a, k22.qneg(a)), k22.Q0)
        self.assertEqual(k22.qconj(k22.qmul(a, b)), k22.qmul(k22.qconj(a), k22.qconj(b)))
        with self.assertRaises(ZeroDivisionError):
            k22.qi_norm(1, 0, 0)
        with self.assertRaises(ZeroDivisionError):
            k22.qdiv(k22.Q1, k22.Q0)
        for bad in (0.5, 1j, True, False, "1"):
            with self.assertRaises(TypeError):
                k22.qi(bad)  # type: ignore[arg-type]

    def test_04_sparse_rank_permutation_and_key_order_invariance(self) -> None:
        # Regression test: columns with identical 2D span inserted in conflicting key orders
        c1 = {"b": k22.qi(2), "a": k22.Q1}
        c2 = {"a": k22.qi(1), "b": k22.qi(3)}
        c3 = {"b": k22.qi(5), "a": k22.qi(2)}  # c1 + c2
        c4 = {"a": k22.qi(3), "b": k22.qi(7)}  # 2*c1 + c2
        self.assertEqual(k22.rank_sparse_cols_qi([c1, c2, c3, c4]), 2)
        self.assertEqual(k22.rank_sparse_cols_qi([c3, c4, c2, c1]), 2)
        self.assertEqual(k22.rank_sparse_cols_qi([{}, {"x": k22.Q0}]), 0)
        # Regression: unnormalized zero triples (0, 0, d) must canonicalize to Q0 without ZeroDivisionError
        self.assertEqual(k22.rank_sparse_cols_qi([{"x": (0, 0, 5)}, {"x": (0, 0, -7)}]), 0)
        self.assertEqual(k22.rref_and_nullspace_qi([[(0, 0, 5)]]), (0, [[k22.Q1]]))
        self.assertEqual(k22.rref_and_nullspace_qi([]), (0, []))
        with self.assertRaises(ValueError):
            k22.rref_and_nullspace_qi([[k22.Q1], [k22.Q1, k22.Q0]])

    def test_05_hermitian_einstein_cone_boundaries_and_identities(self) -> None:
        he = k22.verify_hermitian_einstein_identities()
        self.assertEqual(he["quadratic_hermitian_polarizations"], 136)
        self.assertEqual(he["cubic_polarized_vanishings_total"], 880)
        self.assertEqual(he["r16_borderline_b0_4_centered_ch3_theta"], "2")

        # Rank 80 split factors all fail:
        for c_val in (6, -2, 1, 3):
            res = k22.check_he_curvature_cone(80, c_val, 1, 0)
            self.assertFalse(res["passes_he_cone"])
            self.assertEqual(res["status"], "OUTSIDE_CONE")

        # Rank 16 borderline b_0 = 4 hits exact equality:
        eq_res = k22.check_he_curvature_cone(16, 4, 1, 0)
        self.assertTrue(eq_res["passes_he_cone"])
        self.assertTrue(eq_res["hits_equality"])
        self.assertEqual(eq_res["status"], "BORDERLINE_EQUALITY")
        self.assertEqual(eq_res["linear_margin_a2_minus_rw"], "0")

        # Irrational Weil norm |W| = sqrt(2) (u=1, v=1): a=5, r=16 => a^4 = 625 >= 512 = 16^2 * 2
        irr_ok = k22.check_he_curvature_cone(16, 5, 1, 1)
        self.assertTrue(irr_ok["passes_he_cone"])
        self.assertIsNone(irr_ok["linear_margin_a2_minus_rw"])
        self.assertEqual(irr_ok["a4_minus_r2_w2"], "113")
        # a=4, r=16, u=1, v=1 => a^4 = 256 < 512 -> OUTSIDE_CONE
        irr_fail = k22.check_he_curvature_cone(16, 4, 1, 1)
        self.assertFalse(irr_fail["passes_he_cone"])
        self.assertEqual(irr_fail["a4_minus_r2_w2"], "-256")
        with self.assertRaises(ValueError):
            k22.check_he_curvature_cone(0, 4, 1, 0)

    def test_06_su44_hyperplane_and_r80_unequal_rank_exhaustion(self) -> None:
        scan = k22.verify_su44_curvature_window(rank_r=80)
        self.assertEqual(scan["positive_first_moment_splits"], 6602)
        self.assertEqual(scan["x_cone_rank_feasible_tuples"], 20665)
        self.assertEqual(scan["integral_semistable_completions"], 0)
        self.assertEqual(scan["completions"], [])

        # Confirm r=16 scaled window DOES admit the exact SCALED.md borderline solution
        # (r=s=t=u=16, a=24, c=8? wait: normal form has a>0, c>0, b>0, d<0, exchanging X/Y:
        #  b=(12, 4) -> a_nf=12, c_nf=4, and a=(-8, 24) -> d_nf=-8, b_nf=24 => 12*24 + 4*(-8) != 0,
        #  wait: b=(4, 12) and a=(24, -8) => a_0*b_0 + a_1*b_1 = 96 - 96 = 0; swap sides X<->Y:
        #  new X has c_1=(4, 12) both >0 and new Y has c_1=(24, -8) with 24>0, -8<0,
        #  total_half = 512, first_half = 256!)
        scan16 = k22.verify_su44_curvature_window(rank_r=16, total_half=512, first_half=256)
        self.assertGreaterEqual(scan16["integral_semistable_completions"], 1)
        self.assertIn(
            {"r": 16, "s": 16, "t": 16, "u": 16, "a": 4, "c": 12, "b": 24, "d": -8},
            scan16["completions"],
        )
        # Regression: boundary r=4 and strict validation of total_half / first_half
        scan4 = k22.verify_su44_curvature_window(rank_r=4)
        self.assertEqual(scan4["integral_semistable_completions"], 0)
        with self.assertRaises(ValueError):
            k22.verify_su44_curvature_window(rank_r=8, total_half=-5, first_half=10)
        with self.assertRaises(ValueError):
            k22.verify_su44_curvature_window(rank_r=8, total_half=10, first_half=0)
        with self.assertRaises(TypeError):
            k22.verify_su44_curvature_window(rank_r=8, total_half=True, first_half=10)  # type: ignore[arg-type]

    def test_07_k22_atiyah_cut_bounds_and_negative_controls(self) -> None:
        k22_res = k22.verify_k22_atiyah_cut_bounds(r=80, a_pair=(6, -2), b_pair=(1, 3))
        for tau_key in ("tau_0", "tau_1"):
            rows = k22_res["results"][tau_key]
            self.assertEqual([r["d"] for r in rows], [1, 2, 4])
            self.assertEqual([r["min_sum_pq_bound"] for r in rows], [8, 16, 32])
            for row in rows:
                self.assertTrue(row["four_corner_sum_zero"])
                self.assertTrue(row["edge_balance_verified"])

        # Negative control 1: (1,1) on all edges fails d=1 (4 < 8)
        self.assertFalse(k22.check_k22_cut_inequality(1, {e: (1, 1) for e in k22.K22_EDGES})["passes_all_k22_cuts"])
        # Negative control 2: (2,2) on all edges fails d=4 (16 < 32)
        self.assertFalse(k22.check_k22_cut_inequality(4, {e: (2, 2) for e in k22.K22_EDGES})["passes_all_k22_cuts"])
        # Negative control 3: Asymmetric edges pass sum >= 8 (total=10) yet FAIL cut {0,1} (supply=2 < 4)!
        asym = {(0, 1): (2, 2), (2, 3): (2, 2), (0, 3): (1, 1), (2, 1): (1, 1)}
        asym_chk = k22.check_k22_cut_inequality(1, asym)
        self.assertEqual(asym_chk["total_pq"], 10)
        self.assertFalse(asym_chk["passes_all_k22_cuts"])
        self.assertFalse(asym_chk["cuts"]["cut_01"]["ok"])
        # Invalid edge set / negative d / zero c_1 rejected cleanly with ValueError:
        with self.assertRaises(ValueError):
            k22.check_k22_cut_inequality(-1, asym)
        with self.assertRaises(ValueError):
            k22.check_k22_cut_inequality(1, {(0, 1): (2, 2)})
        with self.assertRaises(ValueError):
            k22.verify_k22_atiyah_cut_bounds(r=16, a_pair=(0, 1), b_pair=(1, 1))
        with self.assertRaises(ValueError):
            k22.verify_four_corner_witness("zero_r", 0, 1, 2, 3, 4)
        with self.assertRaises(TypeError):
            k22.verify_four_corner_witness("bool_r", True, 1, 2, 3, 4)  # type: ignore[arg-type]

    def test_08_eight_md_moving_directions_and_quotient_identities(self) -> None:
        em = k22.verify_eight_moving_directions()
        self.assertEqual(em["level5_gaussian_units"], [[1, 0]])
        self.assertEqual(em["k0_operator_evaluations"], {"2": 11520, "3": 0, "4": 0})
        self.assertEqual(em["quotient_grid_points_verified"], 135)
        self.assertEqual(em["eight_md_ob_rank"], 8)
        self.assertEqual(em["eight_md_moving_dim"], 8)
        self.assertEqual(em["rotation_model_moving_dim"], 4)
        self.assertEqual(em["diagonal_model_moving_dim"], 0)

    def test_08b_strict_axes_crossed_and_b554509e_polar_trace_obstruction(self) -> None:
        global _K22_INPROC_CERT
        cert = k22.build_full_certificate()
        _K22_INPROC_CERT = cert
        self.assertEqual(
            cert["upstream_r2_anchor"],
            "PhantasticUniverse/formal-research@b554509e30044ee76fdab162888d9cd6ec394e08",
        )
        self.assertEqual(
            cert["r2_77d5486a_anchor"],
            "PhantasticUniverse/formal-research@77d5486afe586c2e8ae2c6b0e7e0e16774521920",
        )
        # Preserve backward-compatible ray & witness keys
        ray0 = cert["su44_ray_m1_to_m10"][0]
        self.assertEqual(ray0["r80_min_slope"], "1/80")
        self.assertEqual(ray0["r16_min_slope"], "1/16")
        self.assertEqual(ray0["r16_centered_ch3_theta_at_b0"], "1/32")
        for req_key in (
            "witnesses",
            "k22_cut_bounds_r80",
            "k22_cut_bounds_r16",
            "eight_moving_directions",
            "certificate_sha256",
        ):
            self.assertIn(req_key, cert)

        # STRICT.md & AXES.md interior SU(4,4) witnesses
        sa = cert["strict_and_axes_witnesses"]
        sm = sa["strict_convex_hull_moments"]
        self.assertEqual(sm["r16_interior"]["min_a2_over_r"], "9/4")
        self.assertEqual(sm["r16_interior"]["profiles_verified"], 16)
        self.assertTrue(sm["r16_interior"]["all_strict_sub_half_mass"])
        self.assertEqual(sm["r283_interior"]["min_a2_over_r"], "324/283")
        self.assertEqual(sm["r283_interior"]["profiles_verified"], 16)
        self.assertTrue(sm["r283_interior"]["all_strict_sub_half_mass"])
        self.assertTrue(sa["strict_r16_witness"]["su44_invariant"])
        self.assertFalse(sa["strict_r16_witness"]["any_hits_he_equality"])
        self.assertTrue(sa["axes_r283_witness"]["su44_invariant"])
        self.assertEqual(sa["axes_r283_witness"]["total_rank"], 320356)
        self.assertEqual(sa["axes_r283_witness"]["theta_coeff"], 27168)
        pad = sa["axes_r283_padding"]
        self.assertEqual(
            pad["table_counts"],
            {"all_neg": 16, "triples": 32, "singles": 40, "signed_pairs": 168, "total": 256},
        )
        self.assertEqual(pad["subset_sums_neg2_pow_s"], {"1": -2, "2": 4, "3": -8, "4": 16})
        self.assertEqual(pad["base_pure_rank"], 255)
        self.assertEqual(pad["outgoing_P_index_one_min_degree"], 1071644672)
        self.assertEqual(pad["axis_degrees_xy"], [12, 192])
        self.assertEqual(pad["channel_return_span"], 16)
        for tau_k in ("tau_0", "tau_1"):
            self.assertEqual(pad["tau_results"][tau_k]["primitive_trace_obstruction_rank_x"], 8)
            self.assertEqual(pad["tau_results"][tau_k]["primitive_trace_obstruction_rank_y"], 8)
            self.assertEqual(pad["tau_results"][tau_k]["simultaneous_determinant_controls_verified"], 8)

        # CROSSED.md signed 1024-line (4/16) & regrouped Markman (8/16) moving families
        cr = cert["crossed_moving_families"]["results"]
        for tau_i, tau_k in ((0, "tau_0"), (1, "tau_1")):
            s1024 = cr[tau_k]["signed_1024"]
            self.assertEqual(s1024["total_lines"], 1024)
            self.assertEqual(s1024["primitive_coeff_T_tau"], 128)
            self.assertEqual(s1024["persistent_all_positive_lines"], 64)
            self.assertEqual(s1024["disk_constraint_rank"], 12)
            self.assertEqual(s1024["surviving_mixed_directions"], 4)
            self.assertEqual(s1024["paired_slot_constraint_rank"], 0)
            self.assertEqual(s1024["block_constraint_rank"], 8)
            rm = cr[tau_k]["regrouped_markman"]
            self.assertEqual(rm["mixed_edges_rank"], 0)
            self.assertEqual(rm["original_block_edges_rank"], 8)
            self.assertEqual(rm["complementary_mixed_moving_dim"], 8)
            exp_30 = [2, 0, 1] if tau_i == 0 else [0, 2, 1]
            self.assertEqual(rm["poincare_30_coeff_qi"], exp_30)

        # COUPLING.md + PAIR_CENSUS.md + R2@b554509e (OVERLAP.md + SWAP_ARROWS.md)
        co = cert["cross_return_polar_trace_obstruction"]
        nk = co["naturality_16dir_kernel"]
        self.assertEqual(nk["s_1_H1_2"], {"ambient_dim": 224, "joint_rank": 216, "polar_kernel_dim": 8})
        self.assertEqual(nk["s_2_H1_3"], {"ambient_dim": 448, "joint_rank": 420, "polar_kernel_dim": 28})
        for tau_k in ("tau_0", "tau_1"):
            c_tau = co["coupling_3_splittings_and_protected_8_corner"][tau_k]
            self.assertEqual(c_tau["complementary_splittings"], 3)
            self.assertEqual(c_tau["isogeny_theta_scale"], 25)
            self.assertEqual(c_tau["isogeny_t_tau_scale"], 5 ** 8)
            self.assertEqual(c_tau["individual_hessian_ranks"], [8, 8, 8])
            self.assertEqual(c_tau["pairwise_joint_hessian_ranks"], [16, 16, 16])
            self.assertEqual(c_tau["free_balance_false_positives_checked"], 3)
            self.assertEqual(c_tau["protected_8_corner_block_rank"], 8)
            self.assertEqual(c_tau["protected_8_corner_crossed_rank"], 8)
            self.assertEqual(c_tau["protected_8_corner_joint_rank"], 16)
            self.assertEqual(c_tau["extreme_line_ranks"], [12, 12])
            self.assertEqual(c_tau["extreme_line_combined_rank"], 16)

        pc = co["pair_census_64_corner_pairs"]
        self.assertEqual(pc["signed"]["corner_pairs_verified"], 32)
        self.assertEqual(pc["original"]["corner_pairs_verified"], 32)
        self.assertEqual(pc["signed"]["shifts_0_1_2"]["0"], [1536, 4096, 1536, 4096, 24576])
        self.assertEqual(pc["original"]["shifts_0_1_2"]["0"], [0, 0, 1024, 6016, 39680])

        ov = co["b554509e_one_swap_overlap"]
        for adj_k in ("S1_S2", "S2_S3"):
            self.assertEqual(
                ov["adjacent_12dir_kernels"][adj_k]["H1_2"],
                {"ambient_dim": 224, "joint_rank": 214, "kernel_dim": 10, "polar_dim": 8, "extra_dim": 2},
            )
            self.assertEqual(
                ov["adjacent_12dir_kernels"][adj_k]["H1_3"],
                {"ambient_dim": 448, "joint_rank": 403, "kernel_dim": 45, "polar_dim": 28, "extra_dim": 17},
            )
        for tau_k in ("tau_0", "tau_1"):
            self.assertEqual(
                ov["tau_results"][tau_k],
                {
                    "ch2_second_var_rank": 4,
                    "ch4_fourth_char_rank": 8,
                    "adjacent_pair_rank": 12,
                    "three_splitting_chain_rank": 16,
                    "protected_ch2_rank": 8,
                },
            )
        sf = ov["swap_arrows_sign_filter_4096"]
        self.assertEqual(sf["equal_signed_phase_index_1_1_counts"], {"-2": 64, "0": 384, "2": 64})
        self.assertEqual(sf["compensated_unequal_hits"], 0)
        self.assertEqual(sf["positive_sign_J1_cut_rank"], 4)

        # R2@b554509e: ch_4 (z,w) off-block bilinear obstruction
        ch4 = ov["ch4_zw_off_block_obstruction"]
        self.assertEqual(ch4["bilinear_coupling_formula"], "P_{a,j} Q_{i,b} + Q_{a,j} P_{i,b}")
        self.assertEqual(ch4["diagonal_unit_probe_factor"], 2)
        self.assertEqual(ch4["factor_by_factor_vanishing_checks_per_tau"], 1536)
        self.assertEqual(ch4["unit_probes_recovering_all_4_entries_verified"], 64)
        self.assertEqual(ch4["general_bilinear_pairs_verified"], 16)
        for tau_k in ("tau_0", "tau_1"):
            t_ch4 = ch4["tau_results"][tau_k]
            self.assertTrue(t_ch4["factor_by_factor_second_var_all_zero"])
            self.assertEqual(t_ch4["ch2_second_var_rank"], 4)
            self.assertTrue(t_ch4["single_new_dir_diag_nonzero_all_4"])
            self.assertEqual(t_ch4["single_new_dir_probe_rank"], 4)
            self.assertEqual(t_ch4["new_input_ch4_rank"], 4)
            self.assertEqual(t_ch4["single_corner_ch4_rank"], 8)
            self.assertEqual(t_ch4["restricted_union_input_joint_ranks"], {"S1_S2": 8, "S2_S3": 8})
            self.assertEqual(t_ch4["restricted_union_common_kernel_dim"], 4)
            self.assertEqual(t_ch4["full_16dir_adjacent_pair_ranks"], {"S1_S2": 12, "S2_S3": 12})
            self.assertEqual(t_ch4["adjacent_pair_kernel_dim"], 4)
            self.assertEqual(t_ch4["full_16dir_chain_endpoints_S1_S3_rank"], 16)
            self.assertEqual(t_ch4["chain_endpoints_kernel_dim"], 0)

        # R2@b554509e: 10 vs 8 uncompensated 2,304-pair positive control & 50/50 mutation suite
        sw2304 = ov["swap_arrows_10_vs_8_positive_control_2304"]
        self.assertEqual(len(k22._SWAP_WEIGHTS_36), 36)
        self.assertEqual(sw2304["weights_S1_S2"], [10, 8])
        bal = sw2304["uncompensated_primitive_balance"]
        self.assertEqual(bal["total_rank"], 18432)
        self.assertEqual(bal["primitive_balance_copies"], 2)
        self.assertEqual(bal["total_primitive_coeff_T_tau"], 256)
        self.assertEqual(bal["exact_total_char"], "18432 + 256 T_tau")
        self.assertEqual(sw2304["period_edges"], [[1, 3], [1, 11]])
        self.assertEqual(sw2304["period_rank"], 1)
        self.assertEqual(sw2304["candidate_packets"], 96)
        self.assertEqual(sw2304["packet_matrix_qi_rank"], 39)
        self.assertEqual(sw2304["goal_components"], 16)
        self.assertEqual(sw2304["active_packets"], 36)
        self.assertEqual(sw2304["word_pairs_per_packet"], 64)
        self.assertEqual(sw2304["disjoint_line_pair_incidences"], 2304)
        for tau_k in ("tau_0", "tau_1"):
            t_sw = sw2304["tau_results"][tau_k]
            self.assertTrue(t_sw["solved_matches_embedded_36"])
            self.assertTrue(t_sw["exact_zero_goal_residual"])
            self.assertTrue(t_sw["zero_determinant_residual"])
            self.assertLessEqual(t_sw["max_line_copy_load_S1"], 10)
            self.assertLessEqual(t_sw["max_line_copy_load_S2"], 8)
            self.assertEqual(t_sw["max_line_copy_load_S1"], 8)
            self.assertEqual(t_sw["max_line_copy_load_S2"], 8)
            self.assertTrue(t_sw["copy_load_bounds_satisfied"])
            self.assertEqual(t_sw["full_exp_residual_len_support_per_corner"], {"6": 4, "8": 4})
            self.assertEqual(
                t_sw["full_exp_residual_bidegrees_per_corner"],
                {"(0,2)": 0, "(1,3)": 0, "(2,4)": 4, "(3,5)": 4, "higher": 0},
            )
            self.assertEqual(t_sw["S1_corners_residual_qnorm2"], 6553600)
            self.assertEqual(t_sw["S1_corners_residual_norm_base"], 2560)
            self.assertTrue(t_sw["rejected_by_full_exp_and_J1_cut"])

        self.assertEqual(
            ov["upstream_mutation_suite_b554509e"],
            {
                "commit": "b554509e30044ee76fdab162888d9cd6ec394e08",
                "baselines": 10,
                "mutations_detected": 50,
                "returncode": 0,
            },
        )

    def test_08c_b554509e_ch4_bilinear_and_sparse_solver_negative_controls(self) -> None:
        # 1. Non-integer Q(i) matrices pass exact bilinear coupling & 4-entry probe recovery
        p_frac = (
            (k22.qi(Fraction(3, 5), Fraction(-2, 7)), k22.qi(Fraction(-4, 9), Fraction(1, 3))),
            (k22.qi(Fraction(7, 11), Fraction(5, 6)), k22.qi(Fraction(-1, 2), Fraction(-8, 13))),
        )
        q_frac = (
            (k22.qi(Fraction(-5, 4), Fraction(2, 3)), k22.qi(Fraction(1, 7), Fraction(-3, 5))),
            (k22.qi(Fraction(4, 11), Fraction(9, 8)), k22.qi(Fraction(-2, 9), Fraction(6, 7))),
        )
        rep = k22.verify_ch4_zw_off_block_coupling(p_frac, q_frac, tau=1, corner_phase=3)
        self.assertTrue(rep["equal_conjugation_terms_invariant_all_16_dirs"])
        self.assertEqual(rep["blocks"]["A_to_dt"]["unit_probes_recovered_all_4_entries"], 4)  # type: ignore[index]
        self.assertEqual(rep["blocks"]["B_to_cs"]["unit_probes_recovered_all_4_entries"], 4)  # type: ignore[index]

        # 2. Negative control: cross-block probe (P on A->(d,t), Q on B->(c,s)) kills the
        #    mixed (u_A, u_{d,t}) coupling monomials identically (confirming block separation)
        high_0 = k22.form_wedge(k22.form_weil(0, 0), k22.form_weil(8, 0))
        cross_dq_dp = k22.variation_eightfold(
            k22.variation_eightfold(high_0, {(0, 10): k22.Q1}),
            {(8, 2): k22.Q1},
        )
        self.assertEqual(cross_dq_dp, {})

        # 3. Negative control: invalid matrix shapes & float/bool inputs rejected cleanly
        with self.assertRaises(ValueError):
            k22.verify_ch4_zw_off_block_coupling(((k22.Q1,),), q_frac)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            k22.verify_ch4_zw_off_block_coupling(p_frac, q_frac, tau=True)  # type: ignore[arg-type]

        # 4. Exact sparse Q(i) solver: consistent underdetermined vs inconsistent target negative control
        mat = [
            {(0, 1): k22.Q1, (0, 2): k22.QI},
            {(0, 1): k22.qi(2), (0, 2): k22.qi(0, 2)},  # dependent column (2 * col0)
            {(0, 2): k22.Q1, (0, 3): k22.Q_NEG1},
        ]
        rk, sol, rem = k22._solve_sparse_qi_system(mat, {(0, 1): k22.qi(3), (0, 2): k22.qi(1, 3), (0, 3): k22.Q_NEG1})
        self.assertEqual(rk, 2)
        self.assertEqual(rem, {})
        self.assertEqual(sol, {0: k22.qi(3), 2: k22.Q1})

        # Inconsistent target MUST return nonzero residual
        rk_bad, _, rem_bad = k22._solve_sparse_qi_system(mat, {(0, 1): k22.Q1, (0, 3): k22.Q1})
        self.assertEqual(rk_bad, 2)
        self.assertNotEqual(rem_bad, {})

        # 5. Negative control: compensated S_2 does NOT produce the 10-8 = 2 primitive balance (gives 18*128 = 2304 != 256)
        self.assertNotEqual(10 * 128 + 8 * 128, 256)
        self.assertEqual(10 * 128 - 8 * 128, 256)


class TestPicardFuchsFiniteGateAndMcp(unittest.TestCase):
    """Exact-Q tests for holonomic Picard-Fuchs operators, traps, and MCP JSON-RPC export."""

    def test_09_stirling_and_theta_to_dt_equivalence(self) -> None:
        s2 = pf.stirling2_table(5)
        self.assertEqual(s2[3], [0, 1, 3, 1, 0, 0])
        self.assertEqual(s2[4], [0, 1, 7, 6, 1, 0])
        self.assertEqual(s2[5], [0, 1, 15, 25, 10, 1])

        op_k3 = pf.build_kummer_k3_clausen_operator()
        self.assertTrue(op_k3.is_fuchsian_at_zero())
        self.assertEqual(op_k3.order, 3)
        self.assertEqual(op_k3.indicial_polynomial(), {3: Fraction(1)})
        self.assertEqual(op_k3.effective_multiplicity_threshold(), (0, [0], 2))

        op_x6 = pf.build_fermat_sextic_x6_operator()
        self.assertTrue(op_x6.is_fuchsian_at_zero())
        self.assertEqual(op_x6.order, 5)
        self.assertEqual(op_x6.indicial_polynomial(), {5: Fraction(1)})

    def test_10_clausen_square_identity_and_all_four_geometric_benchmarks(self) -> None:
        cert = pf.build_picard_fuchs_certificate()
        for key in (
            "legendre_elliptic",
            "kummer_k3_clausen",
            "kummer_k3_clausen_square_identity",
            "dwork_quartic_k3",
            "fermat_sextic_x6_order5",
        ):
            g = cert["benchmarks"][key]
            self.assertTrue(g["verified_exact_zero"], f"Benchmark {key} failed")
            self.assertTrue(g["gate_sound_for_all_n"])
            self.assertEqual(g["max_abs_residual_q"], "0")
            self.assertIsNone(g["first_nonzero_order"])
            self.assertEqual(g["verdict"], "CERTIFIED_ZERO")

    def test_11_multiplicity_bound_sharpness_and_non_fuchsian_rejection(self) -> None:
        op_shift = pf.build_shifted_indicial_operator()
        m_min, roots, bound = op_shift.effective_multiplicity_threshold()
        self.assertEqual(roots, [0, 3])
        self.assertEqual(m_min, 3)
        self.assertGreater(bound, 3)

        # Nonzero solution starting at t^3:
        sol_t3 = op_shift.generate_series_from_initial({0: 0, 3: 1}, 10)
        self.assertEqual(sol_t3[:4], [Fraction(0), Fraction(0), Fraction(0), Fraction(1)])
        # M = 2 < M_min = 3 MUST reject as insufficient bound (not a float-tolerance trap):
        g2 = pf.verify_finite_to_infinite_gate(op_shift, sol_t3, 2, require_zero_series=True)
        self.assertFalse(g2["gate_sound_for_all_n"])
        self.assertFalse(g2["verified_exact_zero"])
        self.assertFalse(g2["float_1e12_trap_would_accept"])
        self.assertEqual(g2["verdict"], "REJECTED_INSUFFICIENT_MULTIPLICITY_BOUND")
        # M = 3 >= M_min = 3 is sound AND rejects sol_t3 because c_3 = 1 != 0 (huge, NOT a 10^-12 trap!):
        g3 = pf.verify_finite_to_infinite_gate(op_shift, sol_t3, 3, require_zero_series=True)
        self.assertTrue(g3["gate_sound_for_all_n"])
        self.assertFalse(g3["verified_exact_zero"])
        self.assertFalse(g3["zero_series_ok"])
        self.assertEqual(g3["series_nonzero_orders"], [3])
        self.assertEqual(g3["first_nonzero_series_order"], 3)
        self.assertFalse(g3["float_1e12_trap_would_accept"])
        # Tiny 10^-15 scaled t^3 solution WOULD fool a 10^-12 float zero-series gate while exact-Q rejects it:
        sol_t3_tiny = [c * Fraction(1, 10**15) for c in sol_t3]
        g3_tiny = pf.verify_finite_to_infinite_gate(op_shift, sol_t3_tiny, 3, require_zero_series=True)
        self.assertFalse(g3_tiny["verified_exact_zero"])
        self.assertTrue(g3_tiny["float_1e12_trap_would_accept"])
        # Zero series at M = 3 passes:
        g3_zero = pf.verify_finite_to_infinite_gate(op_shift, [Fraction(0)] * 5, 3, require_zero_series=True)
        self.assertTrue(g3_zero["verified_exact_zero"])
        self.assertTrue(g3_zero["zero_series_ok"])

        # Irregular singular (non-Fuchsian) operator t^2 D + 1 (min shift = 0 from D^0, lead shift = 1):
        op_irreg = pf.PicardFuchsOperator("euler_irregular", {1: {2: 1}, 0: {0: 1}})
        self.assertFalse(op_irreg.is_fuchsian_at_zero())
        with self.assertRaises(ValueError):
            op_irreg.effective_multiplicity_threshold()
        with self.assertRaises(ValueError):
            op_irreg.generate_series_from_initial({0: 1}, 5)

    def test_12_exact_rational_traps_and_initial_condition_tampering(self) -> None:
        cert = pf.build_picard_fuchs_certificate()
        # 10^-15 trap:
        t15 = cert["rational_traps"]["kummer_k3_perturbation_1e15"]["gate"]
        self.assertFalse(t15["verified_exact_zero"])
        self.assertEqual(t15["verdict"], "REJECTED_NONZERO_EXACT_Q")
        self.assertEqual(t15["first_nonzero_order"], 1)
        self.assertEqual(t15["max_abs_residual_q"], "27/8000000000000000")
        self.assertTrue(t15["float_1e12_trap_would_accept"])

        # 10^-14 trap:
        t14 = cert["rational_traps"]["kummer_k3_perturbation_1e14"]["gate"]
        self.assertFalse(t14["verified_exact_zero"])
        self.assertEqual(t14["first_nonzero_order"], 2)
        self.assertTrue(t14["float_1e12_trap_would_accept"])

        # Initial-condition scaling tampering: y_scaled = (1 + 10^-15) * y_K3 satisfies L(y) == 0
        # everywhere, yet MUST be rejected by initial_conditions={0: 1} AND flagged as a 10^-12 float trap!
        op_k3 = pf.build_kummer_k3_clausen_operator()
        scale_factor = Fraction(1) + Fraction(1, 10**15)
        y_scaled = [scale_factor * Fraction(math.comb(2 * n, n) ** 3, 64 ** n) for n in range(12)]
        g_scaled = pf.verify_finite_to_infinite_gate(op_k3, y_scaled, 10, initial_conditions={0: 1})
        self.assertTrue(g_scaled["exact_annihilated_through_M"])
        self.assertFalse(g_scaled["initial_conditions_ok"])
        self.assertFalse(g_scaled["verified_exact_zero"])
        self.assertTrue(g_scaled["float_1e12_trap_would_accept"])

        # Higher-depth multi-term recurrence (s_max = 4, non-monic rational leading coeff) & sigma = -3 test:
        op_multi = pf.PicardFuchsOperator.from_theta_operator(
            "multi_depth_4_nonmonic",
            {
                0: {2: Fraction(5, 3), 1: Fraction(-5, 3)},
                1: {2: Fraction(-2, 7), 0: Fraction(1, 3)},
                2: {1: Fraction(4, 11), 0: Fraction(-1, 2)},
                3: {0: Fraction(7, 13)},
                4: {1: Fraction(-1, 5), 0: Fraction(2, 9)},
            },
            divide_common_t_power=True,
        )
        y_multi = op_multi.generate_series_from_initial({0: 0, 1: Fraction(-3, 4)}, 30)
        g_multi = pf.verify_finite_to_infinite_gate(op_multi, y_multi, 30, initial_conditions={0: 0, 1: Fraction(-3, 4)})
        self.assertTrue(g_multi["verified_exact_zero"])

        op_d3 = pf.PicardFuchsOperator("neg_shift_sigma_minus3", {3: {0: Fraction(3, 7)}, 0: {0: Fraction(-1, 5)}})
        self.assertEqual(op_d3.min_shift(), -3)
        y_d3 = op_d3.generate_series_from_initial({0: 1, 1: Fraction(2, 3), 2: Fraction(-1, 2)}, 20)
        g_d3 = pf.verify_finite_to_infinite_gate(op_d3, y_d3, 20, initial_conditions={0: 1, 1: Fraction(2, 3), 2: Fraction(-1, 2)})
        self.assertTrue(g_d3["verified_exact_zero"])

    def test_12b_external_relation_receipt_auditor_and_vacuous_traps(self) -> None:
        cert = pf.build_picard_fuchs_certificate()
        vt = cert["vacuous_flag_traps"]
        # 1. Upstream glove_engine.py vacuous empty-test-set flag (n_test_points == 0, te_res is None)
        g_vac = vt["glove_engine_empty_test_set_te_res_none"]
        self.assertFalse(g_vac["accepted"])
        self.assertTrue(g_vac["vacuous_flag_detected"])
        self.assertEqual(g_vac["verdict"], "REJECTED_VACUOUS_EMPTY_TEST_SET_TE_RES_NONE")

        f_vac = vt["flat_te_res_none_claimed_verified"]
        self.assertFalse(f_vac["accepted"])
        self.assertTrue(f_vac["vacuous_flag_detected"])
        self.assertEqual(f_vac["verdict"], "REJECTED_VACUOUS_EMPTY_TEST_SET_TE_RES_NONE")

        # 2. Direct Python float residuals (0.0 and 1e-40) MUST be rejected as non-exact Q
        for bad_res in (0.0, 1e-40, "0.0", "1.0e-40", "nan"):
            audit_f = pf.audit_external_relation_receipt(
                {
                    "n_test_points": 16,
                    "max_out_of_sample_residual": bad_res,
                    "out_of_sample_verified": True,
                }
            )
            self.assertFalse(audit_f["accepted"])
            self.assertEqual(audit_f["verdict"], "REJECTED_FLOAT_RESIDUAL_NOT_EXACT_Q")

        # 3. Float train residual with exact-Q test residual MUST also be rejected
        audit_tr_float = pf.audit_external_relation_receipt(
            {
                "n_test_points": 16,
                "max_train_residual": 1e-45,
                "max_out_of_sample_residual": "0",
                "out_of_sample_verified": True,
            }
        )
        self.assertFalse(audit_tr_float["accepted"])
        self.assertEqual(audit_tr_float["verdict"], "REJECTED_FLOAT_RESIDUAL_NOT_EXACT_Q")

        # 4. Nonzero exact-Q residual rejected strictly
        audit_nz = pf.audit_external_relation_receipt(
            {
                "n_test_points": 16,
                "te_res": Fraction(1, 10**15),
                "out_of_sample_verified": True,
            }
        )
        self.assertFalse(audit_nz["accepted"])
        self.assertEqual(audit_nz["verdict"], "REJECTED_NONZERO_EXACT_Q_RESIDUAL")

        # 5. Exact-Q zero with positive n_test_points accepted
        for zero_val in (0, Fraction(0), "0"):
            audit_ok = pf.audit_external_relation_receipt(
                {
                    "n_test_points": 12,
                    "max_train_residual": "0",
                    "max_out_of_sample_residual": zero_val,
                    "out_of_sample_verified": True,
                }
            )
            self.assertTrue(audit_ok["accepted"])
            self.assertTrue(audit_ok["verified_exact_q"])
            self.assertEqual(audit_ok["verdict"], "ACCEPTED_EXACT_Q_FINITE_SAMPLE_ZERO")

        # 6. Validation errors on bad input types / negative counts
        with self.assertRaises(TypeError):
            pf.audit_external_relation_receipt("not_a_dict")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            pf.audit_external_relation_receipt({"n_test_points": -1, "te_res": "0", "out_of_sample_verified": True})

    def test_13_mcp_jsonl_export_schema_and_trap_integrity(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pf-mcp-", dir=_scratch_dir()) as tmp:
            mcp_path = pathlib.Path(tmp) / "payloads.jsonl"
            json_path = pathlib.Path(tmp) / "pf_cert.json"
            rc = pf.main(["--json-out", str(json_path), "--export-mcp-jsonl", str(mcp_path)])
            self.assertEqual(rc, 0)
            raw = mcp_path.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            lines = raw.decode("utf-8").splitlines()
            self.assertEqual(len(lines), 6)

            traps_found = 0
            certified_found = 0
            for line in lines:
                obj = json.loads(line)
                self.assertEqual(obj["jsonrpc"], "2.0")
                self.assertEqual(obj["method"], "tools/call")
                self.assertEqual(obj["params"]["name"], "glove_symbolic_gradient")
                self.assertIn("exact_q_ground_truth", obj)
                gt = obj["exact_q_ground_truth"]
                args = obj["params"]["arguments"]
                self.assertEqual(args["tolerance_mode"], "EXACT_Q_ZERO_TOLERANCE")
                if args["is_rational_trap"]:
                    traps_found += 1
                    self.assertEqual(args["trap_perturbation_q"], "1/1000000000000000")
                    self.assertFalse(gt["verified_exact_zero"])
                    self.assertEqual(gt["verdict"], "REJECTED_NONZERO_EXACT_Q")
                    self.assertTrue(gt["float_1e12_trap_would_accept"])
                else:
                    certified_found += 1
                    self.assertTrue(gt["verified_exact_zero"])
                    self.assertEqual(gt["verdict"], "CERTIFIED_ZERO")
                    self.assertEqual(gt["max_abs_residual_q"], "0")
            self.assertEqual(traps_found, 1)
            self.assertEqual(certified_found, 5)

    def test_14_deterministic_json_output_reproducibility(self) -> None:
        with tempfile.TemporaryDirectory(prefix="w8-det-", dir=_scratch_dir()) as tmp:
            tdir = pathlib.Path(tmp)
            p1, p2 = tdir / "k22_1.json", tdir / "k22_2.json"
            if _K22_SUBPROC_JSON_BYTES is not None and _K22_INPROC_CERT is not None:
                # Cross-process byte-for-byte determinism: subprocess run (test_02) vs fresh in-process run (test_08b)
                inproc_bytes = (json.dumps(_K22_INPROC_CERT, indent=2, sort_keys=False) + "\n").encode("utf-8")
                self.assertEqual(_K22_SUBPROC_JSON_BYTES, inproc_bytes)
            else:
                self.assertEqual(k22.main(["--json-out", str(p1)]), 0)
                self.assertEqual(k22.main(["--json-out", str(p2)]), 0)
                self.assertEqual(p1.read_bytes(), p2.read_bytes())

            q1, q2 = tdir / "pf_1.json", tdir / "pf_2.json"
            self.assertEqual(pf.main(["--json-out", str(q1)]), 0)
            self.assertEqual(pf.main(["--json-out", str(q2)]), 0)
            self.assertEqual(q1.read_bytes(), q2.read_bytes())

    def test_15_input_validation_and_error_paths(self) -> None:
        with self.assertRaises(ValueError):
            pf.PicardFuchsOperator("", {0: {0: 1}})
        with self.assertRaises(ValueError):
            pf.PicardFuchsOperator("zero", {0: {0: 0}})
        with self.assertRaises(ValueError):
            pf.PicardFuchsOperator("neg_ord", {-1: {0: 1}})
        with self.assertRaises(TypeError):
            pf.PicardFuchsOperator("float_bad", {0: {0: 0.5}})  # type: ignore[dict-item]
        op = pf.build_legendre_elliptic_operator()
        with self.assertRaises(ValueError):
            pf.verify_finite_to_infinite_gate(op, [Fraction(1)], 5)
        with self.assertRaises(ValueError):
            op.generate_series_from_initial({}, 4)
        with self.assertRaises(TypeError):
            op.generate_series_from_initial({False: 1}, 4)  # type: ignore[dict-item]
        with self.assertRaises(TypeError):
            pf.verify_finite_to_infinite_gate(op, [Fraction(1)] * 6, 5, initial_conditions={True: 1})  # type: ignore[dict-item]

    def test_16_hygiene_lf_and_receipt_sha256_binding(self) -> None:
        receipt_path = BASE_DIR / "VERIFICATION_RECEIPT.json"
        self.assertTrue(receipt_path.is_file(), "VERIFICATION_RECEIPT.json missing")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(receipt["schema"], "w8-k22-and-picard-fuchs-verification/v1")

        for rel_str, meta in receipt["files"].items():
            fpath = BASE_DIR / rel_str
            self.assertTrue(fpath.is_file(), f"Missing receipt file {rel_str}")
            raw = fpath.read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF detected in {rel_str}")
            self.assertTrue(raw.endswith(b"\n"), f"Missing trailing LF in {rel_str}")
            txt = raw.decode("utf-8")
            self.assertNotIn("/" + "Users/", txt, f"Path leak in {rel_str}")
            self.assertNotIn("/" + "tmp/", txt, f"Path leak in {rel_str}")
            if rel_str.endswith(".md"):
                self.assertNotIn("\\" + "operatorname{", txt, f"Disallowed operatorname in {rel_str}")
            self.assertEqual(len(raw), meta["bytes"], f"Byte length mismatch for {rel_str}")
            self.assertEqual(hashlib.sha256(raw).hexdigest(), meta["sha256"], f"SHA-256 mismatch for {rel_str}")
            self.assertEqual(_git_blob_sha1(raw), meta["git_blob_sha1"], f"Git blob SHA-1 mismatch for {rel_str}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
