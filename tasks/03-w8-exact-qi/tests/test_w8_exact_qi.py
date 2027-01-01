#!/usr/bin/env python3
"""Comprehensive unit, AST-purity, edge-case, and algebraic test suite for the exact
Q(i) Python stdlib port of split-weil-eightfold-smoothing (verify_eightfold_lci.py
and verify_order2_and_spin.py).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import math
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

BASE_DIR = pathlib.Path(__file__).resolve().parents[1]
TRACK_REL = pathlib.Path("papers/hodge-conjecture/split-weil-eightfold-smoothing")
W8_DIR = BASE_DIR / TRACK_REL
sys.path.insert(0, str(W8_DIR))

import verify_eightfold_lci as lci  # noqa: E402
import verify_higher_dim_obstructions as hdo  # noqa: E402
import verify_order2_and_spin as spin  # noqa: E402


BANNED_CALL_NAMES = {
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
BANNED_MODULES = {"numpy", "np", "scipy", "sympy", "mpmath", "random"}


class TestAstAndRuntimePurity(unittest.TestCase):
    """Verify zero floats, zero complex literals, zero NumPy, zero random seeds, zero tolerances."""

    def test_ast_purity_both_files(self) -> None:
        for fname in ("verify_eightfold_lci.py", "verify_order2_and_spin.py"):
            path = W8_DIR / fname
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
                        self.assertNotIn(top, BANNED_MODULES, f"Banned import {top} in {fname}")
                        self.assertIn(top, sys.stdlib_module_names, f"Non-stdlib import {top} in {fname}")
                elif isinstance(node, ast.ImportFrom):
                    if node.module:
                        top = node.module.split(".")[0]
                        self.assertNotIn(top, BANNED_MODULES, f"Banned import {top} in {fname}")
                        self.assertIn(top, sys.stdlib_module_names, f"Non-stdlib import {top} in {fname}")
                elif isinstance(node, ast.Call):
                    func_name = None
                    if isinstance(node.func, ast.Name):
                        func_name = node.func.id
                    elif isinstance(node.func, ast.Attribute):
                        func_name = node.func.attr
                    if func_name is not None:
                        self.assertNotIn(
                            func_name,
                            BANNED_CALL_NAMES,
                            f"Banned call {func_name}() at {fname}:{node.lineno}",
                        )

    def test_subprocess_execution_with_numpy_blocked_and_under_15s(self) -> None:
        for fname in ("verify_eightfold_lci.py", "verify_order2_and_spin.py"):
            script = W8_DIR / fname
            runner = (
                "import runpy, sys; "
                "sys.modules['numpy'] = None; "
                "sys.modules['random'] = None; "
                f"runpy.run_path({str(script)!r}, run_name='__main__')"
            )
            t0 = time.perf_counter()
            res = subprocess.run(
                [sys.executable, "-B", "-c", runner],
                capture_output=True,
                text=True,
                check=False,
            )
            elapsed = time.perf_counter() - t0
            self.assertEqual(res.returncode, 0, f"{fname} failed:\n{res.stdout}\n{res.stderr}")
            self.assertLess(elapsed, 15.0, f"{fname} exceeded 15s budget: {elapsed:.3f}s")
            self.assertIn("[PASS]", res.stdout)
            self.assertIsNone(
                re.search(r"\d(?:\.\d+)?e[+-]\d+", res.stdout, re.IGNORECASE),
                f"Float scientific notation in {fname} output:\n{res.stdout}",
            )


class TestQiArithmeticAndEdgeCases(unittest.TestCase):
    """Test Q(i) field axioms, canonical normalization, and invalid-input rejections."""

    def test_field_axioms_and_canonical_forms(self) -> None:
        self.assertEqual(lci.qi_norm(0, 0, -7), lci.Q0)
        self.assertEqual(lci.qi_norm(6, -9, -12), (-2, 3, 4))
        self.assertEqual(lci.qi(Fraction(2, 4), Fraction(-3, 6)), (1, -1, 2))
        self.assertEqual(lci.to_fraction_pair((-2, 3, 4)), (Fraction(-1, 2), Fraction(3, 4)))

        samples = [
            lci.Q0,
            lci.Q1,
            lci.QI,
            lci.qi(-3, 5),
            lci.qi(Fraction(3, 7), Fraction(-5, 11)),
            lci.qi(Fraction(-2, 9), Fraction(4, 15)),
        ]
        for a in samples:
            self.assertEqual(lci.qadd(a, lci.Q0), a)
            self.assertEqual(lci.qadd(lci.Q0, a), a)
            self.assertEqual(lci.qsub(a, a), lci.Q0)
            self.assertEqual(lci.qadd(a, lci.qneg(a)), lci.Q0)
            self.assertEqual(lci.qmul(a, lci.Q1), a)
            self.assertEqual(lci.qmul(a, lci.Q0), lci.Q0)
            self.assertEqual(lci.qmul(a, lci.qconj(a)), lci.qi(lci.qnorm2(a)))
            if a != lci.Q0:
                inv_a = lci.qdiv(lci.Q1, a)
                self.assertEqual(lci.qmul(a, inv_a), lci.Q1)
                self.assertEqual(lci.qdiv(a, a), lci.Q1)

        for a in samples[2:]:
            for b in samples[2:]:
                for c in samples[2:]:
                    self.assertEqual(lci.qadd(a, b), lci.qadd(b, a))
                    self.assertEqual(lci.qmul(a, b), lci.qmul(b, a))
                    self.assertEqual(
                        lci.qmul(a, lci.qadd(b, c)),
                        lci.qadd(lci.qmul(a, b), lci.qmul(a, c)),
                    )
                    self.assertEqual(lci.qconj(lci.qmul(a, b)), lci.qmul(lci.qconj(a), lci.qconj(b)))

    def test_error_paths_qi(self) -> None:
        with self.assertRaises(ZeroDivisionError):
            lci.qi_norm(1, 2, 0)
        with self.assertRaises(ZeroDivisionError):
            lci.qdiv(lci.Q1, lci.Q0)
        with self.assertRaises(ZeroDivisionError):
            spin.qdiv(spin.Q1, spin.Q0)
        for bad in (1.25, 0.0, 1j, True, False, "1"):
            with self.assertRaises(TypeError):
                lci.qi(bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                lci.qi(0, bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                spin.qi(bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                lci.qi_norm(bad, 0, 1)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                spin.qi_norm(0, bad, 1)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                spin.p_const(bad)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            spin.zpow((1, 2), True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            spin.p_var("")


class TestLinearAlgebraEdgeCases(unittest.TestCase):
    """Test empty, rank-deficient, inconsistent, and underdetermined Q(i) systems."""

    def test_empty_and_zero_matrices(self) -> None:
        self.assertEqual(lci.rank_dense_qi([]), 0)
        self.assertEqual(lci.rank_dense_qi([[]]), 0)
        self.assertEqual(lci.rank_sparse_cols_qi([]), 0)
        self.assertEqual(lci.rank_sparse_cols_qi([{}, {0: lci.Q0}]), 0)
        self.assertEqual(spin.rref_and_nullspace([]), (0, []))
        self.assertEqual(spin.rref_and_nullspace([[]]), (0, []))

        blocks, zrows, rk = lci.factor_sparse_system(0, [], [])
        self.assertEqual((blocks, zrows, rk), ([], [], 0))
        ok, sol = lci.solve_sparse_system(0, [], blocks, zrows, [])
        self.assertTrue(ok)
        self.assertEqual(sol, [])

        # System with zero columns and empty keep_cols
        rows_adj = [{}, {}, {}]
        cols_adj = [{}, {}]
        b2, z2, rk2 = lci.factor_sparse_system(3, rows_adj, cols_adj)
        self.assertEqual(rk2, 0)
        self.assertEqual(z2, [0, 1, 2])
        ok0, sol0 = lci.solve_sparse_system(2, rows_adj, b2, z2, [lci.Q0] * 3, min_norm=True)
        self.assertTrue(ok0)
        self.assertEqual(sol0, [lci.Q0, lci.Q0])
        ok_fail, sol_fail = lci.solve_sparse_system(2, rows_adj, b2, z2, [lci.Q1, lci.Q0, lci.Q0])
        self.assertFalse(ok_fail)
        self.assertIsNone(sol_fail)

    def test_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            lci.factor_sparse_system(-1, [], [])
        with self.assertRaises(ValueError):
            lci.factor_sparse_system(2, [{}], [])
        with self.assertRaises(IndexError):
            lci.factor_sparse_system(1, [{}], [{}], keep_cols=[1])
        with self.assertRaises(IndexError):
            lci.factor_sparse_system(1, [{}], [{}], keep_cols=[-1])
        with self.assertRaises(ValueError):
            lci.solve_sparse_system(1, [{}], [], [0], [lci.Q0, lci.Q0])
        with self.assertRaises(ValueError):
            spin.mat_inv([[spin.Q1, spin.Q1], [spin.Q1, spin.Q1]])
        with self.assertRaises(ValueError):
            spin.mat_inv([])
        with self.assertRaises(ValueError):
            spin.solve_min_norm_qi([[spin.Q1, spin.Q0], [spin.Q1, spin.Q0]], [spin.Q1, spin.QI])
        # Regression tests for ragged matrices, negative indices, and sparse validation:
        for bad_p, bad_q in ((-1, 0), (0, -2), (4, 0), (0, 4), (True, 0)):
            with self.assertRaises(ValueError):
                lci.basis_matrix_4x4(bad_p, bad_q)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            lci.rank_dense_qi([[lci.Q1], [lci.Q0, lci.Q1]])
        with self.assertRaises(ValueError):
            spin.rref_and_nullspace([[spin.Q1], [spin.Q0, spin.Q1]])
        with self.assertRaises(ValueError):
            spin.solve_min_norm_qi([[spin.Q1], [spin.Q0, spin.Q0]], [spin.Q1, spin.Q1])
        with self.assertRaises(ValueError):
            spin.mat_mul([[spin.Q1]], [[]])
        with self.assertRaises(ValueError):
            spin.mat_mul([[spin.Q1], [spin.Q1, spin.Q1]], [[spin.Q1]])
        with self.assertRaises(ValueError):
            spin.pmat_mul_trunc([[spin.p_const(1)]], [[]])
        with self.assertRaises(ValueError):
            spin.pmat_mul_trunc([[spin.p_const(1)], [spin.p_const(1), spin.p_const(1)]], [[spin.p_const(1)]])
        with self.assertRaises(ValueError):
            lci.factor_sparse_system(1, [{0: lci.Q1}], [{}])
        with self.assertRaises(ValueError):
            lci.factor_sparse_system(1, [{}], [{0: lci.Q1}])
        b_ok, z_ok, _ = lci.factor_sparse_system(1, [{0: lci.Q1, 1: lci.Q1}], [{0: lci.Q1}, {0: lci.Q1}], keep_cols=[1])
        with self.assertRaises(ValueError):
            lci.cokernel_obstruction(b_ok, z_ok, [lci.Q0, lci.Q1])
        with self.assertRaises(ValueError):
            lci.solve_sparse_system(1, [{0: lci.Q1, 1: lci.Q1}], b_ok, z_ok, [lci.Q0])

    def test_underdetermined_hermitian_minimum_norm(self) -> None:
        # Solve (1 + i)*x0 + (1 - i)*x1 = 2 over Q(i):
        # Minimum-norm solution is x = conj([1+i, 1-i]) * 2 / (|1+i|^2 + |1-i|^2)
        # = [(1 - i)/2, (1 + i)/2], with ||x||^2 = 1/2 + 1/2 = 1.
        a0 = lci.qi(1, 1)
        a1 = lci.qi(1, -1)
        rhs = [lci.qi(2, 0)]
        rows_adj = [{0: a0, 1: a1}]
        cols_adj = [{0: a0}, {0: a1}]
        blocks, zrows, rk = lci.factor_sparse_system(1, rows_adj, cols_adj)
        self.assertEqual(rk, 1)
        ok, sol = lci.solve_sparse_system(2, rows_adj, blocks, zrows, rhs, min_norm=True)
        self.assertTrue(ok)
        assert sol is not None
        expected = [lci.qi(Fraction(1, 2), Fraction(-1, 2)), lci.qi(Fraction(1, 2), Fraction(1, 2))]
        self.assertEqual(sol, expected)
        # Also verify spin.solve_min_norm_qi matches identically:
        sol_dense = spin.solve_min_norm_qi([[a0, a1]], rhs)
        self.assertEqual(sol_dense, expected)

    def test_primitive_covector_edge_cases(self) -> None:
        V_id = [[lci.Q1 if r == c else lci.Q0 for c in range(4)] for r in range(8)]
        # Rank 0 -> None
        A_zero = [[lci.Q0] * 4 for _ in range(4)]
        self.assertIsNone(lci.primitive_covector_from_cross(A_zero, V_id))
        # Rank 2 -> None
        A_rk2 = [
            [lci.Q1, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q1, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
        ]
        self.assertIsNone(lci.primitive_covector_from_cross(A_rk2, V_id))
        # Rank 1 with unequal rational-square norm entries [(4i), (2i), 0, 0] -> [2, 1, 0, 0]
        A_scaled = [
            [lci.qi(0, 4), lci.qi(0, 2), lci.Q0, lci.Q0],
            [lci.qi(4, 0), lci.qi(2, 0), lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
        ]
        res = lci.primitive_covector_from_cross(A_scaled, V_id)
        assert res is not None
        gf, u = res
        self.assertEqual(gf, [lci.qi(2, 0), lci.qi(1, 0), lci.Q0, lci.Q0])
        self.assertEqual(u[:4], [lci.qi(Fraction(2, 5)), lci.qi(Fraction(1, 5)), lci.Q0, lci.Q0])
        # Rank 1 with non-square rational norm^2 -> ValueError
        A_irrat = [
            [lci.qi(1, 1), lci.Q1, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
        ]
        with self.assertRaises(ValueError):
            lci.primitive_covector_from_cross(A_irrat, V_id)
        # Rank-deficient V (rank < 4) must be rejected:
        A_rk1 = [
            [lci.Q1, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
            [lci.Q0, lci.Q0, lci.Q0, lci.Q0],
        ]
        V_zero = [[lci.Q0] * 4 for _ in range(8)]
        with self.assertRaises(ValueError):
            lci.primitive_covector_from_cross(A_rk1, V_zero)

    def test_high_nullity_fractional_hermitian_minimum_norm(self) -> None:
        # Dense 16 x 30 fractional Q(i) matrix of rank 10 and nullity 20:
        m, r_true, n = 16, 10, 30
        U = [
            [
                lci.qi(
                    Fraction((i * 3 + k * 5) % 7 - 3, (i + k) % 3 + 1),
                    Fraction((i * 2 - k * 3) % 5 - 2, (i * k) % 2 + 1),
                )
                for k in range(r_true)
            ]
            for i in range(m)
        ]
        V = [
            [
                lci.qi(
                    Fraction((k * 7 - j * 2) % 9 - 4, (k + j) % 2 + 1),
                    Fraction((k + j * 4) % 7 - 3, (j % 3) + 1),
                )
                for j in range(n)
            ]
            for k in range(r_true)
        ]
        A_dense = spin.mat_mul(U, V)
        rk_a, nulls_a = spin.rref_and_nullspace(A_dense)
        self.assertEqual(rk_a, 10)
        self.assertEqual(len(nulls_a), 20)

        x_planted = [
            lci.qi(
                Fraction((j * 5 - 7) % 11 - 5, (j % 3) + 1),
                Fraction((j * 3 + 2) % 7 - 3, (j % 2) + 1),
            )
            for j in range(n)
        ]
        b_vec = [spin.mat_mul(A_dense, [[x] for x in x_planted])[i][0] for i in range(m)]
        x_min_dense = spin.solve_min_norm_qi(A_dense, b_vec)

        r_adj = [{c: A_dense[r][c] for c in range(n) if A_dense[r][c] != lci.Q0} for r in range(m)]
        c_adj = [{r: A_dense[r][c] for r in range(m) if A_dense[r][c] != lci.Q0} for c in range(n)]
        b_sp, z_sp, rk_sp = lci.factor_sparse_system(m, r_adj, c_adj)
        self.assertEqual(rk_sp, 10)
        ok_sp, x_min_sp = lci.solve_sparse_system(n, r_adj, b_sp, z_sp, b_vec, min_norm=True)
        self.assertTrue(ok_sp)
        self.assertEqual(x_min_sp, x_min_dense)
        self.assertEqual(lci.cokernel_obstruction(b_sp, z_sp, b_vec), {})

        for nv in nulls_a:
            ip = lci.Q0
            for k in range(n):
                ip = lci.qadd(ip, lci.qmul(lci.qconj(nv[k]), x_min_dense[k]))
            self.assertEqual(ip, lci.Q0)
        norm2_min = sum((lci.qnorm2(x) for x in x_min_dense), Fraction(0))
        norm2_planted = sum((lci.qnorm2(x) for x in x_planted), Fraction(0))
        self.assertLess(norm2_min, norm2_planted)


class TestGeometryAndArithmeticPerturbations(unittest.TestCase):
    """Test W_8^LCI weight perturbations, rational superpositions, and GCD-48 boundary/big-int cases."""

    def test_lci_fractional_superposition_and_weight_perturbations(self) -> None:
        surfs = lci.build_surfaces()
        edges, _, rows_adj, cols_adj = lci.build_lci_network(surfs)
        blocks, zrows, rk = lci.factor_sparse_system(len(surfs) * 16, rows_adj, cols_adj)
        self.assertEqual(rk, 2592)

        # Non-integer Q(i) matrix B at fractional multiple (3/7, 12/7, 192/7) of (1, 4, 64)
        B_frac = [
            [lci.qi(Fraction(p - 2, 3), Fraction(2 * q + 1, 5)) for q in range(4)]
            for p in range(4)
        ]
        rhs_frac = lci.build_rhs_matrix(
            surfs, B_frac, (Fraction(3, 7), Fraction(12, 7), Fraction(192, 7))
        )
        ok, sol = lci.solve_sparse_system(len(edges), rows_adj, blocks, zrows, rhs_frac)
        self.assertTrue(ok)
        self.assertIsNotNone(sol)

        # Universal 24/24 joint Tier-1 (+) Tier-2 cokernel rank across all 12 off-diagonal E_{p,q}
        L1_cols = []
        L2_cols = []
        for bp in range(4):
            for bq in range(4):
                if bp == bq:
                    continue
                B_pq = lci.basis_matrix_4x4(bp, bq)
                L1_cols.append(lci.cokernel_obstruction(blocks, zrows, lci.build_rhs_matrix(surfs, B_pq, (0, 1, 0))))
                L2_cols.append(lci.cokernel_obstruction(blocks, zrows, lci.build_rhs_matrix(surfs, B_pq, (0, 0, 1))))
        self.assertEqual(lci.rank_sparse_cols_qi(L1_cols + L2_cols), 24)

        # Any perturbation away from projective ratio (1 : 4 : 64) fails on E_{0,1}
        B_01 = lci.basis_matrix_4x4(0, 1)
        for bad_wt in ((1, 4, 63), (1, 5, 64), (2, 4, 64), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
            rhs_bad = lci.build_rhs_matrix(surfs, B_01, bad_wt)
            ok_b, _ = lci.solve_sparse_system(len(edges), rows_adj, blocks, zrows, rhs_bad)
            self.assertFalse(ok_b, f"Perturbed weights {bad_wt} unexpectedly passed")

    def test_gcd48_symmetries_boundaries_and_250_digit_integers(self) -> None:
        self.assertEqual(spin.eval_delta_ab(0, 0), (0, 0, 0))
        self.assertEqual(spin.eval_delta_ab(1, 0), (0, 0, 0))
        self.assertEqual(spin.eval_delta_ab(0, -1), (0, 0, 0))
        self.assertEqual(spin.eval_delta_ab(1, -1), (0, 0, 0))

        # D_4 dihedral symmetries and 250-digit integer pairs (far beyond IEEE-754 float max ~1.8e308^(1/8))
        huge_a = 10**250 + 17
        huge_b = 10**250 - 29
        for a, b in ((2, 1), (5, 2), (91, 44), (huge_a, huge_b)):
            dh, dr, di = spin.eval_delta_ab(a, b)
            self.assertEqual(dh, 0)
            self.assertNotEqual((dr, di), (0, 0))
            self.assertEqual(dr % 1152, 0)
            self.assertEqual(di % 48, 0)
            self.assertEqual(math.gcd(abs(dr), abs(di)) % 48, 0)
            self.assertEqual(spin.eval_delta_ab(-a, b), (0, dr, -di))
            self.assertEqual(spin.eval_delta_ab(a, -b), (0, dr, -di))
            self.assertEqual(spin.eval_delta_ab(-a, -b), (0, dr, di))
            self.assertEqual(spin.eval_delta_ab(b, a), (0, dr, -di))
            g = math.gcd(abs(dr), abs(di))
            if (abs(a), abs(b)) in ((2, 1), (1, 2)):
                self.assertEqual(g, 48)
            else:
                self.assertGreaterEqual(g, 96)

        with self.assertRaises(TypeError):
            spin.eval_delta_ab(True, 1)
        with self.assertRaises(TypeError):
            spin.eval_delta_ab(2.0, 1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            spin.zpow((1, 2), -1)


class TestHigherDimObstructionsPort(unittest.TestCase):
    """AST-purity, blocked-NumPy execution, algebraic, and error-path tests for
    verify_higher_dim_obstructions.py and the NumPy-free requirements.txt across W8.
    """

    def test_ast_purity_and_numpy_free_requirements(self) -> None:
        fname = "verify_higher_dim_obstructions.py"
        path = W8_DIR / fname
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
                    self.assertNotIn(top, BANNED_MODULES, f"Banned import {top} in {fname}")
                    self.assertIn(top, sys.stdlib_module_names, f"Non-stdlib import {top} in {fname}")
            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    top = node.module.split(".")[0]
                    self.assertNotIn(top, BANNED_MODULES, f"Banned import {top} in {fname}")
                    self.assertIn(top, sys.stdlib_module_names, f"Non-stdlib import {top} in {fname}")
            elif isinstance(node, ast.Call):
                func_name = None
                if isinstance(node.func, ast.Name):
                    func_name = node.func.id
                elif isinstance(node.func, ast.Attribute):
                    func_name = node.func.attr
                if func_name is not None:
                    self.assertNotIn(
                        func_name,
                        BANNED_CALL_NAMES,
                        f"Banned call {func_name}() at {fname}:{node.lineno}",
                    )

        req_path = W8_DIR / "requirements.txt"
        self.assertTrue(req_path.is_file(), "requirements.txt missing")
        active_reqs = [
            line.strip()
            for line in req_path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.strip().startswith("#")
        ]
        self.assertEqual(active_reqs, [], f"Expected zero external requirements, got {active_reqs}")

    def test_subprocess_execution_with_numpy_and_random_blocked(self) -> None:
        script = W8_DIR / "verify_higher_dim_obstructions.py"
        runner = (
            "import runpy, sys; "
            "sys.modules['numpy'] = None; "
            "sys.modules['random'] = None; "
            f"runpy.run_path({str(script)!r}, run_name='__main__')"
        )
        t0 = time.perf_counter()
        res = subprocess.run(
            [sys.executable, "-B", "-c", runner],
            capture_output=True,
            text=True,
            check=False,
        )
        elapsed = time.perf_counter() - t0
        self.assertEqual(res.returncode, 0, f"Script failed:\n{res.stdout}\n{res.stderr}")
        self.assertLess(elapsed, 15.0, f"Exceeded 15s budget: {elapsed:.3f}s")
        self.assertIn("[PASS] AM-GM Cayley-Bacharach", res.stdout)
        self.assertIn("[PASS] Universal symbolic Cayley-Hamilton lock", res.stdout)
        self.assertIn("[PASS] sp(2) spinor instanton at r = 8", res.stdout)
        self.assertIsNone(
            re.search(r"\d(?:\.\d+)?e[+-]\d+", res.stdout, re.IGNORECASE),
            f"Float scientific notation in output:\n{res.stdout}",
        )

    def test_am_gm_semiregularity_and_formatter_edge_cases(self) -> None:
        self.assertEqual(hdo.am_gm_eqs_over_dof(1), Fraction(0, 1))
        self.assertEqual(hdo.am_gm_eqs_over_dof(2), Fraction(1, 2))
        self.assertEqual(hdo.am_gm_eqs_over_dof(3), Fraction(7, 6))
        self.assertEqual(hdo.am_gm_eqs_over_dof(4), Fraction(29, 12))
        self.assertEqual(hdo.am_gm_eqs_over_dof(5), Fraction(601, 120))
        self.assertEqual(hdo.am_gm_eqs_over_dof(6), Fraction(319, 30))

        self.assertEqual(hdo.fourfold_semiregularity_ceilings(), {"X_4": 21, "A_4": 22, "K3xK3": 42, "X_6": 426})
        self.assertEqual(hdo.min_scaling_above_ceiling(0, 1), 2)
        self.assertEqual(hdo.min_scaling_above_ceiling(21, 1), 5)
        self.assertEqual(hdo.min_scaling_above_ceiling(22, 1), 5)
        self.assertEqual(hdo.min_scaling_above_ceiling(23, 1), 6)
        self.assertEqual(hdo.min_scaling_above_ceiling(426, 4), 11)

        self.assertEqual(hdo.format_fraction_fixed(Fraction(0, 1), 3, signed=True), "+0.000")
        self.assertEqual(hdo.format_fraction_fixed(Fraction(-1, 20000), 3, signed=True), "+0.000")
        self.assertEqual(hdo.format_fraction_fixed(Fraction(-3, 40), 3, signed=True), "-0.075")
        self.assertEqual(hdo.format_fraction_fixed(Fraction(7, 6), 2, signed=False), "1.17")
        self.assertEqual(hdo.format_fraction_fixed(Fraction(7, 4), 0, signed=True), "+2")

    def test_symbolic_cayley_hamilton_and_sp2_instanton_laws(self) -> None:
        for r in (2, 3):
            tr2, tr4, res = hdo.symbolic_cayley_hamilton_residual(r)
            self.assertTrue(bool(tr2) and bool(tr4))
            self.assertEqual(res, {})
            tr2_h, tr4_h, res_h = hdo.symbolic_hermitian_cayley_hamilton_residual(r)
            self.assertTrue(bool(tr2_h) and bool(tr4_h))
            self.assertEqual(res_h, {})
            self.assertTrue(all(v[1] == 0 and v[0] > 0 for v in tr2_h.values()))

        # At r = 4 and r = 5, 2*Tr(M^4) - (Tr M^2)^2 = -8 * e_4 != 0 identically:
        for r_break in (4, 5):
            _, _, res_b = hdo.symbolic_cayley_hamilton_residual(r_break)
            self.assertNotEqual(res_b, {})
            _, _, res_bh = hdo.symbolic_hermitian_cayley_hamilton_residual(r_break)
            self.assertNotEqual(res_bh, {})

        self.assertEqual(hdo.su_r_curvature_ratio_floor(2, 2), Fraction(1, 3))
        self.assertEqual(hdo.su_r_curvature_ratio_floor(2, 6), Fraction(1, 1))
        self.assertEqual(hdo.su_r_curvature_ratio_floor(3, 3), Fraction(1, 2))
        self.assertEqual(hdo.su_r_curvature_ratio_floor(3, 6), Fraction(1, 1))

        # Verify sp(2) wedge symmetry and exact match against 105-matching Pfaffian formula:
        gens = hdo.build_sp2_basis()
        self.assertEqual(len(gens), 10)
        omegas = [hdo.realify_4c_to_8q(T) for T in gens]
        for idx_tuple in ((0, 0, 0, 0), (0, 1, 2, 3), (1, 3, 5, 7), (2, 2, 9, 9), (4, 5, 6, 9)):
            w_fast = hdo.wedge4_scalar_q(
                omegas[idx_tuple[0]],
                omegas[idx_tuple[1]],
                omegas[idx_tuple[2]],
                omegas[idx_tuple[3]],
            )
            w_ref = hdo.wedge4_scalar_matchings_q(
                omegas[idx_tuple[0]],
                omegas[idx_tuple[1]],
                omegas[idx_tuple[2]],
                omegas[idx_tuple[3]],
            )
            self.assertEqual(w_fast, w_ref)
            # Symmetric under swapping arguments (since 2-forms commute in Lambda^even):
            w_perm = hdo.wedge4_scalar_q(
                omegas[idx_tuple[3]],
                omegas[idx_tuple[1]],
                omegas[idx_tuple[0]],
                omegas[idx_tuple[2]],
            )
            self.assertEqual(w_fast, w_perm)

        # Exact closed-form linear law across r = 4..14:
        for r in (4, 5, 6, 7, 8, 9, 10, 14):
            ch2_sq, two_r_ch4, chi = hdo.chern_invariants_sp2_instanton(r)
            self.assertEqual(ch2_sq, Fraction(3, 40))
            self.assertEqual(two_r_ch4, Fraction(-r, 80))
            self.assertEqual(chi, Fraction(6 - r, 80))
            if r < 6:
                self.assertGreater(chi, 0)
            elif r == 6:
                self.assertEqual(chi, 0)
            else:
                self.assertLess(chi, 0)

        self.assertEqual(hdo.sp2_ch2_weil_projection(), (Fraction(0, 1), Fraction(4, 1)))
        self.assertEqual(
            hdo.sp2_ch2_split_weil_alignment(),
            (Fraction(0, 1), Fraction(4, 1), Fraction(5, 16), Fraction(-5, 192)),
        )

        # Scaling check at r = 10 (99 symbolic variables in Z[M]/(Tr M)):
        tr2_10, tr4_10, res_10 = hdo.symbolic_cayley_hamilton_residual(10)
        self.assertEqual(len(tr2_10), 90)
        self.assertTrue(bool(tr4_10))
        self.assertNotEqual(res_10, {})

    def test_polynomial_zero_dict_canonicalization(self) -> None:
        noncanon_z = {(): 0}
        noncanon_zi = {(): (0, 0)}
        self.assertEqual(hdo.p_add(noncanon_z, {}), {})
        self.assertEqual(hdo.p_add({}, noncanon_z), {})
        self.assertEqual(hdo.p_sub(noncanon_z, {}), {})
        self.assertEqual(hdo.p_scale(3, noncanon_z), {})
        self.assertEqual(hdo.pz_add(noncanon_zi, {}), {})
        self.assertEqual(hdo.pz_sub(noncanon_zi, {}), {})
        self.assertEqual(hdo.pz_conj(noncanon_zi), {})
        self.assertEqual(hdo.pz_scale(5, noncanon_zi), {})
        self.assertEqual(spin.p_add(noncanon_z, {}), {})
        self.assertEqual(spin.p_sub(noncanon_z, {}), {})
        self.assertEqual(spin.p_t_coeff(noncanon_z, 0), {})
        self.assertEqual(spin.p_trunc_t(noncanon_z, 2), {})

    def test_patch_applies_cleanly_to_upstream_baseline(self) -> None:
        patch_file = BASE_DIR / "w8-exact-qi.patch"
        upstream_dir = BASE_DIR / "upstream_orig"
        track_files = (
            "README.md",
            "requirements.txt",
            "verify_eightfold_lci.py",
            "verify_higher_dim_obstructions.py",
            "verify_order2_and_spin.py",
        )
        self.assertTrue(patch_file.is_file(), "w8-exact-qi.patch missing")
        self.assertNotIn(b"\r\n", patch_file.read_bytes(), "CRLF in w8-exact-qi.patch")
        for fname in track_files:
            raw = (W8_DIR / fname).read_bytes()
            self.assertNotIn(b"\r\n", raw, f"CRLF in {fname}")
            self.assertTrue(raw.endswith(b"\n"), f"Missing trailing newline in {fname}")
            txt = raw.decode("utf-8")
            self.assertNotIn("/Users/", txt, f"Path leak /Users/ in {fname}")
            self.assertNotIn("/tmp/", txt, f"Path leak /tmp/ in {fname}")
            if fname.endswith(".md"):
                self.assertNotIn("\\operatorname{", txt, f"Disallowed \\operatorname macro in {fname}")

        tmp_base = next(
            (str(p) for p in (pathlib.Path(r"V:\hodge-work\temp"), pathlib.Path(r"R:\Temp")) if p.is_dir()),
            None,
        )
        with tempfile.TemporaryDirectory(prefix="w8-patch-apply-", dir=tmp_base) as tmp:
            repo = pathlib.Path(tmp)
            target_dir = repo / TRACK_REL
            target_dir.mkdir(parents=True, exist_ok=True)
            for fname in track_files:
                shutil.copy2(upstream_dir / fname, target_dir / fname)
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
            self.assertEqual(r_chk.returncode, 0, f"git apply --check failed:\n{r_chk.stderr}")
            subprocess.run(["git", "apply", str(patch_file)], cwd=str(repo), check=True)
            for fname in track_files:
                self.assertEqual(
                    hashlib.sha256((target_dir / fname).read_bytes()).hexdigest(),
                    hashlib.sha256((W8_DIR / fname).read_bytes()).hexdigest(),
                    f"Post-apply SHA-256 mismatch on {fname}",
                )

    def test_error_paths_and_input_validation(self) -> None:
        with self.assertRaises(ZeroDivisionError):
            hdo.qi_norm(1, 0, 0)
        with self.assertRaises(ZeroDivisionError):
            hdo.qdiv(hdo.Q1, hdo.Q0)
        for bad in (1.5, 0.0, 1j, True, False, "2"):
            with self.assertRaises(TypeError):
                hdo.qi(bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                hdo.qi_norm(bad, 0, 1)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                hdo.am_gm_eqs_over_dof(bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                hdo.chern_invariants_sp2_instanton(bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                hdo.symbolic_cayley_hamilton_residual(bad)  # type: ignore[arg-type]
            with self.assertRaises(TypeError):
                hdo.p_const(bad)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            hdo.am_gm_eqs_over_dof(0)
        with self.assertRaises(ValueError):
            hdo.am_gm_eqs_over_dof(-3)
        with self.assertRaises(ValueError):
            hdo.min_scaling_above_ceiling(-1, 1)
        with self.assertRaises(ValueError):
            hdo.min_scaling_above_ceiling(10, 0)
        with self.assertRaises(ValueError):
            hdo.symbolic_cayley_hamilton_residual(1)
        with self.assertRaises(ValueError):
            hdo.symbolic_hermitian_cayley_hamilton_residual(1)
        with self.assertRaises(ValueError):
            hdo.su_r_curvature_ratio_floor(4, 4)
        with self.assertRaises(ValueError):
            hdo.su_r_curvature_ratio_floor(3, 2)
        for r_too_small in (-2, 0, 1, 2, 3):
            with self.assertRaises(ValueError):
                hdo.chern_invariants_sp2_instanton(r_too_small)
        with self.assertRaises(TypeError):
            hdo.format_fraction_fixed(1, 2)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            hdo.format_fraction_fixed(Fraction(1, 2), -1)
        with self.assertRaises(ValueError):
            hdo.mat_mul_qi([], [])
        with self.assertRaises(ValueError):
            hdo.mat_mul_qi([[hdo.Q1], [hdo.Q1, hdo.Q1]], [[hdo.Q1]])
        with self.assertRaises(ValueError):
            hdo.mat_trace_qi([[hdo.Q1, hdo.Q0]])
        with self.assertRaises(ValueError):
            hdo.realify_4c_to_8q(hdo.mat_eye_qi(4))  # I_4 is Hermitian, not skew-Hermitian!
        bad_skew = [[Fraction(0)] * 8 for _ in range(8)]
        bad_skew[0][1] = Fraction(1)
        with self.assertRaises(ValueError):
            hdo.wedge4_scalar_q(bad_skew, bad_skew, bad_skew, bad_skew)


if __name__ == "__main__":
    unittest.main(verbosity=2)
