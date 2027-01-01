#!/usr/bin/env python3
"""
hodge_orbit_delta_d_lll_descent.py

Zero-dependency exact-Q/Z pipeline coupling:
  1. Exact integer GL_2(Z) Lagrange/Gauss & Lovasz LLL (delta = 3/4) 2-lattice
     reduction (with column-basis congruence U^T G U == G_red, det(U) in {+1, -1},
     Gram determinant invariance, and Hermite/Gauss reduction certification).
  2. Exact degree-d smooth hypersurface X_d subset P^5 surface Chern calculator,
     CI level-set trapping verifier, non-CI Gorenstein shift-law verifier, and
     2D lexicographic potential Phi(Delta_d, deg) = (D_cap + 1) * Delta_d + deg
     descent trajectories across d in {4, 6, 33, 50, 114}.
  3. Exact Galois-orbit prime-factor Fourier projector Pi_d = E_d P_K
     (E_d = prod_{p|d}(I - A_p) == prod_{k=1}^{omega(d)}(I - L_d/k)), SPD LDL^T
     certification of B_d, and B_d-orthogonal residual decomposition c = a + r
     proving B_d(r, Pi_d z_0) == B_d(r, z_0) != 0, strict span rank increase,
     and strict residual norm drop across d in {4, 6, 33, 50, 114}.

Matches every theorem proved in GorensteinDeltaDDescent.lean and PrimeFourierProjector.lean.
Strictly Python 3.12+ standard library only (zero floats, zero numpy, zero torch, zero mpmath).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import pathlib
from typing import Any, Sequence

MatrixQ = list[list[Fraction]]
VectorQ = list[Fraction]
MatrixZ = list[list[int]]

TARGET_DEGREES: tuple[int, ...] = (4, 6, 33, 50, 114)
COMPOSITE_DEGREES: tuple[int, ...] = (6, 33, 50, 114)
DEFAULT_D_CAP: int = 200


# =============================================================================
# 1. Exact Q / Z Arithmetic Helpers (Zero Floats)
# =============================================================================


def q_str(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def _require_int(x: Any, name: str) -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError(f"{name} must be an exact int, got {type(x).__name__}")
    return x


def _mat_mul_z(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> MatrixZ:
    r = len(A)
    k = len(B)
    c = len(B[0]) if k else 0
    out: MatrixZ = [[0] * c for _ in range(r)]
    for i in range(r):
        for t in range(k):
            a_it = A[i][t]
            if a_it:
                bt = B[t]
                oi = out[i]
                for j in range(c):
                    oi[j] += a_it * bt[j]
    return out


def _mat_transpose_z(A: Sequence[Sequence[int]]) -> MatrixZ:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _det2_z(M: Sequence[Sequence[int]]) -> int:
    if len(M) != 2 or len(M[0]) != 2 or len(M[1]) != 2:
        raise ValueError("Expected a 2x2 integer matrix")
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def _det_exact_q(M: Sequence[Sequence[int | Fraction]]) -> Fraction:
    n = len(M)
    A: MatrixQ = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def _nearest_int_div(num: int, den: int) -> int:
    """Exact nearest integer to num / den (den > 0) using pure integer arithmetic."""
    if den <= 0:
        raise ValueError("Denominator must be positive")
    q0, rem = divmod(num, den)
    if 2 * rem > den:
        return q0 + 1
    return q0


# =============================================================================
# 2. Exact GL_2(Z) Lagrange/Gauss & Lovasz LLL (delta = 3/4) Reduction
# =============================================================================


def gauss_lll_reduce_2x2(
    gram: Sequence[Sequence[int]],
    delta_num: int = 3,
    delta_den: int = 4,
    canonicalize_offdiag_sign: bool = True,
) -> tuple[MatrixZ, MatrixZ, list[dict[str, Any]]]:
    """
    Exact integer GL_2(Z) Lagrange/Gauss + Lovasz LLL (delta = delta_num / delta_den)
    reduction for a positive-definite symmetric 2x2 integer Gram matrix G.

    Column-basis convention:
        G_red == U^T @ G @ U,   det(U) in {+1, -1},   det(G_red) == det(G),
        2 * abs(G_red[0][1]) <= G_red[0][0] <= G_red[1][1].

    Returns `(G_red, U, steps)`.
    """
    if len(gram) != 2 or any(len(r) != 2 for r in gram):
        raise ValueError("gram must be a 2x2 matrix")
    a = _require_int(gram[0][0], "gram[0][0]")
    b = _require_int(gram[0][1], "gram[0][1]")
    b2 = _require_int(gram[1][0], "gram[1][0]")
    c = _require_int(gram[1][1], "gram[1][1]")
    if b != b2:
        raise ValueError("Gram matrix must be symmetric")
    det_orig = a * c - b * b
    if a <= 0 or c <= 0 or det_orig <= 0:
        raise ValueError("Gram matrix must be strictly positive definite")

    delta_q = Fraction(delta_num, delta_den)
    if not (Fraction(1, 4) < delta_q <= Fraction(1, 1)):
        raise ValueError("Lovasz parameter delta must lie in (1/4, 1]")

    # U starts as I_2; columns of U are the current basis vectors in original coordinates.
    u00, u01 = 1, 0
    u10, u11 = 0, 1
    steps: list[dict[str, Any]] = []
    max_iters = 5000

    for _ in range(max_iters):
        # Step A: Size-reduce column 1 against column 0 whenever 2 * |b| > a.
        if 2 * abs(b) > a:
            q = _nearest_int_div(b, a)
            if q != 0:
                c_new = c - 2 * q * b + q * q * a
                b_new = b - q * a
                drop_criterion = q * (q * a - 2 * b)
                if not (drop_criterion < 0 and c_new < c):
                    raise AssertionError("Gauss/LLL shear strict norm drop violated")
                # Column 1 <- Column 1 - q * Column 0
                u01 -= q * u00
                u11 -= q * u10
                steps.append(
                    {
                        "op": "shear",
                        "q": q,
                        "a": a,
                        "b_before": b,
                        "c_before": c,
                        "b_after": b_new,
                        "c_after": c_new,
                        "shear_criterion_q_qa_minus_2b": drop_criterion,
                    }
                )
                b, c = b_new, c_new
                continue

        # Step B: Swap columns 0 and 1 whenever c < a (stronger than Lovasz delta = 3/4).
        if c < a:
            u00, u01 = u01, u00
            u10, u11 = u11, u10
            a, c = c, a
            steps.append(
                {
                    "op": "swap",
                    "a_after": a,
                    "b_after": b,
                    "c_after": c,
                }
            )
            continue
        break
    else:
        raise RuntimeError("gauss_lll_reduce_2x2 exceeded iteration cap")

    # Optional deterministic canonicalization: enforce non-negative off-diagonal b >= 0
    # by negating column 1 (unimodular det = -1, leaves diagonal norms and |b| unchanged).
    if canonicalize_offdiag_sign and b < 0:
        u01 = -u01
        u11 = -u11
        b = -b
        steps.append(
            {
                "op": "sign_flip_col1",
                "a_after": a,
                "b_after": b,
                "c_after": c,
            }
        )

    g_red: MatrixZ = [[a, b], [b, c]]
    u_mat: MatrixZ = [[u00, u01], [u10, u11]]

    # Independent exact certifications
    det_u = _det2_z(u_mat)
    if det_u not in (1, -1):
        raise AssertionError(f"Unimodularity violated: det(U) = {det_u}")
    g_orig_z: MatrixZ = [[gram[0][0], gram[0][1]], [gram[1][0], gram[1][1]]]
    rebuilt = _mat_mul_z(_mat_mul_z(_mat_transpose_z(u_mat), g_orig_z), u_mat)
    if rebuilt != g_red:
        raise AssertionError("Column congruence U^T G U == G_red violated")
    det_red = _det2_z(g_red)
    if det_red != det_orig:
        raise AssertionError("Gram determinant invariance violated")
    if not (2 * abs(b) <= a <= c):
        raise AssertionError("Gauss reduction inequality 2|b| <= a <= c violated")
    # Explicit Lovasz delta condition check: B1 >= (delta - mu^2) * B0
    mu = Fraction(b, a)
    b0_gs = Fraction(a, 1)
    b1_gs = Fraction(c, 1) - mu * mu * b0_gs
    if not (abs(mu) <= Fraction(1, 2) and b1_gs >= (delta_q - mu * mu) * b0_gs):
        raise AssertionError("Lovasz LLL condition violated")

    return g_red, u_mat, steps


def certify_gl2_lll_reduction(
    gram: Sequence[Sequence[int]],
    delta_num: int = 3,
    delta_den: int = 4,
) -> dict[str, Any]:
    """Run exact GL_2(Z) Gauss/LLL reduction and return full JSON-ready certificate."""
    g_red, u_mat, steps = gauss_lll_reduce_2x2(
        gram, delta_num=delta_num, delta_den=delta_den, canonicalize_offdiag_sign=True
    )
    det_before = _det2_z(gram)
    det_after = _det2_z(g_red)
    det_u = _det2_z(u_mat)
    a_r, b_r, c_r = g_red[0][0], g_red[0][1], g_red[1][1]
    mu_r = Fraction(b_r, a_r)
    b1_gs = Fraction(c_r, 1) - mu_r * mu_r * Fraction(a_r, 1)
    lovasz_lhs = b1_gs
    lovasz_rhs = (Fraction(delta_num, delta_den) - mu_r * mu_r) * Fraction(a_r, 1)
    return {
        "gram_before": [[int(gram[0][0]), int(gram[0][1])], [int(gram[1][0]), int(gram[1][1])]],
        "gram_reduced": g_red,
        "u_gl2_z": u_mat,
        "det_u": det_u,
        "unimodular_det_pm1": det_u in (1, -1),
        "det_before": det_before,
        "det_after": det_after,
        "det_preserved": det_before == det_after,
        "congruence_ut_g_u_exact": (
            _mat_mul_z(_mat_mul_z(_mat_transpose_z(u_mat), gram), u_mat) == g_red
        ),
        "gauss_reduced_inequality": (2 * abs(b_r) <= a_r <= c_r),
        "hermite_bound_3a2_le_4det": (3 * a_r * a_r <= 4 * det_after),
        "lovasz_delta_q": f"{delta_num}/{delta_den}",
        "lovasz_mu_q": q_str(mu_r),
        "lovasz_condition_holds": (abs(mu_r) <= Fraction(1, 2) and lovasz_lhs >= lovasz_rhs),
        "max_diag_before": max(int(gram[0][0]), int(gram[1][1])),
        "max_diag_after": max(a_r, c_r),
        "step_count": len(steps),
        "shear_count": sum(1 for st in steps if st["op"] == "shear"),
        "swap_count": sum(1 for st in steps if st["op"] == "swap"),
        "steps": steps,
    }


# =============================================================================
# 3. Degree-d Hypersurface X_d subset P^5 Chern Calculator & Liaison Engine
# =============================================================================


def surface_self_int_xd(d: int, deg_s: int, h_dot_k: int, k_sq: int, euler_e: int) -> int:
    """Self-intersection <S, S>_{X_d} = int_S c_2(N_{S/X_d}) on smooth X_d subset P^5."""
    d = _require_int(d, "d")
    deg_s = _require_int(deg_s, "deg_s")
    h_dot_k = _require_int(h_dot_k, "h_dot_k")
    k_sq = _require_int(k_sq, "k_sq")
    euler_e = _require_int(euler_e, "euler_e")
    return (d * d - 6 * d + 15) * deg_s + (6 - d) * h_dot_k + k_sq - euler_e


def hodge_discriminant_d(d: int, self_int: int, deg: int) -> int:
    """Primitive Hodge discriminant Delta_d(S) = d * <S, S> - deg(S)^2."""
    d = _require_int(d, "d")
    self_int = _require_int(self_int, "self_int")
    deg = _require_int(deg, "deg")
    return d * self_int - deg * deg


def prim_pairing_d(d: int, deg_s: int, deg_g: int, iota: int) -> int:
    """Scaled primitive pairing d * <S_prim, G_prim> = d * iota - deg_s * deg_g."""
    return _require_int(d, "d") * _require_int(iota, "iota") - _require_int(deg_s, "deg_s") * _require_int(deg_g, "deg_g")


def lex_potential(d_cap: int, delta: int, deg: int) -> int:
    """2D lexicographic potential Phi(Delta_d, deg) = (D_cap + 1) * Delta_d + deg."""
    d_cap = _require_int(d_cap, "d_cap")
    delta = _require_int(delta, "delta")
    deg = _require_int(deg, "deg")
    if d_cap < 0 or delta < 0 or deg < 0:
        raise ValueError("lex_potential requires nonnegative integers")
    return (d_cap + 1) * delta + deg


def canonical_anchors_xd(d: int) -> dict[str, dict[str, Any]]:
    """Compute and certify canonical surface anchors (CI, P^2, Q_2, S(1,2), S(2,2)) on X_d."""
    d = _require_int(d, "d")
    if d < 1:
        raise ValueError("Hypersurface degree d must be positive")

    specs = [
        ("CI_H2", d, d * (d - 4), d * (d - 4) ** 2, d * (d * d - 4 * d + 6), 0),
        ("P2_plane", 1, -3, 9, 3, (d - 1) ** 3),
        ("Q2_quadric", 2, -4, 8, 4, 2 * (d - 1) ** 2 * (d - 2)),
        ("S12_cubic_scroll", 3, -5, 8, 4, (d - 1) * (3 * d * d - 10 * d + 9)),
        ("S22_quartic_scroll", 4, -6, 8, 4, 2 * (d - 2) * (2 * d * d - 5 * d + 4)),
    ]
    out: dict[str, dict[str, Any]] = {}
    for name, deg_s, hk, k2, eu, expected_delta in specs:
        si = surface_self_int_xd(d, deg_s, hk, k2, eu)
        delta = hodge_discriminant_d(d, si, deg_s)
        if delta != expected_delta:
            raise AssertionError(f"Closed-form Delta_d mismatch for {name} at d={d}: {delta} != {expected_delta}")
        out[name] = {
            "deg": deg_s,
            "h_dot_k": hk,
            "k_sq": k2,
            "euler_e": eu,
            "self_int": si,
            "delta_d": delta,
            "closed_form_verified": True,
        }
    return out


def verify_ci_link_level_set(d: int, k: int, deg_s: int, self_int_s: int) -> dict[str, Any]:
    """Verify complete-intersection link G = k * H^2 traps Delta_d(G - S) == Delta_d(S)."""
    deg_g = k * d
    self_int_g = k * k * d
    iota = k * deg_s
    tr = verify_gorenstein_link_transition(d, deg_s, self_int_s, deg_g, self_int_g, iota)
    if tr["delta_g"] != 0 or tr["delta_after"] != tr["delta_before"]:
        raise AssertionError("CI level-set trapping theorem violated")
    return {**tr, "ci_k": k, "ci_delta_g_zero": True, "level_set_trapped": True}


def verify_gorenstein_link_transition(
    d: int,
    deg_s: int,
    self_int_s: int,
    deg_g: int,
    self_int_g: int,
    iota: int,
) -> dict[str, Any]:
    """Verify exact degree-d Gorenstein liaison shift law for [S'] = [G] - [S]."""
    deg_next = deg_g - deg_s
    self_int_next = self_int_g - 2 * iota + self_int_s
    delta_before = hodge_discriminant_d(d, self_int_s, deg_s)
    delta_after = hodge_discriminant_d(d, self_int_next, deg_next)
    delta_g = hodge_discriminant_d(d, self_int_g, deg_g)
    pp_d = prim_pairing_d(d, deg_s, deg_g, iota)
    shift_lhs = delta_after - delta_before
    shift_rhs = delta_g - 2 * pp_d
    if shift_lhs != shift_rhs:
        raise AssertionError(
            f"Gorenstein shift law violated at d={d}: {shift_lhs} != {shift_rhs}"
        )
    return {
        "d": d,
        "deg_before": deg_s,
        "self_int_before": self_int_s,
        "delta_before": delta_before,
        "deg_g": deg_g,
        "self_int_g": self_int_g,
        "delta_g": delta_g,
        "iota": iota,
        "prim_pairing_d": pp_d,
        "deg_after": deg_next,
        "self_int_after": self_int_next,
        "delta_after": delta_after,
        "delta_shift": shift_lhs,
        "shift_law_exact": True,
        "is_ci_level_set_step": (delta_g == 0 and delta_after == delta_before),
        "strict_non_ci_gain_holds": (delta_g < 2 * pp_d),
        "strict_delta_drop": (0 <= delta_after < delta_before),
    }


def run_2d_descent_trajectory(d: int, d_cap: int = DEFAULT_D_CAP) -> dict[str, Any]:
    """
    Execute and certify the 7-step mixed CI + non-CI Gorenstein 2D (Delta_d, deg)
    descent trajectory on X_d subset P^5, matching `GorensteinDeltaDDescent.lean`.
    """
    d = _require_int(d, "d")
    if d < 4:
        raise ValueError("Trajectory requires hypersurface degree d >= 4")
    anchors = canonical_anchors_xd(d)
    s_p2 = anchors["P2_plane"]["self_int"]
    s_q2 = anchors["Q2_quadric"]["self_int"]
    s_12 = anchors["S12_cubic_scroll"]["self_int"]
    s_22 = anchors["S22_quartic_scroll"]["self_int"]
    s_ci = anchors["CI_H2"]["self_int"]

    # Composite starting anchor S1 = S(2,2) + P2 with overlap nu = 4 (reproducing d=4, deg=5, s=35, Delta=115)
    deg1 = 5
    s1 = s_22 + 8 + s_p2

    # Horizontal CI lift S0 = k0 * H^2 - S1 with deg0 > deg1
    k0 = 3 if d == 4 else (2 if d == 6 else 1)
    deg0 = k0 * d - deg1
    s0 = k0 * k0 * d - 2 * k0 * deg1 + s1

    # Intermediate CI-lifted Q2 state (demonstrates vertical Delta drop even when deg rises <= D_cap)
    k_mid = 2 if d == 4 else 1
    deg_q2_lift = k_mid * d - 2
    s_q2_lift = k_mid * k_mid * d - 2 * k_mid * 2 + s_q2

    if max(deg0, deg_q2_lift, d) > d_cap:
        raise ValueError(f"d_cap={d_cap} too small for degree d={d}")

    planned_states: list[tuple[str, int, int, str | None, int | None]] = [
        ("S0_CI_lift", deg0, s0, None, None),
        ("S1_composite", deg1, s1, "ci_link", k0),
        ("S22_quartic_scroll", 4, s_22, "gorenstein_non_ci", 1),
        ("S12_cubic_scroll", 3, s_12, "gorenstein_non_ci", 1),
        ("Q2_CI_lift", deg_q2_lift, s_q2_lift, "gorenstein_non_ci", 1),
        ("Q2_quadric", 2, s_q2, "ci_link", k_mid),
        ("P2_plane", 1, s_p2, "gorenstein_non_ci", 0),
        ("CI_H2", d, s_ci, "gorenstein_non_ci", 0),
    ]

    start_delta = hodge_discriminant_d(d, s0, deg0)
    start_phi = lex_potential(d_cap, start_delta, deg0)
    trajectory: list[dict[str, Any]] = [
        {
            "step": 0,
            "state": "S0_CI_lift",
            "move_kind": "init",
            "deg": deg0,
            "self_int": s0,
            "delta_d": start_delta,
            "lex_potential": start_phi,
        }
    ]

    prev_deg, prev_s, prev_delta, prev_phi = deg0, s0, start_delta, start_phi
    ci_steps = 0
    non_ci_steps = 0
    saw_degree_increase_on_vertical_drop = False

    for step_idx in range(1, len(planned_states)):
        name, target_deg, target_s, move_kind, param = planned_states[step_idx]
        assert move_kind is not None and param is not None
        if move_kind == "ci_link":
            tr = verify_ci_link_level_set(d, param, prev_deg, prev_s)
            ci_steps += 1
            if not (tr["delta_after"] == prev_delta and tr["deg_after"] < prev_deg):
                raise AssertionError("CI horizontal step must fix Delta_d and strictly drop deg")
        else:
            nu = param
            deg_g = prev_deg + target_deg
            self_int_g = prev_s + 2 * nu + target_s
            iota = prev_s + nu
            tr = verify_gorenstein_link_transition(d, prev_deg, prev_s, deg_g, self_int_g, iota)
            non_ci_steps += 1
            if not (tr["strict_non_ci_gain_holds"] and tr["strict_delta_drop"]):
                raise AssertionError("Non-CI Gorenstein vertical step must satisfy strict descent")
            if tr["deg_after"] > prev_deg:
                saw_degree_increase_on_vertical_drop = True

        if tr["deg_after"] != target_deg or tr["self_int_after"] != target_s:
            raise AssertionError("Trajectory state mismatch")
        if not (0 <= tr["deg_after"] <= d_cap and tr["delta_after"] >= 0):
            raise AssertionError("Trajectory left bounded nonnegative domain")

        next_phi = lex_potential(d_cap, tr["delta_after"], tr["deg_after"])
        if not (next_phi < prev_phi):
            raise AssertionError("2D lexicographic potential Phi failed to strictly decrease")

        trajectory.append(
            {
                "step": step_idx,
                "state": name,
                "move_kind": move_kind,
                "deg": tr["deg_after"],
                "self_int": tr["self_int_after"],
                "delta_d": tr["delta_after"],
                "lex_potential": next_phi,
                "phi_drop": prev_phi - next_phi,
                "deg_g": tr["deg_g"],
                "self_int_g": tr["self_int_g"],
                "delta_g": tr["delta_g"],
                "iota": tr["iota"],
                "prim_pairing_d": tr["prim_pairing_d"],
                "delta_shift": tr["delta_shift"],
                "shift_law_exact": tr["shift_law_exact"],
            }
        )
        prev_deg, prev_s, prev_delta, prev_phi = (
            tr["deg_after"],
            tr["self_int_after"],
            tr["delta_after"],
            next_phi,
        )

    return {
        "d": d,
        "d_cap": d_cap,
        "start_deg": deg0,
        "start_delta_d": start_delta,
        "start_lex_potential": start_phi,
        "end_deg": prev_deg,
        "end_delta_d": prev_delta,
        "end_lex_potential": prev_phi,
        "total_steps": len(trajectory) - 1,
        "ci_horizontal_steps": ci_steps,
        "non_ci_vertical_steps": non_ci_steps,
        "saw_degree_increase_on_vertical_drop": saw_degree_increase_on_vertical_drop,
        "strict_phi_drop_every_step": True,
        "reached_delta_zero_ci_anchor": prev_delta == 0,
        "trajectory": trajectory,
    }


# =============================================================================
# 4. Exact Galois-Orbit Prime-Factor Fourier Projector Pi_d = E_d P_K
#    (Matches tasks/07 hodge_prime_fourier_residual.py, generalized across d)
# =============================================================================


def eye_q(n: int) -> MatrixQ:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def zeros_q(rows: int, cols: int) -> MatrixQ:
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def vec_zero_q(n: int) -> VectorQ:
    return [Fraction(0) for _ in range(n)]


def vec_add_q(u: VectorQ, v: VectorQ) -> VectorQ:
    return [a + b for a, b in zip(u, v, strict=True)]


def vec_sub_q(u: VectorQ, v: VectorQ) -> VectorQ:
    return [a - b for a, b in zip(u, v, strict=True)]


def vec_scale_q(c: Fraction, u: VectorQ) -> VectorQ:
    return [c * a for a in u]


def mat_add_q(A: MatrixQ, B: MatrixQ) -> MatrixQ:
    return [[a + b for a, b in zip(ra, rb, strict=True)] for ra, rb in zip(A, B, strict=True)]


def mat_sub_q(A: MatrixQ, B: MatrixQ) -> MatrixQ:
    return [[a - b for a, b in zip(ra, rb, strict=True)] for ra, rb in zip(A, B, strict=True)]


def mat_scale_q(c: Fraction, A: MatrixQ) -> MatrixQ:
    return [[c * x for x in row] for row in A]


def mat_transpose_q(A: MatrixQ) -> MatrixQ:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_vec_q(A: MatrixQ, v: VectorQ) -> VectorQ:
    out: VectorQ = []
    for row in A:
        s = Fraction(0)
        for a, x in zip(row, v, strict=True):
            if a and x:
                s += a * x
        out.append(s)
    return out


def mat_mul_q(A: MatrixQ, B: MatrixQ) -> MatrixQ:
    """Exact Q matrix multiplication skipping zero entries (bit-identical to dense)."""
    if not A or not B:
        return zeros_q(len(A), len(B[0]) if B else 0)
    m, k, n = len(A), len(B), len(B[0])
    out = zeros_q(m, n)
    for i in range(m):
        row_a = A[i]
        row_out = out[i]
        for t in range(k):
            a = row_a[t]
            if a:
                row_b = B[t]
                for j in range(n):
                    b = row_b[j]
                    if b:
                        row_out[j] += a * b
    return out


def mat_pow_q(A: MatrixQ, exp: int) -> MatrixQ:
    if exp < 0:
        raise ValueError("Exponent must be nonnegative")
    res = eye_q(len(A))
    base = [row[:] for row in A]
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul_q(res, base)
        base = mat_mul_q(base, base)
        e >>= 1
    return res


def bilin_q(B: MatrixQ, x: VectorQ, y: VectorQ) -> Fraction:
    By = mat_vec_q(B, y)
    s = Fraction(0)
    for xi, byi in zip(x, By, strict=True):
        if xi and byi:
            s += xi * byi
    return s


def rref_q(A: MatrixQ) -> tuple[MatrixQ, list[int]]:
    if not A:
        return [], []
    m, n = len(A), len(A[0])
    M = [row[:] for row in A]
    pivots: list[int] = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = None
        for r in range(row, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        scale = M[row][col]
        if scale != 1:
            M[row] = [x / scale for x in M[row]]
        piv_row = M[row]
        for r in range(m):
            if r != row and M[r][col] != 0:
                fac = M[r][col]
                mr = M[r]
                for c in range(col, n):
                    pc = piv_row[c]
                    if pc:
                        mr[c] -= fac * pc
        pivots.append(col)
        row += 1
    return M, pivots


def mat_rank_q(A: MatrixQ) -> int:
    _, pivots = rref_q(A)
    return len(pivots)


def solve_square_q(A: MatrixQ, b: VectorQ) -> VectorQ:
    n = len(A)
    if n == 0:
        return []
    aug = [A[i][:] + [b[i]] for i in range(n)]
    R, pivots = rref_q(aug)
    if pivots != list(range(n)):
        raise ValueError("Singular linear system")
    return [R[i][n] for i in range(n)]


def independent_basis_q(vecs: Sequence[VectorQ], dim: int) -> list[VectorQ]:
    if not vecs:
        return []
    col_mat = [[v[i] for v in vecs] for i in range(dim)]
    _, pivots = rref_q(col_mat)
    return [vecs[j][:] for j in pivots]


def verify_spd_ldlt(B: MatrixQ) -> tuple[MatrixQ, VectorQ]:
    """Certify B is symmetric positive definite over exact Q via LDL^T factorization."""
    n = len(B)
    if n == 0 or any(len(row) != n for row in B):
        raise ValueError("Pairing matrix B must be non-empty square")
    for i in range(n):
        for j in range(i + 1, n):
            if B[i][j] != B[j][i]:
                raise ValueError(f"Pairing matrix B is not symmetric at ({i}, {j})")

    L = eye_q(n)
    D = vec_zero_q(n)
    for i in range(n):
        s = Fraction(0)
        for k in range(i):
            lik = L[i][k]
            if lik:
                s += lik * lik * D[k]
        d_i = B[i][i] - s
        if d_i <= 0:
            raise ValueError(f"B is not SPD (pivot D[{i}] = {q_str(d_i)} <= 0)")
        D[i] = d_i
        for j in range(i + 1, n):
            s_ji = Fraction(0)
            for k in range(i):
                ljk = L[j][k]
                lik = L[i][k]
                if ljk and lik:
                    s_ji += ljk * lik * D[k]
            L[j][i] = (B[j][i] - s_ji) / d_i

    D_mat = [[D[i] if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    recon = mat_mul_q(mat_mul_q(L, D_mat), mat_transpose_q(L))
    if recon != B:
        raise AssertionError("LDL^T reconstruction mismatch")
    return L, D


def distinct_prime_factors(m: int) -> list[int]:
    if m <= 0:
        raise ValueError("Order m must be a positive integer")
    factors: list[int] = []
    n = m
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        factors.append(n)
    return factors


def euler_totient(n: int) -> int:
    res, p, x = n, 2, n
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1 if p == 2 else 2
    if x > 1:
        res -= res // x
    return res


def mobius(n: int) -> int:
    if n == 1:
        return 1
    p = 2
    cnt = 0
    x = n
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            cnt += 1
        p += 1 if p == 2 else 2
    if x > 1:
        cnt += 1
    return -1 if cnt % 2 else 1


def ramanujan_sum(m: int, k: int) -> int:
    g = math.gcd(m, abs(k))
    q_val = m // g
    mu = mobius(q_val)
    if mu == 0:
        return 0
    return mu * (euler_totient(m) // euler_totient(q_val))


def _poly_div_exact_z(num: list[int], den: list[int]) -> list[int]:
    a = list(num)
    deg_b = len(den) - 1
    lead_b = den[-1]
    q_poly = [0] * (len(a) - deg_b)
    for i in range(len(q_poly) - 1, -1, -1):
        coeff = a[i + deg_b]
        if coeff % lead_b != 0:
            raise AssertionError("Non-exact polynomial division")
        c = coeff // lead_b
        q_poly[i] = c
        if c:
            for j in range(deg_b + 1):
                a[i + j] -= c * den[j]
    if any(x != 0 for x in a):
        raise AssertionError("Nonzero polynomial remainder")
    return q_poly


def cyclotomic_poly(n: int) -> list[int]:
    """Compute exact integer coefficients of the n-th cyclotomic polynomial Phi_n(x)."""
    cache: dict[int, list[int]] = {}

    def _build(k: int) -> list[int]:
        if k in cache:
            return cache[k]
        poly = [0] * (k + 1)
        poly[0] = -1
        poly[k] = 1
        for div in range(1, k):
            if k % div == 0:
                poly = _poly_div_exact_z(poly, _build(div))
        cache[k] = poly
        return poly

    return _build(n)


def cyclotomic_companion_block(m: int) -> tuple[MatrixQ, MatrixQ]:
    """
    Exact Q-representation of Q(zeta_m):
      - T = companion matrix of Phi_m(x) (exact order m)
      - B[i][j] = Tr_{Q(zeta_m)/Q}(zeta_m^{i-j}) = c_m(i - j) (integer SPD Gram matrix)
    Satisfies T^m == I and T^T B T == B identically.
    """
    phi_poly = cyclotomic_poly(m)
    deg = len(phi_poly) - 1
    T = zeros_q(deg, deg)
    for i in range(1, deg):
        T[i][i - 1] = Fraction(1)
    for i in range(deg):
        T[i][deg - 1] = Fraction(-phi_poly[i])
    B = [[Fraction(ramanujan_sum(m, i - j)) for j in range(deg)] for i in range(deg)]
    return T, B


def _block_diag(blocks: Sequence[MatrixQ]) -> MatrixQ:
    total = sum(len(blk) for blk in blocks)
    out = zeros_q(total, total)
    off = 0
    for blk in blocks:
        sz = len(blk)
        for i in range(sz):
            for j in range(sz):
                out[off + i][off + j] = blk[i][j]
        off += sz
    return out


def avg_op_q(T: MatrixQ, m: int, p: int) -> MatrixQ:
    if m % p != 0 or p <= 0:
        raise ValueError(f"p={p} must divide m={m}")
    n = len(T)
    S = mat_pow_q(T, m // p)
    acc = zeros_q(n, n)
    cur = eye_q(n)
    for _ in range(p):
        acc = mat_add_q(acc, cur)
        cur = mat_mul_q(cur, S)
    return mat_scale_q(Fraction(1, p), acc)


def prim_proj_q(T: MatrixQ, m: int) -> tuple[MatrixQ, dict[int, MatrixQ]]:
    n = len(T)
    I_n = eye_q(n)
    ap_map: dict[int, MatrixQ] = {}
    E = eye_q(n)
    for p in distinct_prime_factors(m):
        A_p = avg_op_q(T, m, p)
        ap_map[p] = A_p
        E = mat_mul_q(E, mat_sub_q(I_n, A_p))
    return E, ap_map


def kernel_avg_op_q(K_ops: Sequence[MatrixQ], dim: int) -> MatrixQ:
    if not K_ops:
        return eye_q(dim)
    acc = zeros_q(dim, dim)
    for R in K_ops:
        acc = mat_add_q(acc, R)
    return mat_scale_q(Fraction(1, len(K_ops)), acc)


def prime_laplacian_q(ap_map: dict[int, MatrixQ], dim: int) -> MatrixQ:
    acc = zeros_q(dim, dim)
    for A_p in ap_map.values():
        acc = mat_add_q(acc, A_p)
    return acc


@dataclass
class ResidualDecomp:
    basis: list[VectorQ]
    rank: int
    coeffs: VectorQ
    projection_a: VectorQ
    residual_r: VectorQ
    residual_norm_sq: Fraction
    pairing_r_c: Fraction


def decompose_residual_q(B: MatrixQ, S_vecs: Sequence[VectorQ], target_c: VectorQ) -> ResidualDecomp:
    """Exact B-orthogonal decomposition c = a + r with a in span(S_vecs), r in S^{perp_B}."""
    n = len(B)
    basis = independent_basis_q(S_vecs, n)
    k = len(basis)
    if k == 0:
        a = vec_zero_q(n)
        r = target_c[:]
        coeffs: VectorQ = []
    else:
        gram = [[bilin_q(B, basis[i], basis[j]) for j in range(k)] for i in range(k)]
        rhs = [bilin_q(B, basis[i], target_c) for i in range(k)]
        coeffs = solve_square_q(gram, rhs)
        a = vec_zero_q(n)
        for lam, v in zip(coeffs, basis, strict=True):
            a = vec_add_q(a, vec_scale_q(lam, v))
        r = vec_sub_q(target_c, a)

    for v in basis:
        if bilin_q(B, v, r) != 0:
            raise AssertionError("Orthogonality B(v, r) == 0 failed")
    norm_sq = bilin_q(B, r, r)
    pairing_rc = bilin_q(B, r, target_c)
    if norm_sq != pairing_rc:
        raise AssertionError("Residual identity B(r, c) == B(r, r) failed")
    if norm_sq < 0 or (any(x != 0 for x in r) and norm_sq == 0):
        raise AssertionError("Positive-definiteness violated on residual")

    return ResidualDecomp(
        basis=basis,
        rank=k,
        coeffs=coeffs,
        projection_a=a,
        residual_r=r,
        residual_norm_sq=norm_sq,
        pairing_r_c=pairing_rc,
    )


def _circulant_regular_and_sign_k_system(d: int) -> tuple[MatrixQ, MatrixQ, list[MatrixQ], int, int]:
    """Regular C_d circulant SPD block + 2-dim sign-K block (exact match with tasks/07 for d=6)."""
    n = d + 2
    T = zeros_q(n, n)
    for i in range(d):
        T[(i + 1) % d][i] = Fraction(1)
    T[d][d + 1] = Fraction(1)
    T[d + 1][d] = Fraction(1)

    K_gen = eye_q(n)
    K_gen[d][d] = Fraction(-1)
    K_gen[d + 1][d + 1] = Fraction(-1)
    K_ops = [eye_q(n), K_gen]

    B = zeros_q(n, n)
    for i in range(d):
        B[i][i] = Fraction(3)
        B[i][(i + 1) % d] = Fraction(1)
        B[i][(i - 1) % d] = Fraction(1)
    B[d][d] = Fraction(2)
    B[d + 1][d + 1] = Fraction(2)
    return B, T, K_ops, 0, d


def _cyclotomic_orbit_system(d: int) -> tuple[MatrixQ, MatrixQ, list[MatrixQ], int, int]:
    """
    Exact rational B_d-isometry representation of Z/dZ x Z/2Z with:
      - Block 0: primitive Galois orbit Q(zeta_d) of dim phi(d) (L_d eigenvalue 0)
      - Imprimitive prime-mode blocks realizing ALL L_d eigenvalues 1..omega(d)
        and distinct nontrivial A_p for every p | d
      - Final 2-dim sign-K block (K = -I_2) realizing non-K-invariant noise.
    """
    if d == 4:
        return _circulant_regular_and_sign_k_system(4)
    if d == 6:
        return _circulant_regular_and_sign_k_system(6)

    if d == 33:
        # primes {3, 11}, omega=2: Phi_33 (eig 0), Phi_3 (eig 1: A_11=I), Phi_11 (eig 1: A_3=I), Phi_1 (eig 2)
        imprim_orders = [3, 11, 1]
        k_block_order = 3
    elif d == 50:
        # primes {2, 5}, omega=2: Phi_50 (eig 0), Phi_2 (eig 1: A_5=I), Phi_25 (eig 1: A_2=I), Phi_1 (eig 2)
        imprim_orders = [2, 25, 1]
        k_block_order = 2
    elif d == 114:
        # primes {2, 3, 19}, omega=3: Phi_114 (eig 0), Phi_6 (eig 1: A_19=I),
        # Phi_2 (eig 2: A_3=A_19=I), Phi_3 (eig 2: A_2=A_19=I), Phi_1 (eig 3: all I)
        imprim_orders = [6, 2, 3, 1]
        k_block_order = 2
    else:
        # Generic construction for any positive integer d >= 2
        primes = distinct_prime_factors(d)
        imprim_orders = [1]
        for p in primes:
            if d // p > 1 and (d // p) not in imprim_orders:
                imprim_orders.append(d // p)
        k_block_order = 1

    T_blocks: list[MatrixQ] = []
    B_blocks: list[MatrixQ] = []

    T_prim, B_prim = cyclotomic_companion_block(d)
    prim_dim = len(T_prim)
    T_blocks.append(T_prim)
    B_blocks.append(B_prim)

    for ord_m in imprim_orders:
        Tm, Bm = cyclotomic_companion_block(ord_m)
        T_blocks.append(Tm)
        B_blocks.append(Bm)

    k_start = sum(len(blk) for blk in T_blocks)
    if k_block_order == 2 and d % 2 == 0:
        Tk = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
        Bk = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(2)]]
    elif k_block_order == 3 and d % 3 == 0:
        Tk, Bk = cyclotomic_companion_block(3)
    else:
        Tk = eye_q(2)
        Bk = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(2)]]
    T_blocks.append(Tk)
    B_blocks.append(Bk)

    T = _block_diag(T_blocks)
    B = _block_diag(B_blocks)
    n = len(T)
    K_gen = eye_q(n)
    for i in range(k_start, n):
        K_gen[i][i] = Fraction(-1)
    K_ops = [eye_q(n), K_gen]
    return B, T, K_ops, prim_dim, k_start


def certify_galois_orbit_residual_for_degree(d: int) -> dict[str, Any]:
    """
    Build and certify the exact Galois-orbit prime-factor Fourier projector
    Pi_d = E_d P_K, spectral sweep prod_{k=1}^{omega(d)} (I - L_d/k) == E_d,
    and B_d-orthogonal residual augmentation for hypersurface degree d.
    """
    B, T, K_ops, prim_dim_hint, k_start = _cyclotomic_orbit_system(d)
    n = len(B)
    I_n = eye_q(n)
    Z_n = zeros_q(n, n)

    # 1. Exact SPD LDL^T certification of B_d
    _, ldlt_diag = verify_spd_ldlt(B)

    # 2. Exact order T^d == I and B_d-isometry checks
    if mat_pow_q(T, d) != I_n:
        raise AssertionError(f"T^{d} != I")
    if mat_mul_q(mat_mul_q(mat_transpose_q(T), B), T) != B:
        raise AssertionError(f"T is not a B_{d}-isometry")
    for idx, R in enumerate(K_ops):
        if mat_mul_q(mat_mul_q(mat_transpose_q(R), B), R) != B:
            raise AssertionError(f"K_ops[{idx}] is not a B_{d}-isometry")
        if mat_mul_q(T, R) != mat_mul_q(R, T):
            raise AssertionError(f"T does not commute with K_ops[{idx}]")

    # 3. Build A_p, E_d, P_K, Pi_d = E_d P_K, L_d = sum_{p|d} A_p
    primes = distinct_prime_factors(d)
    omega = len(primes)
    E_d, ap_map = prim_proj_q(T, d)
    P_K = kernel_avg_op_q(K_ops, n)
    Pi_d = mat_mul_q(E_d, P_K)
    L_d = prime_laplacian_q(ap_map, n)

    # 4. Certify every algebraic theorem from PrimeFourierProjector.lean
    ap_idem = all(mat_mul_q(op, op) == op for op in ap_map.values())
    ap_kills_ed = all(mat_mul_q(op, E_d) == Z_n for op in ap_map.values())
    ed_idem = mat_mul_q(E_d, E_d) == E_d
    pk_idem = mat_mul_q(P_K, P_K) == P_K
    pi_idem = mat_mul_q(Pi_d, Pi_d) == Pi_d

    ed_sa = mat_mul_q(mat_transpose_q(E_d), B) == mat_mul_q(B, E_d)
    pk_sa = mat_mul_q(mat_transpose_q(P_K), B) == mat_mul_q(B, P_K)
    pi_sa = mat_mul_q(mat_transpose_q(Pi_d), B) == mat_mul_q(B, Pi_d)
    ld_sa = mat_mul_q(mat_transpose_q(L_d), B) == mat_mul_q(B, L_d)

    rank_E = mat_rank_q(E_d)
    rank_L = mat_rank_q(L_d)
    rank_Pi = mat_rank_q(Pi_d)
    ker_L_eq_range_E = (mat_mul_q(L_d, E_d) == Z_n) and (rank_L + rank_E == n)

    # 5. Exact omega(d)-step spectral sweep & strict sharpness at step < omega(d)
    sweep = eye_q(n)
    premature_match = False
    for k in range(1, omega + 1):
        sweep = mat_mul_q(sweep, mat_sub_q(I_n, mat_scale_q(Fraction(1, k), L_d)))
        if k < omega and sweep == E_d:
            premature_match = True
    spectral_sweep_exact = (sweep == E_d)

    for label, flag in (
        ("A_p_idempotent", ap_idem),
        ("A_p_mul_E_d_zero", ap_kills_ed),
        ("E_d_idempotent", ed_idem),
        ("P_K_idempotent", pk_idem),
        ("Pi_d_idempotent", pi_idem),
        ("E_d_B_self_adjoint", ed_sa),
        ("P_K_B_self_adjoint", pk_sa),
        ("Pi_d_B_self_adjoint", pi_sa),
        ("L_d_B_self_adjoint", ld_sa),
        ("ker_L_d_eq_range_E_d", ker_L_eq_range_E),
        ("spectral_sweep_eq_E_d", spectral_sweep_exact),
        ("spectral_sweep_sharp", not premature_match),
    ):
        if not flag:
            raise AssertionError(f"Galois-orbit certificate failed for d={d}: {label}")

    # 6. Extract canonical primitive Galois-orbit vectors u1, u2 in range(Pi_d),
    #    construct target c = u1 + u2, initial span S = [u1, imprimitive_vec],
    #    and contaminated seed z_0 carrying primitive + imprimitive + non-K noise!
    if d == 4:
        u1 = [Fraction(x) for x in (1, 0, -1, 0, 0, 0)]
        u2 = [Fraction(x) for x in (0, 1, 0, -1, 0, 0)]
        imprim_vec = [Fraction(x) for x in (1, 1, 1, 1, 0, 0)]
        seed_z0 = [Fraction(x) for x in (1, 2, 0, -1, 5, -7)]
    elif d == 6:
        u1 = [Fraction(x) for x in (1, 0, -1, -1, 0, 1, 0, 0)]
        u2 = [Fraction(x) for x in (0, 1, 1, 0, -1, -1, 0, 0)]
        imprim_vec = [Fraction(x) for x in (1, 1, 1, 1, 1, 1, 0, 0)]
        seed_z0 = [Fraction(x) for x in (1, 2, 3, 0, 0, 0, 5, -7)]
    else:
        u1 = vec_zero_q(n)
        u2 = vec_zero_q(n)
        u1[0] = Fraction(1)
        u2[1] = Fraction(1)
        imprim_vec = vec_zero_q(n)
        imprim_vec[prim_dim_hint] = Fraction(1)
        seed_z0 = vec_zero_q(n)
        seed_z0[0] = Fraction(1)
        seed_z0[1] = Fraction(3)
        # Contaminate every imprimitive block and the non-K-invariant block
        for idx in range(prim_dim_hint, k_start):
            seed_z0[idx] = Fraction(2)
        seed_z0[k_start] = Fraction(5)
        if k_start + 1 < n:
            seed_z0[k_start + 1] = Fraction(-7)

    if mat_vec_q(Pi_d, u1) != u1 or mat_vec_q(Pi_d, u2) != u2:
        raise AssertionError(f"Canonical primitive vectors not fixed by Pi_{d}")

    target_c = vec_add_q(u1, u2)
    S_init = [u1, imprim_vec]

    before = decompose_residual_q(B, S_init, target_c)
    r = before.residual_r
    r_in_orbit = (mat_vec_q(Pi_d, r) == r)
    z_proj = mat_vec_q(Pi_d, seed_z0)
    pair_raw = bilin_q(B, r, seed_z0)
    pair_proj = bilin_q(B, r, z_proj)

    if not r_in_orbit:
        raise AssertionError(f"Residual r not in primitive Galois orbit for d={d}")
    if pair_proj != pair_raw or pair_proj == 0:
        raise AssertionError(
            f"Projected pairing failed for d={d}: B(r, Pi z0)={pair_proj}, B(r, z0)={pair_raw}"
        )

    # Energy audit: seed has strictly positive Laplacian energy; Pi_d z_0 has zero energy
    seed_energy = bilin_q(B, mat_vec_q(L_d, seed_z0), seed_z0)
    proj_energy = bilin_q(B, mat_vec_q(L_d, z_proj), z_proj)
    if not (seed_energy > 0 and proj_energy == 0):
        raise AssertionError(f"Laplacian energy audit failed for d={d}: seed={seed_energy}, proj={proj_energy}")

    after = decompose_residual_q(B, S_init + [z_proj], target_c)
    if after.rank != before.rank + 1:
        raise AssertionError(f"Expected strict rank increase for d={d}")
    if not (after.residual_norm_sq < before.residual_norm_sq):
        raise AssertionError(f"Expected strict residual norm drop for d={d}")

    return {
        "d": d,
        "prime_factors": primes,
        "omega_d": omega,
        "euler_phi_d": euler_totient(d),
        "ambient_dim": n,
        "ldlt_spd_certified": True,
        "ldlt_min_pivot_q": q_str(min(ldlt_diag)),
        "rank_E_d": rank_E,
        "rank_L_d": rank_L,
        "rank_Pi_d": rank_Pi,
        "ker_L_d_eq_range_E_d": ker_L_eq_range_E,
        "spectral_sweep_steps": omega,
        "spectral_sweep_eq_E_d": spectral_sweep_exact,
        "spectral_sweep_strictly_sharp": not premature_match,
        "Pi_d_idempotent": pi_idem,
        "Pi_d_B_self_adjoint": pi_sa,
        "initial_rank": before.rank,
        "final_rank": after.rank,
        "strict_rank_increase": after.rank == before.rank + 1,
        "initial_residual_norm_sq_q": q_str(before.residual_norm_sq),
        "final_residual_norm_sq_q": q_str(after.residual_norm_sq),
        "strict_residual_norm_drop": after.residual_norm_sq < before.residual_norm_sq,
        "target_reconstructed": after.residual_norm_sq == 0,
        "residual_in_primitive_galois_orbit": r_in_orbit,
        "pairing_B_r_z0_q": q_str(pair_raw),
        "pairing_B_r_Pi_z0_q": q_str(pair_proj),
        "pairing_preserved_and_nonzero": (pair_proj == pair_raw and pair_proj != 0),
        "seed_laplacian_energy_q": q_str(seed_energy),
        "projected_laplacian_energy_q": q_str(proj_energy),
    }


# =============================================================================
# 5. Full Coupled Pipeline Across d in {4, 6, 33, 50, 114} & Certificate Export
# =============================================================================


SCRAMBLERS_BY_DEGREE: dict[int, MatrixZ] = {
    4: [[3, 11], [2, 7]],     # det(M) = -1
    6: [[5, 18], [3, 11]],    # det(M) = +1
    33: [[3, 11], [2, 7]],    # det(M) = -1
    50: [[5, 18], [3, 11]],   # det(M) = +1
    114: [[3, 11], [2, 7]],   # det(M) = -1
}


def run_coupled_degree_pipeline(d: int, d_cap: int = DEFAULT_D_CAP) -> dict[str, Any]:
    """
    Execute all 3 coupled exact stages for smooth hypersurface X_d subset P^5:
      Stage 1: Scramble canonical (P^2, S(2,2)) rank-2 Hodge Gram matrix by M in GL_2(Z)
               and recover it via exact GL_2(Z) Gauss/LLL reduction (U^T G U == G_red).
      Stage 2: Execute 7-step mixed CI + non-CI Gorenstein 2D (Delta_d, deg) descent
               with strict Phi(Delta_d, deg) drop down to CI(H^2) (Delta_d = 0).
      Stage 3: Certify exact Galois-orbit projector Pi_d = E_d P_K, omega(d)-step sweep,
               and nonzero B_d(r, Pi_d z_0) == B_d(r, z_0) residual rank augmentation.
    """
    anchors = canonical_anchors_xd(d)
    d_p2 = anchors["P2_plane"]["delta_d"]
    d_22 = anchors["S22_quartic_scroll"]["delta_d"]
    g_canon: MatrixZ = [[d_p2, d * d - 4], [d * d - 4, d_22]]

    scrambler_m = SCRAMBLERS_BY_DEGREE.get(d, [[3, 11], [2, 7]])
    det_m = _det2_z(scrambler_m)
    if det_m not in (1, -1):
        raise AssertionError("Scrambler M must be unimodular")
    g_scrambled = _mat_mul_z(_mat_mul_z(_mat_transpose_z(scrambler_m), g_canon), scrambler_m)
    lll_cert = certify_gl2_lll_reduction(g_scrambled, delta_num=3, delta_den=4)
    if lll_cert["gram_reduced"] != g_canon:
        raise AssertionError(
            f"GL_2(Z) LLL failed to recover canonical Gram matrix at d={d}: {lll_cert['gram_reduced']} != {g_canon}"
        )

    descent_cert = run_2d_descent_trajectory(d, d_cap=d_cap)
    galois_cert = certify_galois_orbit_residual_for_degree(d)

    return {
        "d": d,
        "is_composite_degree": len(distinct_prime_factors(d)) >= 2,
        "prime_factors": distinct_prime_factors(d),
        "omega_d": len(distinct_prime_factors(d)),
        "canonical_anchors": anchors,
        "stage1_gl2_lll_reduction": {
            "gram_canonical": g_canon,
            "scrambler_m": scrambler_m,
            "scrambler_det": det_m,
            "recovered_exact_canonical_gram": True,
            **lll_cert,
        },
        "stage2_gorenstein_2d_descent": descent_cert,
        "stage3_galois_orbit_residual": galois_cert,
    }


def build_gorenstein_delta_d_certificate(
    degrees: Sequence[int] = TARGET_DEGREES,
    d_cap: int = DEFAULT_D_CAP,
) -> dict[str, Any]:
    """Build deterministic exact-Q/Z certificate bundle across d in {4, 6, 33, 50, 114}."""
    deg_list = [int(d) for d in degrees]
    per_degree: dict[str, Any] = {}
    for d in deg_list:
        per_degree[str(d)] = run_coupled_degree_pipeline(d, d_cap=d_cap)

    # Also verify d=4 15-shear witness from reference (27, 12, 64) -> (27, 417, 6499) -> (27, 12, 64)
    d4_shear15 = certify_gl2_lll_reduction([[27, 417], [417, 6499]], delta_num=3, delta_den=4)
    if d4_shear15["gram_reduced"] != [[27, 12], [12, 64]]:
        raise AssertionError("d=4 15-shear witness recovery failed")

    # Summary table tailored for visualizer Tab 5
    summary_rows = []
    for d in deg_list:
        rec = per_degree[str(d)]
        s1 = rec["stage1_gl2_lll_reduction"]
        s2 = rec["stage2_gorenstein_2d_descent"]
        s3 = rec["stage3_galois_orbit_residual"]
        summary_rows.append(
            {
                "d": d,
                "prime_factors": rec["prime_factors"],
                "omega_d": rec["omega_d"],
                "plane_delta_d": rec["canonical_anchors"]["P2_plane"]["delta_d"],
                "quadric_delta_d": rec["canonical_anchors"]["Q2_quadric"]["delta_d"],
                "s12_delta_d": rec["canonical_anchors"]["S12_cubic_scroll"]["delta_d"],
                "s22_delta_d": rec["canonical_anchors"]["S22_quartic_scroll"]["delta_d"],
                "lll_det_u": s1["det_u"],
                "lll_max_diag_before": s1["max_diag_before"],
                "lll_max_diag_after": s1["max_diag_after"],
                "descent_start_delta_d": s2["start_delta_d"],
                "descent_end_delta_d": s2["end_delta_d"],
                "descent_steps": s2["total_steps"],
                "galois_rank_pi": s3["rank_Pi_d"],
                "galois_pairing_q": s3["pairing_B_r_Pi_z0_q"],
                "galois_rank_transition": f"{s3['initial_rank']}->{s3['final_rank']}",
            }
        )

    payload: dict[str, Any] = {
        "schema": "gorenstein-liaison-delta-d-descent/v1",
        "stdlib_only_zero_float": True,
        "target_degrees": deg_list,
        "composite_degrees": [d for d in deg_list if len(distinct_prime_factors(d)) >= 2],
        "baseline_degree": 4 if 4 in deg_list else deg_list[0],
        "d_cap": d_cap,
        "summary_table": summary_rows,
        "d4_shear15_witness": d4_shear15,
        "degrees": per_degree,
    }
    canonical_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical_bytes).hexdigest()
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact-Q/Z GL_2(Z) LLL + Gorenstein Delta_d descent + Galois-orbit residual pipeline"
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default=None,
        help="Optional path to write the deterministic JSON certificate (LF UTF-8)",
    )
    parser.add_argument(
        "--d-cap",
        type=int,
        default=DEFAULT_D_CAP,
        help=f"Degree window bound D_cap (default: {DEFAULT_D_CAP})",
    )
    args = parser.parse_args(argv)

    cert = build_gorenstein_delta_d_certificate(degrees=TARGET_DEGREES, d_cap=args.d_cap)
    if args.json_out:
        out_path = pathlib.Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")

    for row in cert["summary_table"]:
        print(
            f"[PASS] X_{row['d']} (primes={row['prime_factors']}, omega={row['omega_d']}): "
            f"Delta_{row['d']}(P^2)={row['plane_delta_d']}, "
            f"GL2 LLL det(U)={row['lll_det_u']:+d} ({row['lll_max_diag_before']}->{row['lll_max_diag_after']}), "
            f"2D descent {row['descent_start_delta_d']}->{row['descent_end_delta_d']} ({row['descent_steps']} steps), "
            f"Pi_{row['d']} rank={row['galois_rank_pi']} B(r,Pi z0)={row['galois_pairing_q']} span {row['galois_rank_transition']}"
        )
    print(f"[PASS] Certificate SHA-256: {cert['certificate_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
