#!/usr/bin/env python3
"""Exact Q / Q(i) verifier for Split Weil Eightfold (E_i^8) K_{2,2} curvature,
SU(4,4) invariance hyperplane, Atiyah cut tensor-rank bounds, and 8/16 moving
directions from PhantasticUniverse/formal-research (CURVATURE.md, SCALED.md,
CONNECTED.md, EIGHT.md).

Pure Python 3.12+ standard library only (zero floats, zero NumPy, zero tolerances).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
import math
import pathlib
import sys
from typing import Iterable


# ---------------------------------------------------------------------------
# Exact Gaussian Rational Field Q(i): canonical triple (re_num, im_num, den)
# ---------------------------------------------------------------------------

Qi = tuple[int, int, int]
Q0: Qi = (0, 0, 1)
Q1: Qi = (1, 0, 1)
Q_NEG1: Qi = (-1, 0, 1)
QI: Qi = (0, 1, 1)
Q_NEGI: Qi = (0, -1, 1)
UNITS: tuple[Qi, Qi, Qi, Qi] = (Q1, QI, Q_NEG1, Q_NEGI)
PHASES: tuple[int, int, int, int] = (0, 1, 2, 3)


def _check_int(x: object, name: str = "value") -> int:
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError(f"{name} must be an exact int, got {type(x).__name__}")
    return x


def _check_rat(x: object, name: str = "value") -> Fraction:
    if isinstance(x, bool):
        raise TypeError(f"{name} must be an exact int or Fraction, got bool")
    if isinstance(x, int):
        return Fraction(x, 1)
    if isinstance(x, Fraction):
        return x
    raise TypeError(f"{name} must be an exact int or Fraction, got {type(x).__name__}")


def qi_norm(a: int, b: int, d: int) -> Qi:
    _check_int(a, "re_num")
    _check_int(b, "im_num")
    _check_int(d, "den")
    if d == 0:
        raise ZeroDivisionError("Zero denominator in Q(i)")
    if a == 0 and b == 0:
        return Q0
    if d < 0:
        a, b, d = -a, -b, -d
    g = math.gcd(math.gcd(abs(a), abs(b)), d)
    return (a // g, b // g, d // g)


def qi(re: int | Fraction, im: int | Fraction = 0) -> Qi:
    rf = _check_rat(re, "re")
    imf = _check_rat(im, "im")
    den = math.lcm(rf.denominator, imf.denominator)
    return qi_norm(
        rf.numerator * (den // rf.denominator),
        imf.numerator * (den // imf.denominator),
        den,
    )


def qadd(x: Qi, y: Qi) -> Qi:
    a, b, d1 = x
    c, e, d2 = y
    if d1 == d2:
        return qi_norm(a + c, b + e, d1)
    return qi_norm(a * d2 + c * d1, b * d2 + e * d1, d1 * d2)


def qsub(x: Qi, y: Qi) -> Qi:
    a, b, d1 = x
    c, e, d2 = y
    if d1 == d2:
        return qi_norm(a - c, b - e, d1)
    return qi_norm(a * d2 - c * d1, b * d2 - e * d1, d1 * d2)


def qneg(x: Qi) -> Qi:
    return (-x[0], -x[1], x[2])


def qmul(x: Qi, y: Qi) -> Qi:
    a, b, d1 = x
    c, e, d2 = y
    return qi_norm(a * c - b * e, a * e + b * c, d1 * d2)


def qconj(x: Qi) -> Qi:
    return (x[0], -x[1], x[2])


def qnorm2(x: Qi) -> Fraction:
    a, b, d = x
    return Fraction(a * a + b * b, d * d)


def qdiv(x: Qi, y: Qi) -> Qi:
    c, e, d2 = y
    n2 = c * c + e * e
    if n2 == 0:
        raise ZeroDivisionError("Division by zero in Q(i)")
    a, b, d1 = x
    return qi_norm((a * c + b * e) * d2, (b * c - a * e) * d2, d1 * n2)


def frac_str(val: int | Fraction) -> str:
    f = _check_rat(val)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


# ---------------------------------------------------------------------------
# Exact Sparse Q(i) Rank & RREF Nullspace (Zero Floats / Zero SVD)
# ---------------------------------------------------------------------------

def rank_sparse_cols_qi(cols: list[dict[object, Qi]]) -> int:
    """Exact rank over Q(i) of a list of sparse column vectors via strict upper-triangular
    pivot elimination (key-order independent and 100% deterministic).
    """
    key_to_idx: dict[object, int] = {}
    pivots: dict[int, dict[int, Qi]] = {}
    for raw_col in cols:
        col: dict[int, Qi] = {}
        for k, raw_v in raw_col.items():
            v = qi_norm(*raw_v)
            if v == Q0:
                continue
            idx = key_to_idx.get(k)
            if idx is None:
                idx = len(key_to_idx)
                key_to_idx[k] = idx
            col[idx] = v
        while col:
            lead = min(col)
            pcol = pivots.get(lead)
            if pcol is None:
                inv = qdiv(Q1, col[lead])
                pivots[lead] = {k: qmul(v, inv) for k, v in col.items()}
                break
            factor = col[lead]
            for k, pv in pcol.items():
                nv = qsub(col.get(k, Q0), qmul(factor, pv))
                if nv == Q0:
                    col.pop(k, None)
                else:
                    col[k] = nv
    return len(pivots)


def rref_and_nullspace_qi(mat: list[list[Qi]]) -> tuple[int, list[list[Qi]]]:
    """Exact RREF rank and basis of ker(mat) over Q(i)."""
    if not mat:
        return 0, []
    ncols = len(mat[0])
    if any(len(row) != ncols for row in mat):
        raise ValueError("Ragged matrix passed to rref_and_nullspace_qi")
    if ncols == 0:
        return 0, []
    rows = [[qi_norm(*v) for v in r] for r in mat]
    nrows = len(rows)
    pivot_cols: list[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if rows[i][c] != Q0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = qdiv(Q1, rows[r][c])
        rows[r] = [qmul(v, inv) if v != Q0 else Q0 for v in rows[r]]
        for i in range(nrows):
            if i != r and rows[i][c] != Q0:
                fac = rows[i][c]
                rows[i] = [
                    qsub(rows[i][j], qmul(fac, rows[r][j]))
                    if rows[r][j] != Q0
                    else rows[i][j]
                    for j in range(ncols)
                ]
        pivot_cols.append(c)
        r += 1
        if r == nrows:
            break

    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(ncols) if c not in pivot_set]
    null_basis: list[list[Qi]] = []
    for fc in free_cols:
        vec = [Q0] * ncols
        vec[fc] = Q1
        for row_idx, pc in enumerate(pivot_cols):
            if rows[row_idx][fc] != Q0:
                vec[pc] = qneg(rows[row_idx][fc])
        null_basis.append(vec)
    return len(pivot_cols), null_basis


# ---------------------------------------------------------------------------
# Exact Exterior Algebra on E_i^4 (8 generators) & E_i^8 (16 generators)
# Coordinates per fourfold offset s in {0, 8}:
#   s+0..s+3 : u_0, u_1, u_2, u_3 = dz_0, dz_1, dw_0, dw_1
#   s+4..s+7 : v_0, v_1, v_2, v_3 = (i/2) d\bar{z}_0, ..., (i/2) d\bar{w}_1
# ---------------------------------------------------------------------------

Form = dict[tuple[int, ...], Qi]


def form_add(*forms: Form) -> Form:
    out: Form = {}
    for f in forms:
        for k, v in f.items():
            nv = qadd(out.get(k, Q0), v)
            if nv == Q0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def form_scale(f: Form, c: Qi) -> Form:
    if c == Q0:
        return {}
    return {k: qmul(v, c) for k, v in f.items()}


def wedge_sign_merge(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, tuple[int, ...]] | None:
    if not a:
        return 1, b
    if not b:
        return 1, a
    out: list[int] = []
    i = j = inv = 0
    la, lb = len(a), len(b)
    while i < la and j < lb:
        ai, bj = a[i], b[j]
        if ai == bj:
            return None
        if ai < bj:
            out.append(ai)
            i += 1
        else:
            out.append(bj)
            inv += la - i
            j += 1
    out.extend(a[i:])
    out.extend(b[j:])
    return (-1 if (inv & 1) else 1), tuple(out)


def form_wedge(f: Form, g: Form) -> Form:
    out: Form = {}
    for ka, va in f.items():
        for kb, vb in g.items():
            merged = wedge_sign_merge(ka, kb)
            if merged is None:
                continue
            sgn, key = merged
            prod = qmul(va, vb)
            if sgn < 0:
                prod = qneg(prod)
            nv = qadd(out.get(key, Q0), prod)
            if nv == Q0:
                out.pop(key, None)
            else:
                out[key] = nv
    return out


def form_theta(offset: int = 0) -> Form:
    return {(offset + j, offset + 4 + j): Q1 for j in range(4)}


def form_weil(offset: int, phase: int) -> Form:
    """W_k = -2 * (i^k u_0 u_1 v_2 v_3 + (-i)^k u_2 u_3 v_0 v_1), matching
    CURVATURE.md / verify_matching.py normalization (integral(W_0^2) = 8,
    alpha^2 ^ W_k = 8 Re(i^k conj(det C))).
    """
    k = phase % 4
    c_pos = qmul(qi(-2), UNITS[k])
    c_neg = qmul(qi(-2), qconj(UNITS[k]))
    m_pos = (offset + 0, offset + 1, offset + 6, offset + 7)
    m_neg = (offset + 2, offset + 3, offset + 4, offset + 5)
    return {m_pos: c_pos, m_neg: c_neg}


# ---------------------------------------------------------------------------
# 1. Hermitian-Einstein Curvature Cone & Exact Quadratic/Cubic Proofs
# ---------------------------------------------------------------------------

def check_he_curvature_cone(
    r: int | Fraction,
    a: int | Fraction,
    u: int | Fraction = 1,
    v: int | Fraction = 0,
) -> dict[str, object]:
    """Exact Q predicate for a^2 >= r * sqrt(u^2 + v^2) (equivalently a^4 >= r^2 (u^2+v^2))."""
    rf = _check_rat(r, "r")
    af = _check_rat(a, "a")
    uf = _check_rat(u, "u")
    vf = _check_rat(v, "v")
    if rf <= 0:
        raise ValueError("Rank r must be positive")
    lhs = af ** 4
    weil_norm2 = uf * uf + vf * vf
    rhs = (rf * rf) * weil_norm2
    margin = lhs - rhs
    # Also report linear margin a^2 - r*|W| when |W| is rational (square norm).
    is_rat_norm = False
    linear_margin: Fraction | None = None
    num_sqrt = math.isqrt(weil_norm2.numerator)
    den_sqrt = math.isqrt(weil_norm2.denominator)
    if num_sqrt * num_sqrt == weil_norm2.numerator and den_sqrt * den_sqrt == weil_norm2.denominator:
        is_rat_norm = True
        w_norm = Fraction(num_sqrt, den_sqrt)
        linear_margin = af * af - rf * w_norm
    status = "STRICT_INTERIOR" if margin > 0 else ("BORDERLINE_EQUALITY" if margin == 0 else "OUTSIDE_CONE")
    return {
        "r": frac_str(rf),
        "a": frac_str(af),
        "u": frac_str(uf),
        "v": frac_str(vf),
        "slope_a_over_r": frac_str(af / rf),
        "curvature_ratio_a2_over_r": frac_str((af * af) / rf),
        "a_sq": frac_str(af * af),
        "weil_norm_sq": frac_str(weil_norm2),
        "a4_minus_r2_w2": frac_str(margin),
        "linear_margin_a2_minus_rw": frac_str(linear_margin) if is_rat_norm and linear_margin is not None else None,
        "passes_he_cone": margin >= 0,
        "hits_equality": margin == 0,
        "status": status,
    }


def verify_hermitian_einstein_identities() -> dict[str, object]:
    """Verify all 136 polarized Hermitian quadratic identities (CURVATURE.md)
    and all 4 x 220 = 880 polarized cubic equality-cone vanishings (SCALED.md).
    """
    vol = tuple(range(8))
    z_form: Form = {(0, 4): Q1, (1, 5): Q1}
    w_form: Form = {(2, 6): Q1, (3, 7): Q1}
    cross = form_wedge(z_form, w_form)
    th = form_theta(0)
    assert th == form_add(z_form, w_form)

    th2 = form_wedge(th, th)
    assert form_wedge(th2, cross).get(vol, Q0) == qi(8)
    assert form_wedge(th2, th2).get(vol, Q0) == qi(24)

    for i, j in product(PHASES, repeat=2):
        ww = form_wedge(form_weil(0, i), form_weil(0, j)).get(vol, Q0)
        assert ww == qi(8 * UNITS[(i - j) % 4][0])
        assert not form_wedge(form_weil(0, i), cross)

    # 16 Hermitian basis 2-forms + 120 pairwise sums = 136 polarizations
    h_basis: list[Form] = []
    for i in range(4):
        h_basis.append({(i, 4 + i): Q1})
    for i, j in combinations(range(4), 2):
        for unit in (Q1, QI):
            h_basis.append({(i, 4 + j): unit, (j, 4 + i): qconj(unit)})
    assert len(h_basis) == 16
    quad_tests = h_basis + [form_add(a, b) for a, b in combinations(h_basis, 2)]
    assert len(quad_tests) == 136

    for h in quad_tests:
        def entry(r_idx: int, c_idx: int) -> Qi:
            return h.get((r_idx, 4 + c_idx), Q0)

        tr_a = qadd(entry(0, 0), entry(1, 1))
        tr_b = qadd(entry(2, 2), entry(3, 3))
        c00, c01, c10, c11 = entry(0, 2), entry(0, 3), entry(1, 2), entry(1, 3)
        det_c = qsub(qmul(c00, c11), qmul(c01, c10))
        frob2 = Q0
        for val in (c00, c01, c10, c11):
            frob2 = qadd(frob2, qmul(val, qconj(val)))
        sq = form_wedge(h, h)
        assert form_wedge(sq, cross).get(vol, Q0) == qmul(qi(2), qsub(qmul(tr_a, tr_b), frob2))
        for k, zeta in enumerate(UNITS):
            term = qmul(zeta, qconj(det_c))
            assert form_wedge(sq, form_weil(0, k)).get(vol, Q0) == qmul(qi(4), qadd(term, qconj(term)))
            # Exact sum-of-two-squares certificate for ||C||_F^2 - 2 Re(conj(zeta) det C) >= 0:
            x_diff = qsub(c00, qmul(zeta, qconj(c11)))
            y_sum = qadd(c01, qmul(zeta, qconj(c10)))
            lhs_sos = qadd(qmul(x_diff, qconj(x_diff)), qmul(y_sum, qconj(y_sum)))
            proj = qmul(qconj(zeta), det_c)
            rhs_diff = qsub(frob2, qadd(proj, qconj(proj)))
            assert lhs_sos == rhs_diff

    # SCALED.md cubic equality-cone test:
    # 10D real linear space where tr(A) = tr(B) = 0 and C = [[p, q], [-zeta*conj(q), zeta*conj(p)]]
    cubic_checks = 0
    for k, zeta in enumerate(UNITS):
        eq_basis: list[Form] = []
        # 3 traceless Hermitian generators for A (indices 0,1)
        eq_basis.append({(0, 4): Q1, (1, 5): Q_NEG1})
        eq_basis.append({(0, 5): Q1, (1, 4): Q1})
        eq_basis.append({(0, 5): QI, (1, 4): Q_NEGI})
        # 3 traceless Hermitian generators for B (indices 2,3)
        eq_basis.append({(2, 6): Q1, (3, 7): Q_NEG1})
        eq_basis.append({(2, 7): Q1, (3, 6): Q1})
        eq_basis.append({(2, 7): QI, (3, 6): Q_NEGI})
        # 4 real generators for C = [[p, q], [-zeta*conj(q), zeta*conj(p)]]
        for (p_val, q_val) in ((Q1, Q0), (QI, Q0), (Q0, Q1), (Q0, QI)):
            c00_v = p_val
            c01_v = q_val
            c10_v = qneg(qmul(zeta, qconj(q_val)))
            c11_v = qmul(zeta, qconj(p_val))
            form_c: Form = {}
            for r_i, c_j, val in (
                (0, 2, c00_v),
                (0, 3, c01_v),
                (1, 2, c10_v),
                (1, 3, c11_v),
            ):
                if val != Q0:
                    form_c[(r_i, 4 + c_j)] = val
                    form_c[(c_j, 4 + r_i)] = qconj(val)
            eq_basis.append(form_c)
        assert len(eq_basis) == 10
        # All C(10 + 3 - 1, 3) = 220 polarized cubic triples vanish against theta:
        triples = 0
        for i1 in range(10):
            for i2 in range(i1, 10):
                f12 = form_wedge(eq_basis[i1], eq_basis[i2])
                for i3 in range(i2, 10):
                    f123_th = form_wedge(form_wedge(f12, eq_basis[i3]), th)
                    assert f123_th.get(vol, Q0) == Q0
                    triples += 1
        assert triples == 220
        cubic_checks += triples

    # Centered ch_3 * theta integral: [e^{-(a/r) theta} (r + a theta + W_k)]_3 * theta
    # = (r * (-a/r)^3 / 6 + a * (-a/r)^2 / 2) * integral(theta^4)
    # = (-1/6 + 1/2) * (a^3 / r^2) * 24 = 8 * a^3 / r^2.
    def centered_ch3_theta(rank_val: int, c1_val: int) -> Fraction:
        rf = Fraction(rank_val)
        af = Fraction(c1_val)
        coeff_deg3 = rf * (-af / rf) ** 3 * Fraction(1, 6) + af * (-af / rf) ** 2 * Fraction(1, 2)
        return coeff_deg3 * 24

    r16_b0_cubic = centered_ch3_theta(16, 4)
    assert r16_b0_cubic == Fraction(2, 1)

    return {
        "quadratic_hermitian_polarizations": len(quad_tests),
        "cubic_equality_cone_dim": 10,
        "cubic_polarized_vanishings_per_phase": 220,
        "cubic_polarized_vanishings_total": cubic_checks,
        "r16_borderline_b0_4_centered_ch3_theta": frac_str(r16_b0_cubic),
    }


# ---------------------------------------------------------------------------
# 2. SU(4,4) Invariance Hyperplane (a*b + c*d == 0) & Unequal-Rank Exhaustion
# ---------------------------------------------------------------------------

def verify_su44_curvature_window(
    rank_r: int = 80,
    total_half: int | None = None,
    first_half: int | None = None,
) -> dict[str, object]:
    """Exhaust all unequal-rank positive-rank completions of:
        r*t + s*u = total_half,
        a*t + c*u = first_half,
        b*r + d*s = first_half,
        a*b + c*d = 0,
        r, s, t, u >= 4,
        r <= a^2, s <= c^2  (X-side Hermitian-Einstein curvature cone, |W|=1),
        a > 0, c > 0, b > 0, d < 0  (normal form after symmetry reduction).
    For R=80 (CURVATURE.md): total_half = 12800, first_half = 320 -> 0 completions.
    """
    _check_int(rank_r, "rank_r")
    if rank_r < 4:
        raise ValueError("rank_r must be >= 4")
    if total_half is None:
        total_half = 2 * rank_r * rank_r
    else:
        _check_int(total_half, "total_half")
        if total_half <= 0:
            raise ValueError("total_half must be a positive integer")
    if first_half is None:
        first_half = 4 * rank_r
    else:
        _check_int(first_half, "first_half")
        if first_half <= 0:
            raise ValueError("first_half must be a positive integer")

    splits = 0
    eligible = 0
    completions: list[dict[str, int]] = []
    for t in range(4, first_half + 1):
        for a in range(1, first_half // t + 1):
            rest = first_half - a * t
            for u in range(4, rest + 1):
                if rest % u != 0:
                    continue
                c = rest // u
                splits += 1
                if a * a * t + c * c * u < total_half:
                    continue
                for r in range(4, min(a * a, total_half // t) + 1):
                    rem = total_half - r * t
                    if rem % u != 0:
                        continue
                    s = rem // u
                    if not (4 <= s <= c * c):
                        continue
                    eligible += 1
                    denom = c * r - a * s
                    if denom <= 0:
                        continue
                    if (c * first_half) % denom == 0 and (a * first_half) % denom == 0:
                        b = (c * first_half) // denom
                        d = -(a * first_half) // denom
                        if b * r + d * s == first_half and a * b + c * d == 0:
                            if t <= b * b and u <= d * d:
                                completions.append(
                                    {"r": r, "s": s, "t": t, "u": u, "a": a, "c": c, "b": b, "d": d}
                                )
    return {
        "base_rank": rank_r,
        "total_half": total_half,
        "first_half": first_half,
        "positive_first_moment_splits": splits,
        "x_cone_rank_feasible_tuples": eligible,
        "integral_semistable_completions": len(completions),
        "completions": completions,
    }


def verify_four_corner_witness(
    label: str,
    r: int,
    a_even: int,
    a_odd: int,
    b_even: int,
    b_odd: int,
) -> dict[str, object]:
    """Verify SU(4,4) invariance (a*b + c*d == 0), total Chern character,
    Bogomolov discriminant 24*c^2, and HE curvature cones for a 4-corner family.
    """
    _check_int(r, "r")
    if r <= 0:
        raise ValueError("Rank r must be positive")
    _check_int(a_even, "a_even")
    _check_int(a_odd, "a_odd")
    _check_int(b_even, "b_even")
    _check_int(b_odd, "b_odd")
    su44_cross = a_even * b_even + a_odd * b_odd
    total_rank = 4 * r * r
    theta_x_coeff = 2 * r * (a_even + a_odd)
    theta_y_coeff = 2 * r * (b_even + b_odd)
    # Exact check: sum_{i=0..3} (r + a_i theta_X + W_i^X)(r + b_i theta_Y + W_{tau-i}^Y)
    # = 4 r^2 + 2r(a_0+a_1) theta_X + 2r(b_0+b_1) theta_Y + 2(a_0 b_0 + a_1 b_1) theta_X theta_Y
    #   + 2 Re(i^tau Omega_X Omega_Y)
    # (linear Weil terms cancel because W_0 + W_2 = 0 and W_1 + W_3 = 0).
    weil_linear_x_even = form_add(form_weil(0, 0), form_weil(0, 2))
    weil_linear_x_odd = form_add(form_weil(0, 1), form_weil(0, 3))
    assert not weil_linear_x_even and not weil_linear_x_odd

    factors = {
        "A_even": check_he_curvature_cone(r, a_even, 1, 0),
        "A_odd": check_he_curvature_cone(r, a_odd, 1, 0),
        "B_even": check_he_curvature_cone(r, b_even, 1, 0),
        "B_odd": check_he_curvature_cone(r, b_odd, 1, 0),
    }
    all_pass_cone = all(bool(f["passes_he_cone"]) for f in factors.values())
    any_equality = any(bool(f["hits_equality"]) for f in factors.values())
    # Bogomolov discriminant paired with theta^2 on each fourfold: integral((c_1^2 - 2r ch_2) theta^2) = 24 c^2
    bogomolov = {
        "A_even": 24 * a_even * a_even,
        "A_odd": 24 * a_odd * a_odd,
        "B_even": 24 * b_even * b_even,
        "B_odd": 24 * b_odd * b_odd,
    }
    return {
        "label": label,
        "r": r,
        "a": [a_even, a_odd],
        "b": [b_even, b_odd],
        "squares": [a_even * a_even, a_odd * a_odd, b_even * b_even, b_odd * b_odd],
        "su44_hyperplane_residual": su44_cross,
        "su44_invariant": su44_cross == 0 and theta_x_coeff == theta_y_coeff,
        "total_rank": total_rank,
        "theta_coeff": theta_x_coeff,
        "theta_symmetric": theta_x_coeff == theta_y_coeff,
        "weil_linear_terms_vanish": True,
        "bogomolov_disc_theta2": bogomolov,
        "factors": factors,
        "all_pass_he_cone": all_pass_cone,
        "any_hits_he_equality": any_equality,
    }


# ---------------------------------------------------------------------------
# 3. K_{2,2} Atiyah Cut / Tensor-Rank Bound (sum p_i q_i >= 8 d) & Trace Check
# ---------------------------------------------------------------------------

MIXED_EDGES: tuple[tuple[int, int], ...] = (
    (0, 10), (0, 11), (1, 10), (1, 11),
    (2, 8), (2, 9), (3, 8), (3, 9),
)
BLOCK_DIAG_EDGES: tuple[tuple[int, int], ...] = (
    (0, 2), (0, 3), (1, 2), (1, 3),
    (8, 10), (8, 11), (9, 10), (9, 11),
)
K22_EDGES: tuple[tuple[int, int], ...] = ((0, 1), (0, 3), (2, 1), (2, 3))


def variation_eightfold(form: Form, period: dict[tuple[int, int], Qi]) -> Form:
    """Apply the first-order polarized Weil-disk period derivative delta to an eightfold form.
    Each tangent basis edge (i, j) pairs holomorphic generators i and j (one z-type, one w-type):
        u_i -> c * v_j  (i.e. i -> j + 4),
        u_j -> c * v_i  (i.e. j -> i + 4),
    preserving theta_X + theta_Y identically (and preserving theta_X, theta_Y, W_k^X, W_k^Y
    when (i, j) is in BLOCK_DIAG_EDGES).
    """
    subs: dict[int, list[tuple[int, Qi]]] = {}
    for (i_gen, j_gen), coeff in period.items():
        if coeff == Q0:
            continue
        subs.setdefault(i_gen, []).append((j_gen + 4, coeff))
        subs.setdefault(j_gen, []).append((i_gen + 4, coeff))

    out: Form = {}
    for key, val in form.items():
        for idx, gen in enumerate(key):
            reps = subs.get(gen)
            if not reps:
                continue
            rem = key[:idx] + key[idx + 1 :]
            for target_gen, coeff in reps:
                if target_gen in rem:
                    continue
                merged = wedge_sign_merge((target_gen,), rem)
                if merged is None:
                    continue
                sgn_m, new_key = merged
                sgn = sgn_m * (-1 if (idx & 1) else 1)
                term = qmul(val, coeff)
                if sgn < 0:
                    term = qneg(term)
                nv = qadd(out.get(new_key, Q0), term)
                if nv == Q0:
                    out.pop(new_key, None)
                else:
                    out[new_key] = nv
    return out


def flatten_xy_rank(form: Form) -> int:
    """Exact rank_{X|Y} separating X legs (0..7) from Y legs (8..15) over Q(i)."""
    cols: dict[tuple[int, ...], dict[tuple[int, ...], Qi]] = {}
    for key, val in form.items():
        if val == Q0:
            continue
        x_part = tuple(g for g in key if g < 8)
        y_part = tuple(g for g in key if g >= 8)
        cols.setdefault(y_part, {})[x_part] = val
    return rank_sparse_cols_qi(list(cols.values()))


def odd_xy_part(form: Form) -> Form:
    """Keep components with odd leg count on X and odd leg count on Y."""
    out: Form = {}
    for key, val in form.items():
        nx = sum(1 for g in key if g < 8)
        ny = len(key) - nx
        if (nx & 1) and (ny & 1):
            out[key] = val
    return out


def verify_k22_atiyah_cut_bounds(
    r: int = 80,
    a_pair: tuple[int, int] = (6, -2),
    b_pair: tuple[int, int] = (1, 3),
) -> dict[str, object]:
    """Verify K_{2,2} Atiyah cut rank bounds (single-corner = 2d, adjacent-pair = 4d,
    sum_{e in K_{2,2}} p_e q_e >= 8d), exact 4-corner trace cancellation, and
    edge-balance F_{ij} = (Z_i - Z_j)/2 + (Z_1 + Z_3)/4 over Q(i).
    """
    _check_int(r, "r")
    if r <= 0:
        raise ValueError("Rank r must be positive")
    if len(a_pair) != 2 or len(b_pair) != 2:
        raise ValueError("a_pair and b_pair must each have length 2")
    for idx, val in enumerate(a_pair):
        _check_int(val, f"a_pair[{idx}]")
        if val == 0:
            raise ValueError("a_pair entries must be nonzero for K_{2,2} injectivity (CONNECTED.md requires c != 0)")
    for idx, val in enumerate(b_pair):
        _check_int(val, f"b_pair[{idx}]")
        if val == 0:
            raise ValueError("b_pair entries must be nonzero for K_{2,2} injectivity (CONNECTED.md requires c != 0)")
    th_x = form_theta(0)
    th_y = form_theta(8)
    th_total = form_add(th_x, th_y)

    # Confirm polarization invariance delta(theta_X + theta_Y) == 0 for every mixed direction:
    for edge in MIXED_EDGES:
        assert not variation_eightfold(th_total, {edge: Q1})

    period_cases: list[tuple[str, int, list[dict[tuple[int, int], Qi]], tuple[int, int]]] = [
        ("rank1_coordinate_basis_all_8", 1, [{e: Q1} for e in MIXED_EDGES], (3, 3)),
        ("rank2_coupled_blocks", 2, [{MIXED_EDGES[0]: Q1, MIXED_EDGES[4]: QI}], (5, 6)),
        (
            "rank4_dense_mixed",
            4,
            [{e: qi(j + 1, j * j - 3) for j, e in enumerate(MIXED_EDGES)}],
            (9, 6),
        ),
    ]

    results_by_tau: dict[str, list[dict[str, object]]] = {}
    for tau in (0, 1):
        # Build full 4-corner Chern characters C_i = A_i boxtimes B_i
        # ch(A_i) = r + a_i theta_X + W_i^X, ch(B_i) = r + b_i theta_Y + W_{tau-i}^Y
        corners: list[Form] = []
        for i in PHASES:
            ai = a_pair[i % 2]
            bi = b_pair[i % 2]
            ch_a = form_add({(): qi(r)}, form_scale(th_x, qi(ai)), form_weil(0, i))
            ch_b = form_add({(): qi(r)}, form_scale(th_y, qi(bi)), form_weil(8, (tau - i) % 4))
            corners.append(form_wedge(ch_a, ch_b))

        tau_rows: list[dict[str, object]] = []
        for case_name, d_expected, periods, r2_control_pq in period_cases:
            for per in periods:
                d_form = variation_eightfold(th_x, per)
                assert form_add(d_form, variation_eightfold(th_y, per)) == {}
                d_rank = flatten_xy_rank(d_form)
                assert d_rank == d_expected

                moments = [odd_xy_part(variation_eightfold(c, per)) for c in corners]
                # Exact 4-corner trace cancellation: sum_{i=0..3} M_i == 0
                assert form_add(*moments) == {}

                # Single-corner ranks == 2*d
                single_ranks = [flatten_xy_rank(m) for m in moments]
                assert single_ranks == [2 * d_expected] * 4

                # Adjacent-pair cut ranks == 4*d (including disjoint cuts {0,1} and {0,3})
                adj_ranks = {
                    f"{i}-{j}": flatten_xy_rank(form_add(moments[i], moments[j]))
                    for i, j in K22_EDGES
                }
                assert all(rk == 4 * d_expected for rk in adj_ranks.values())

                # Disjoint cuts S_1={0,1} (crosses (0,3),(2,1)) & S_2={0,3} (crosses (0,1),(2,3)):
                min_sum_pq = adj_ranks["0-1"] + adj_ranks["0-3"]
                assert min_sum_pq == 8 * d_expected

                # Check edge-balance F_{ij} = (M_i - M_j)/2 + (M_1 + M_3)/4:
                half = qi(Fraction(1, 2))
                quarter = qi(Fraction(1, 4))
                m13_q = form_scale(form_add(moments[1], moments[3]), quarter)
                flows: dict[tuple[int, int], Form] = {}
                for i_even in (0, 2):
                    for j_odd in (1, 3):
                        flows[(i_even, j_odd)] = form_add(
                            form_scale(form_add(moments[i_even], form_scale(moments[j_odd], Q_NEG1)), half),
                            m13_q,
                        )
                # Row sums == M_i (i even), col sums == -M_j (j odd):
                for i_even in (0, 2):
                    rsum = form_add(flows[(i_even, 1)], flows[(i_even, 3)])
                    assert rsum == moments[i_even]
                for j_odd in (1, 3):
                    csum = form_add(flows[(0, j_odd)], flows[(2, j_odd)])
                    assert csum == form_scale(moments[j_odd], Q_NEG1)

            tau_rows.append(
                {
                    "case": case_name,
                    "d": d_expected,
                    "inputs_tested": len(periods),
                    "single_corner_rank": 2 * d_expected,
                    "adjacent_pair_rank": 4 * d_expected,
                    "min_sum_pq_bound": 8 * d_expected,
                    "r2_control_pq_per_edge": list(r2_control_pq),
                    "r2_control_sum_pq": 4 * r2_control_pq[0] * r2_control_pq[1],
                    "r2_control_exceeds_bound": 4 * r2_control_pq[0] * r2_control_pq[1] >= 8 * d_expected,
                    "four_corner_sum_zero": True,
                    "edge_balance_verified": True,
                }
            )
        results_by_tau[f"tau_{tau}"] = tau_rows

    return {
        "r": r,
        "a": list(a_pair),
        "b": list(b_pair),
        "k22_edges": [list(e) for e in K22_EDGES],
        "disjoint_cuts": [[0, 1], [0, 3]],
        "results": results_by_tau,
    }


def check_k22_cut_inequality(
    d: int,
    edge_pq: dict[tuple[int, int], tuple[int, int]],
) -> dict[str, object]:
    """Check whether proposed edge tensor ranks (p_e, q_e) satisfy all K_{2,2} Atiyah cut bounds."""
    _check_int(d, "d")
    if d < 0:
        raise ValueError("Period rank d must be non-negative")
    required_edges = set(K22_EDGES)
    if set(edge_pq.keys()) != required_edges:
        raise ValueError(f"edge_pq must specify exactly the 4 K_2,2 edges {K22_EDGES}")
    edge_prod: dict[tuple[int, int], int] = {}
    for e, (p, q) in edge_pq.items():
        _check_int(p, "p")
        _check_int(q, "q")
        if p < 0 or q < 0:
            raise ValueError("Tensor ranks p, q must be non-negative")
        edge_prod[e] = p * q

    cut_checks = {
        "v0": (edge_prod[(0, 1)] + edge_prod[(0, 3)], 2 * d),
        "v1": (edge_prod[(0, 1)] + edge_prod[(2, 1)], 2 * d),
        "v2": (edge_prod[(2, 1)] + edge_prod[(2, 3)], 2 * d),
        "v3": (edge_prod[(0, 3)] + edge_prod[(2, 3)], 2 * d),
        "cut_01": (edge_prod[(0, 3)] + edge_prod[(2, 1)], 4 * d),
        "cut_03": (edge_prod[(0, 1)] + edge_prod[(2, 3)], 4 * d),
    }
    total_pq = sum(edge_prod.values())
    all_cuts_pass = all(lhs >= rhs for lhs, rhs in cut_checks.values()) and total_pq >= 8 * d
    return {
        "d": d,
        "total_pq": total_pq,
        "required_min_total_pq": 8 * d,
        "cuts": {k: {"supply": lhs, "demand": rhs, "ok": lhs >= rhs} for k, (lhs, rhs) in cut_checks.items()},
        "passes_all_k22_cuts": all_cuts_pass,
    }


# ---------------------------------------------------------------------------
# 4. EIGHT.md: 8/16 Moving Directions, Simple Quotient G, and Period Models
# ---------------------------------------------------------------------------

def _chern_mul_8fold(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    """Multiply truncated 8-fold characters in basis [1, Theta, Theta^2/2!, ..., Theta^8/8!, T_tau]
    with Theta * T_tau = 0 and T_tau^2 = 128 * (Theta^8 / 8!)."""
    out = [
        sum(math.comb(j, k) * a[k] * b[j - k] for k in range(j + 1))
        for j in range(9)
    ]
    out[8] += 128 * a[9] * b[9]
    out.append(a[0] * b[9] + a[9] * b[0])
    return out


def _line_char_8fold(n: Fraction) -> list[Fraction]:
    return [n ** j for j in range(9)] + [Fraction(0)]


def _dual_char_8fold(a: list[Fraction]) -> list[Fraction]:
    return [((-1) ** j) * a[j] for j in range(9)] + [a[9]]


def verify_eight_moving_directions() -> dict[str, object]:
    """Verify EIGHT.md exact arithmetic and 8/16 vs 4/16 vs 0/16 moving directions over Q(i)."""
    # 1. Level-5 Gaussian unit rigidity: u in {1, i, -1, -i}, u == 1 mod 5 => u == 1.
    level5_units = [u for u in UNITS if (u[0] - 1) % 5 == 0 and u[1] % 5 == 0]
    assert level5_units == [Q1]

    # 2. K^0 operator ([2]^* - 64)([2]^* - 256) kills degrees 3,4 and scales deg 2 by 11520.
    k0_evals = {j: (4 ** j - 64) * (4 ** j - 256) for j in (2, 3, 4)}
    assert k0_evals == {2: 11520, 3: 0, 4: 0}

    # 3. Simple quotient G: 0 -> L^{-N} -> U -> G -> 0, ch(U) = D + 2 m^2 T_tau
    # Exact polynomial grid check for chi(End G) = 512 m^4 - 2 D N^8 and slice diffs.
    # (Degree at most 2 in D, 4 in m, 8 in N -> grid of sizes 3 x 5 x 9 determines polynomial uniquely!)
    u21_pow8 = Q1
    for _ in range(8):
        u21_pow8 = qmul(u21_pow8, qi(2, 1))
    assert u21_pow8 == qi(-527, -336)  # (2 + i)^8 = -527 - 336i

    grid_count = 0
    for d_val, m_val, n_val in product(range(9, 12), range(5), range(9)):
        u_char = [Fraction(d_val)] + [Fraction(0)] * 8 + [Fraction(2 * m_val * m_val)]
        g_char = [x - y for x, y in zip(u_char, _line_char_8fold(Fraction(-n_val)))]
        assert g_char[0] == d_val - 1 and g_char[1] == n_val
        chi_end_g = _chern_mul_8fold(g_char, _dual_char_8fold(g_char))[8]
        assert chi_end_g == Fraction(512 * m_val ** 4 - 2 * d_val * n_val ** 8)
        # Centered twist by L^{-N/(D-1)} removes c_1 while preserving primitive term and chi(End G):
        centred = _chern_mul_8fold(g_char, _line_char_8fold(Fraction(-n_val, d_val - 1)))
        assert centred[1] == 0 and centred[9] == 2 * m_val * m_val
        assert _chern_mul_8fold(centred, _dual_char_8fold(centred)) == _chern_mul_8fold(g_char, _dual_char_8fold(g_char))
        # Slice differences in diagonal coordinates:
        # Delta(T_0) = 2 m^2 * 16 * (625 - Re((2+i)^8)) = 2 m^2 * 16 * 1152 = 36864 m^2
        # Delta(T_1) = 2 m^2 * 16 * Im((2+i)^8)         = 2 m^2 * 16 * (-336) = -10752 m^2
        assert g_char[9] * 16 * (625 - u21_pow8[0]) == 36864 * m_val * m_val
        assert g_char[9] * 16 * u21_pow8[1] == -10752 * m_val * m_val
        grid_count += 1
    assert grid_count == 135

    # 4. Exact 16-dimensional polarized Weil disk tangent space and first-order
    # Atiyah obstruction rank over Q(i) for the 4-corner bundle U (and quotient G):
    # Parameterize the 16-dim polarized Weil disk tangent matrix M in M_4(C):
    #   Block-diagonal X (4 dims): M_X in M_2(C) symmetric? No: on E_i^4, the polarized
    #   Weil disk has dim 4 (free 2x2 complex matrix pairing z_0,z_1 with w_0,w_1).
    #   On E_i^8 = E_i^4_X x E_i^4_Y, the polarized Weil disk has dim 16 = 4 x 4 complex
    #   matrix B = [[B_XX, B_XY], [B_YX, B_YY]] with 2x2 blocks:
    #     - B_XX (4 complex params): X-only block-diagonal variation
    #     - B_YY (4 complex params): Y-only block-diagonal variation
    #     - B_XY (4 complex params) & B_YX (4 complex params): 8 mixed cross-factor params.
    # For the 4-corner bundle U = sum_k A_k boxtimes B_k with ch(A_k) = r + m W_k^X,
    # ch(B_k) = r + m W_{tau-k}^Y (m != 0), compute the exact linear map from the 16
    # basis directions of the Weil disk to the odd-by-odd Atiyah obstruction delta(ch(C_0)):
    # - Block-diagonal directions (4 in X + 4 in Y) act purely inside X or purely inside Y
    #   and preserve W_k^X (since W_k^X stays Hodge on the 4-dim Weil disk of X!), hence
    #   produce ZERO odd|odd mixed Atiyah obstruction!
    # - Mixed directions (8 parameters in MIXED_EDGES) produce 8 linearly independent
    #   odd|odd obstruction tensors at corner C_0 (rank == 8 over Q(i))!
    th_x = form_theta(0)
    th_y = form_theta(8)
    # Build corner C_0 = (r + m W_0^X) boxtimes (r + m W_0^Y) with r=1, m=1:
    c0_u = form_wedge(
        form_add({(): Q1}, form_weil(0, 0)),
        form_add({(): Q1}, form_weil(8, 0)),
    )
    ob_cols: list[dict[object, Qi]] = []
    block_zero_count = 0
    for edge in BLOCK_DIAG_EDGES:
        # Verify polarization and Weil form preservation on the 8-dim block-diagonal disk:
        assert not variation_eightfold(th_x, {edge: Q1})
        assert not variation_eightfold(th_y, {edge: Q1})
        for k in PHASES:
            assert not variation_eightfold(form_weil(0, k), {edge: Q1})
            assert not variation_eightfold(form_weil(8, k), {edge: Q1})
        dv = variation_eightfold(c0_u, {edge: Q1})
        assert not dv  # Pure block-diagonal variations annihilate C_0 identically!
        block_zero_count += 1
        ob_cols.append({})

    for e in MIXED_EDGES:
        dv_mixed = odd_xy_part(variation_eightfold(c0_u, {e: Q1}))
        assert bool(dv_mixed)
        ob_cols.append(dict(dv_mixed))

    assert len(ob_cols) == 16
    ob_rank = rank_sparse_cols_qi(ob_cols)
    moving_dim = 16 - ob_rank
    assert block_zero_count == 8
    assert ob_rank == 8
    assert moving_dim == 8

    # Also verify README.md's rotation (4/16 moving) and diagonal (0/16 moving) models
    # via exact Q(i) linear equations M^T B = B^T M on the 16-dim symmetric-Weil matrix space:
    # A 4x4 complex matrix M (16 vars) satisfies:
    #   - Rotation model: diagonal in each of 4 slots (12 off-diagonal vars = 0 -> 4 free vars)
    #   - Diagonal model: all 16 entries constrained to 0 -> 0 free vars
    # Verify via exact slot-generator equations (D_x, D_y, D_+, D_i) from README.md:
    # On each slot j in {0..3}, a 2x2 symmetric block vs cross-slot matrix M in M_4(C) (16 vars)
    # parameterized by M[p,q] (p in 0..3 for z-slots, q in 0..3 for w-slots):
    #   - D_x, D_y in slot j force M[p,q] = 0 for p != q (12 eqs -> 4 remaining diagonal vars M[j,j])
    #   - D_+ equates the two projections inside slot j (already satisfied on diagonal M[j,j])
    #   - D_i in the diagonal model forces M[j,j] = 0 (4 more eqs -> 0 remaining vars).
    rot_rows: list[list[Qi]] = []
    for p in range(4):
        for q in range(4):
            if p != q:
                row = [Q0] * 16
                row[4 * p + q] = Q1
                rot_rows.append(row)
    rk_rot, null_rot = rref_and_nullspace_qi(rot_rows)
    assert rk_rot == 12 and len(null_rot) == 4

    diag_rows = list(rot_rows)
    for j in range(4):
        row = [Q0] * 16
        row[4 * j + j] = QI
        diag_rows.append(row)
    rk_diag, null_diag = rref_and_nullspace_qi(diag_rows)
    assert rk_diag == 16 and len(null_diag) == 0

    return {
        "level5_gaussian_units": [[u[0], u[1]] for u in level5_units],
        "k0_operator_evaluations": {str(k): v for k, v in k0_evals.items()},
        "quotient_grid_points_verified": grid_count,
        "slice_diff_tau0_per_m2": "36864",
        "slice_diff_tau1_per_m2": "-10752",
        "weil_disk_total_dim": 16,
        "eight_md_ob_rank": ob_rank,
        "eight_md_moving_dim": moving_dim,
        "rotation_model_moving_dim": len(null_rot),
        "diagonal_model_moving_dim": len(null_diag),
    }


# ---------------------------------------------------------------------------
# 5. Deterministic Polytope & Certificate Bundle for Visualizer
# ---------------------------------------------------------------------------

def build_full_certificate() -> dict[str, object]:
    he_identities = verify_hermitian_einstein_identities()
    su44_r80_scan = verify_su44_curvature_window(rank_r=80)
    assert su44_r80_scan["integral_semistable_completions"] == 0

    w_r80 = verify_four_corner_witness("R2_CURVATURE_r80_split", 80, 6, -2, 1, 3)
    assert w_r80["su44_invariant"] is True
    assert w_r80["all_pass_he_cone"] is False

    w_r16 = verify_four_corner_witness("R2_SCALED_r16_borderline", 16, 24, -8, 4, 12)
    assert w_r16["su44_invariant"] is True
    assert w_r16["all_pass_he_cone"] is True
    assert w_r16["any_hits_he_equality"] is True

    # Strict interior probe on the SU(4,4) hyperplane (a_even*b_even + a_odd*b_odd = 0,
    # a_even+a_odd == b_even+b_odd, all squares strictly > r):
    # Take r=16, a=(30, -10), b=(5, 15): 30*5 + (-10)*15 = 0, 30-10 = 20 = 5+15,
    # squares = [900, 100, 25, 225] > 16! (Note total character is 1024 + 640 Theta + 2 Re(...),
    # i.e. strictly scaled past the equality boundary b_0=4!)
    w_r16_strict = verify_four_corner_witness("R2_SCALED_r16_strict_interior_probe", 16, 30, -10, 5, 15)
    assert w_r16_strict["su44_invariant"] is True
    assert w_r16_strict["all_pass_he_cone"] is True
    assert w_r16_strict["any_hits_he_equality"] is False

    k22_r80 = verify_k22_atiyah_cut_bounds(r=80, a_pair=(6, -2), b_pair=(1, 3))
    k22_r16 = verify_k22_atiyah_cut_bounds(r=16, a_pair=(24, -8), b_pair=(4, 12))
    eight_md = verify_eight_moving_directions()

    # Negative K_{2,2} cut controls (must FAIL):
    neg_d1_11 = check_k22_cut_inequality(1, {e: (1, 1) for e in K22_EDGES})
    assert neg_d1_11["passes_all_k22_cuts"] is False  # sum=4 < 8
    neg_d4_22 = check_k22_cut_inequality(4, {e: (2, 2) for e in K22_EDGES})
    assert neg_d4_22["passes_all_k22_cuts"] is False  # sum=16 < 32
    pos_d1_33 = check_k22_cut_inequality(1, {e: (3, 3) for e in K22_EDGES})
    assert pos_d1_33["passes_all_k22_cuts"] is True   # sum=36 >= 8
    pos_d4_96 = check_k22_cut_inequality(4, {e: (9, 6) for e in K22_EDGES})
    assert pos_d4_96["passes_all_k22_cuts"] is True   # sum=216 >= 32

    # Exact rational sample curve of the curvature cone boundary r = a^2 / |W| (at |W|=1)
    # and the SU(4,4) slice family a_even = 3*k, a_odd = -k, b_even = k/2, b_odd = 3*k/2
    # (for even k = 2m: a=(6m, -2m), b=(m, 3m), giving a*b + c*d = 6m^2 - 6m^2 = 0,
    #  a+c = 4m = b+d, minimum square = m^2).
    family_ray: list[dict[str, object]] = []
    for m in range(1, 11):
        a0, a1, b0, b1 = 6 * m, -2 * m, m, 3 * m
        min_sq = m * m
        family_ray.append(
            {
                "m": m,
                "a": [a0, a1],
                "b": [b0, b1],
                "min_c1_sq": min_sq,
                "r80_margin": frac_str(Fraction(min_sq - 80)),
                "r16_margin": frac_str(Fraction(min_sq - 16)),
                "r80_passes": min_sq >= 80,
                "r16_passes": min_sq >= 16,
                "r16_equality": min_sq == 16,
                "r80_min_slope": frac_str(Fraction(m, 80)),
                "r16_min_slope": frac_str(Fraction(m, 16)),
                "r80_min_curvature_ratio": frac_str(Fraction(min_sq, 80)),
                "r16_min_curvature_ratio": frac_str(Fraction(min_sq, 16)),
                "r16_centered_ch3_theta_at_b0": frac_str(Fraction(8 * b0 ** 3, 16 * 16)),
            }
        )

    payload: dict[str, object] = {
        "schema": "w8-k22-curvature-window-certificate/v1",
        "exact_arithmetic": "Q_and_Q_i_stdlib_zero_float",
        "upstream_r2_anchor": "PhantasticUniverse/formal-research@b3987202e09864288c8dae320e8f47bd3c8420dc",
        "hermitian_einstein_identities": he_identities,
        "su44_r80_unequal_rank_scan": su44_r80_scan,
        "witnesses": [w_r80, w_r16, w_r16_strict],
        "su44_ray_m1_to_m10": family_ray,
        "k22_cut_bounds_r80": k22_r80,
        "k22_cut_bounds_r16": k22_r16,
        "k22_cut_controls": {
            "d1_pq_1_1_rejected": neg_d1_11,
            "d4_pq_2_2_rejected": neg_d4_22,
            "d1_pq_3_3_accepted": pos_d1_33,
            "d4_pq_9_6_accepted": pos_d4_96,
        },
        "eight_moving_directions": eight_md,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Split Weil K_{2,2} curvature & rank window in exact Q / Q(i).")
    parser.add_argument("--json-out", type=pathlib.Path, default=None, help="Optional path to write deterministic JSON certificate.")
    args = parser.parse_args(argv)

    cert = build_full_certificate()
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(cert, indent=2, sort_keys=False) + "\n", encoding="utf-8", newline="\n")

    he = cert["hermitian_einstein_identities"]
    scan = cert["su44_r80_unequal_rank_scan"]
    em = cert["eight_moving_directions"]
    print(f"[PASS] Hermitian-Einstein cone: {he['quadratic_hermitian_polarizations']} quadratic + {he['cubic_polarized_vanishings_total']} cubic polarizations over Q(i); r=16 b_0=4 centered ch_3*theta = {he['r16_borderline_b0_4_centered_ch3_theta']} != 0")
    print(f"[PASS] SU(4,4) hyperplane + unequal-rank scan (r=80): {scan['positive_first_moment_splits']} splits, {scan['x_cone_rank_feasible_tuples']} rank-feasible tuples, {scan['integral_semistable_completions']} semistable integral completions")
    print("[PASS] K_{2,2} Atiyah cut & trace cancellation (r=80 & r=16, tau=0,1): single-corner=2d, adjacent-pair=4d, sum(p_e q_e) >= 8d verified for d in {1,2,4}; sum Z_i == 0")
    print(f"[PASS] EIGHT.md moving directions over Q(i): {em['eight_md_moving_dim']}/{em['weil_disk_total_dim']} (quotient G), vs {em['rotation_model_moving_dim']}/16 (rotation) and {em['diagonal_model_moving_dim']}/16 (diagonal); chi(End G) verified on {em['quotient_grid_points_verified']} grid points")
    print(f"[PASS] Certificate SHA-256: {cert['certificate_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
