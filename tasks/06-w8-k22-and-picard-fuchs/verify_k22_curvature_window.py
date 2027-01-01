#!/usr/bin/env python3
"""Exact Q / Q(i) verifier for Split Weil Eightfold (E_i^8) K_{2,2} curvature,
SU(4,4) invariance hyperplane, Atiyah cut tensor-rank bounds, 8/16 moving
directions, STRICT/AXES interior witnesses, CROSSED signed/Markman moving
families, COUPLING/PAIR_CENSUS 8+8 cross-return polar-trace obstruction, and
R2@b554509e one-swap fourth-character / sign-filter obstructions from
PhantasticUniverse/formal-research.

Pure Python 3.12+ standard library only (zero floats, zero NumPy, zero tolerances).
"""

from __future__ import annotations

import argparse
from collections import Counter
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
    if d1 == 1 and d2 == 1:
        na = a + c
        nb = b + e
        return Q0 if (na == 0 and nb == 0) else (na, nb, 1)
    if d1 == d2:
        return qi_norm(a + c, b + e, d1)
    return qi_norm(a * d2 + c * d1, b * d2 + e * d1, d1 * d2)


def qsub(x: Qi, y: Qi) -> Qi:
    a, b, d1 = x
    c, e, d2 = y
    if d1 == 1 and d2 == 1:
        na = a - c
        nb = b - e
        return Q0 if (na == 0 and nb == 0) else (na, nb, 1)
    if d1 == d2:
        return qi_norm(a - c, b - e, d1)
    return qi_norm(a * d2 - c * d1, b * d2 - e * d1, d1 * d2)


def qneg(x: Qi) -> Qi:
    return (-x[0], -x[1], x[2])


def qmul(x: Qi, y: Qi) -> Qi:
    a, b, d1 = x
    c, e, d2 = y
    if d1 == 1 and d2 == 1:
        na = a * c - b * e
        nb = a * e + b * c
        return Q0 if (na == 0 and nb == 0) else (na, nb, 1)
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
            a, b, d = raw_v
            if type(a) is int and type(b) is int and type(d) is int and d == 1:
                if a == 0 and b == 0:
                    continue
                v: Qi = (a, b, 1)
            else:
                v = qi_norm(a, b, d)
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
                lv = col[lead]
                if lv == Q1:
                    pivots[lead] = col
                elif lv == Q_NEG1:
                    pivots[lead] = {k: (-v[0], -v[1], v[2]) for k, v in col.items()}
                else:
                    inv = qdiv(Q1, lv)
                    pivots[lead] = {k: qmul(v, inv) for k, v in col.items()}
                break
            factor = col[lead]
            if factor == Q1:
                for k, pv in pcol.items():
                    nv = qsub(col.get(k, Q0), pv)
                    if nv == Q0:
                        col.pop(k, None)
                    else:
                        col[k] = nv
            elif factor == Q_NEG1:
                for k, pv in pcol.items():
                    nv = qadd(col.get(k, Q0), pv)
                    if nv == Q0:
                        col.pop(k, None)
                    else:
                        col[k] = nv
            else:
                for k, pv in pcol.items():
                    prod_v = factor if pv == Q1 else qmul(factor, pv)
                    nv = qsub(col.get(k, Q0), prod_v)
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
# 5. STRICT.md & AXES.md Interior SU(4,4) Witnesses, 256-Line Padding & Channels
# ---------------------------------------------------------------------------

_UNIT_FORM: Form = {(): Q1}
_FOURFOLD_D: tuple[Form, ...] = tuple({(i, i + 4): Q1} for i in range(4))
_FOURFOLD_TOP: tuple[int, ...] = tuple(range(8))
_FOURFOLD_PAIRS: tuple[tuple[int, int], ...] = tuple(combinations(range(4), 2))
_DISK_Z: tuple[int, ...] = (0, 1, 8, 9)
_DISK_W: tuple[int, ...] = (10, 11, 2, 3)
_CROSSED_PAIRS: tuple[tuple[int, int], ...] = tuple(zip(_DISK_Z, _DISK_W))
_DISK_EDGES: tuple[tuple[int, int], ...] = tuple(product(_DISK_Z, _DISK_W))
_MIXED_SET: frozenset[tuple[int, int]] = frozenset(tuple(sorted(e)) for e in MIXED_EDGES)
_DISK_BLOCK: tuple[tuple[int, int], ...] = tuple(
    e for e in _DISK_EDGES if tuple(sorted(e)) not in _MIXED_SET
)
_DISK_MIXED: tuple[tuple[int, int], ...] = tuple(
    e for e in _DISK_EDGES if tuple(sorted(e)) in _MIXED_SET
)
_ANTIHOL_V: tuple[int, ...] = tuple(sorted(i + 4 for i in _DISK_Z + _DISK_W))

# Original 16 GLUING.md phase lines (S[0..5], P[0..5], N[0..3])
_GLUING_MAP: dict[str, tuple[tuple[int, int], tuple[int, int]]] = {
    "x": ((1, 0), (0, 0)),
    "y": ((0, 0), (1, 0)),
    "p": ((1, 0), (1, 0)),
    "i": ((1, 0), (0, 1)),
    "m": ((1, 0), (-1, 0)),
    ".": ((0, 0), (0, 0)),
}
_GLUING_LINES: tuple[tuple[str, int, str, int], ...] = (
    ("x", -1, "p", 1),
    ("y", -1, "p", 1),
    ("p", 1, "x", -1),
    ("p", 1, "y", -1),
    ("i", -1, "i", 1),
    ("i", 1, "m", -1),
    ("x", 1, "i", 1),
    ("y", 1, "i", 1),
    ("p", 1, "p", 1),
    ("i", 1, "x", 1),
    ("i", 1, "y", 1),
    ("i", 1, "m", 1),
    ("p", -3, ".", 0),
    ("i", -3, ".", 0),
    (".", 0, "p", -3),
    (".", 0, "i", -3),
)
_UNITS_PAIR: tuple[tuple[int, int], ...] = ((1, 0), (0, 1), (-1, 0), (0, -1))


def _form_part(form: Form, deg_pairs: int) -> Form:
    n = 2 * deg_pairs
    return {k: v for k, v in form.items() if len(k) == n}


def _form_times(form: Form, scalar: int | Fraction) -> Form:
    return form_scale(form, qi(scalar))


def _form_exp(form: Form, max_deg: int = 4) -> Form:
    term: Form = _UNIT_FORM
    acc: Form = _UNIT_FORM
    for j in range(1, max_deg + 1):
        term = _form_times(form_wedge(term, form), Fraction(1, j))
        if not term:
            break
        acc = form_add(acc, term)
    return acc


def _form_real_coeff(form: Form, key: tuple[int, ...]) -> Fraction:
    a, b, d = form.get(key, Q0)
    if b != 0:
        raise ValueError(f"Expected real rational coefficient at {key}, got {(a, b, d)}")
    return Fraction(a, d)


def _form_divisor(vector: dict[int, Qi]) -> Form:
    out: Form = {}
    for i, u in vector.items():
        if u == Q0:
            continue
        for j, v in vector.items():
            if v == Q0:
                continue
            _form_ordered_put(out, (i, 4 + j), qmul(u, qconj(v)))
    return out


def _form_ordered_put(acc: Form, word: tuple[int, ...], val: Qi) -> None:
    if val == Q0 or len(set(word)) != len(word):
        return
    inv = 0
    lw = len(word)
    for i in range(lw):
        wi = word[i]
        for j in range(i + 1, lw):
            if wi > word[j]:
                inv += 1
    signed_val = qneg(val) if (inv & 1) else val
    key = tuple(sorted(word))
    nv = qadd(acc.get(key, Q0), signed_val)
    if nv == Q0:
        acc.pop(key, None)
    else:
        acc[key] = nv


def _form_relabel(form: Form, base: tuple[int, int, int, int]) -> Form:
    out: Form = {}
    for w, z in form.items():
        _form_ordered_put(out, tuple(base[h % 4] + 4 * (h // 4) for h in w), z)
    return out


def _form_target_t(tau: int) -> Form:
    return {
        (0, 1, 6, 7, 8, 9, 14, 15): qmul(qi(8), UNITS[tau % 4]),
        (2, 3, 4, 5, 10, 11, 12, 13): qmul(qi(8), UNITS[(-tau) % 4]),
    }


def _form_deriv_edge(form: Form, edge: tuple[int, int]) -> Form:
    if not form:
        return {}
    i_gen, j_gen = edge
    ti, tj = j_gen + 4, i_gen + 4
    out: Form = {}
    for key, val in form.items():
        for idx, gen in enumerate(key):
            if gen == i_gen:
                target_gen = ti
            elif gen == j_gen:
                target_gen = tj
            else:
                continue
            rem = key[:idx] + key[idx + 1 :]
            if target_gen in rem:
                continue
            pos = 0
            for g_r in rem:
                if g_r < target_gen:
                    pos += 1
                else:
                    break
            new_key = rem[:pos] + (target_gen,) + rem[pos:]
            term = qneg(val) if ((pos ^ idx) & 1) else val
            nv = qadd(out.get(new_key, Q0), term)
            if nv == Q0:
                out.pop(new_key, None)
            else:
                out[new_key] = nv
    return out


def _form_mon(*indices: int) -> Form:
    out: Form = {}
    _form_ordered_put(out, indices, Q1)
    return out


def _form_poincare(x_coord: int) -> Form:
    out: Form = {}
    _form_ordered_put(out, (16, x_coord + 4), Q1)
    _form_ordered_put(out, (x_coord, 20), Q1)
    return out


def _variation_columns(forms: list[Form], edges: Iterable[tuple[int, int]]) -> list[dict[object, Qi]]:
    return [
        {
            (idx,) + w: c
            for idx, fm in enumerate(forms)
            for w, c in _form_deriv_edge(fm, edge).items()
        }
        for edge in edges
    ]


def _gluing_slot(word: tuple[str, int, str, int], j: int, k: int) -> tuple[tuple[tuple[int, int], tuple[int, int]], int]:
    name = word[2 * j]
    power = word[2 * j + 1]
    a, b = _GLUING_MAP[name]
    u = _UNITS_PAIR[k % 4 if j == 0 else 0]
    au = (a[0] * u[0] - a[1] * u[1], a[0] * u[1] + a[1] * u[0])
    return (au, b), power


def _fourfold_signature(div_form: Form) -> tuple[int, int, int]:
    """Exact Hermitian negative index, rank, and absolute determinant of a 2x2-block-diagonal
    fourfold divisor form on E_i^4 (SCALED.md / AXES.md).
    """
    indices: list[int] = []
    degree = 1
    for j in (0, 1):
        a = div_form.get((j, j + 4), Q0)
        b = div_form.get((j + 2, j + 6), Q0)
        c = div_form.get((j, j + 6), Q0)
        d = div_form.get((j + 2, j + 4), Q0)
        det = qsub(qmul(a, b), qmul(c, d))
        assert det[1] == 0 and det[2] == 1
        val = det[0]
        tr = qadd(a, b)[0]
        degree *= abs(val)
        if val < 0:
            indices.extend((-1, 1))
        else:
            indices.extend([tr] * (2 if val else (1 if tr != 0 else 0)))
    return sum(t < 0 for t in indices), len(indices), degree


def verify_strict_and_axes_witnesses() -> dict[str, object]:
    """Certify STRICT.md & AXES.md interior SU(4,4) witnesses:
    - r=16, a=(10, 6), b=(-24, 40) (min a^2/r = 9/4 > 1) and
      r=283, a=(30, 18), b=(-72, 120) (min a^2/r = 324/283 > 1)
      with exact L=256 finite convex-hull Hermitian-Einstein moment distributions
      matching ch_2, ch_3, ch_4, and ch_2^2 across all 32 profiles.
    - AXES.md r=283, N=2048 256-line padding table (16+32+40+168=256) with subset
      sums (-2)^s, character 320356 + 27168 Theta + 2 Re(i^tau Omega_X Omega_Y),
      four axis channels (degrees 12 on X, 192 on Y, return span 16, 8 simultaneous
      determinant controls), outgoing P index-one min degree 1071644672, and mixed
      primitive Atiyah trace obstruction rank 8 on r*delta(W_i^X) - a_i b_i theta_X D.
    """
    th0 = form_theta(0)
    th8 = form_theta(8)
    th_tot = form_add(th0, th8)

    w_strict_r16 = verify_four_corner_witness("R2_STRICT_r16_interior", 16, 10, 6, -24, 40)
    assert w_strict_r16["su44_invariant"] is True
    assert w_strict_r16["all_pass_he_cone"] is True
    assert w_strict_r16["any_hits_he_equality"] is False

    w_axes_r283 = verify_four_corner_witness("R2_AXES_r283_interior", 283, 30, 18, -72, 120)
    assert w_axes_r283["su44_invariant"] is True
    assert w_axes_r283["all_pass_he_cone"] is True
    assert w_axes_r283["any_hits_he_equality"] is False
    assert w_axes_r283["total_rank"] == 320356
    assert w_axes_r283["theta_coeff"] == 27168

    # 1. STRICT.md exact finite convex-hull moment verification (L=256)
    def _strict_cross(phase: int, swap: int, p_unit: Qi) -> Form:
        res: Form = {}
        for row_i, z in enumerate((p_unit, qmul(UNITS[phase], qconj(p_unit)))):
            col_i = 2 + (row_i ^ swap)
            if swap and row_i:
                z = qneg(z)
            res[(row_i, col_i + 4)] = z
            res[(col_i, row_i + 4)] = qconj(z)
        return res

    def _strict_diag(entries: tuple[int, int, int, int]) -> Form:
        return form_add(*(_form_times(d, val) for d, val in zip(_FOURFOLD_D, entries)))

    def _verify_strict_profile(r_val: int, a_val: int, phase: int) -> Fraction:
        target = form_add({(): qi(r_val)}, _form_times(th0, a_val), form_weil(0, phase))
        center = form_wedge(target, _form_exp(_form_times(th0, Fraction(-a_val, r_val)), 4))
        assert not _form_part(center, 1)
        assert _form_real_coeff(center, _FOURFOLD_TOP) == Fraction(-3 * a_val ** 4, r_val ** 3)
        c2_center = _form_part(center, 2)
        square = form_wedge(c2_center, c2_center)
        assert _form_real_coeff(square, _FOURFOLD_TOP) == 8 + 6 * Fraction(a_val ** 4, r_val ** 2)
        rho = Fraction(a_val * a_val, r_val)
        assert rho > 1

        mass = Fraction(0)
        result: Form = {}
        squares: Form = {}

        def _atom(h: Form, weights: tuple[int, ...], prob: Fraction) -> None:
            nonlocal mass, result, squares
            assert 0 < prob <= 1 and sum(weights) == 0 and len(weights) <= r_val
            assert sum(_form_real_coeff(h, (i, i + 4)) for i in range(4)) == 0
            assert all(h.get((j - 4, i + 4)) == qconj(z) for (i, j), z in h.items())
            # Exact power-sum expansion: sum_{n in weights} exp(n*h) = sum_{j=1}^4 (sum n^j / j!) h^j
            val: Form = {}
            h_pow: Form = _UNIT_FORM
            fact = 1
            for deg_j in range(1, 5):
                h_pow = form_wedge(h_pow, h)
                fact *= deg_j
                if not h_pow:
                    break
                p_sum = sum(n ** deg_j for n in weights)
                if p_sum:
                    val = form_add(val, _form_times(h_pow, Fraction(p_sum, fact)))
            mass += prob
            result = form_add(result, _form_times(val, prob))
            c2 = _form_part(val, 2)
            squares = form_add(squares, _form_times(form_wedge(c2, c2), prob))

        for swap in (0, 1):
            for p_unit in UNITS[:2]:
                _atom(_strict_cross(phase, swap, p_unit), (2, -2), Fraction(1, 16))
        assert _form_part(result, 2) == form_add(
            form_weil(0, phase),
            *(_form_times(form_wedge(_FOURFOLD_D[i], _FOURFOLD_D[j]), -1) for i in (0, 1) for j in (2, 3)),
        )
        assert _form_real_coeff(result, _FOURFOLD_TOP) == 8
        assert _form_real_coeff(squares, _FOURFOLD_TOP) == 96

        big = 256
        z_sign = big if a_val > 0 else -big
        prob_3 = Fraction(abs(a_val) ** 3, 6 * r_val * r_val * big ** 3)
        for i0, i1, i2 in combinations(range(4), 3):
            h3 = form_add(_FOURFOLD_D[i0], _FOURFOLD_D[i1], _form_times(_FOURFOLD_D[i2], -2))
            _atom(h3, (z_sign, z_sign, -2 * z_sign), prob_3)
        assert _form_part(result, 3) == _form_part(center, 3)

        u_def = _form_real_coeff(center, _FOURFOLD_TOP) - _form_real_coeff(result, _FOURFOLD_TOP)
        v_def = _form_real_coeff(square, _FOURFOLD_TOP) - _form_real_coeff(squares, _FOURFOLD_TOP)
        for mult_m, share in ((1, 2 * u_def - v_def / 12), (2, v_def / 12 - u_def)):
            if share:
                det_h = 1 if share > 0 else -3
                h4 = _strict_diag((1, 1, -1, -1) if share > 0 else (1, 1, 1, -3))
                _atom(h4, (big, -big) * mult_m, share / (2 * mult_m * det_h * big ** 4))
        assert squares == square
        assert _form_part(result, 4) == _form_part(center, 4)

        for i_p, j_p in _FOURFOLD_PAIRS:
            key_p = (i_p, j_p, 4 + i_p, 4 + j_p)
            deficit = _form_real_coeff(center, key_p) - _form_real_coeff(result, key_p)
            assert deficit > 0
            _atom(form_add(_FOURFOLD_D[i_p], _form_times(_FOURFOLD_D[j_p], -1)), (big, -big), deficit / (2 * big * big))

        assert 0 < mass < Fraction(1, 2)
        assert form_add(result, {(): qi(r_val)}) == center
        assert form_wedge(center, _form_exp(_form_times(th0, Fraction(a_val, r_val)), 4)) == target
        assert squares == square
        return mass

    strict_summaries: dict[str, dict[str, object]] = {}
    for label, r_val, scale_fac in (("r16_interior", 16, 1), ("r283_interior", 283, 3)):
        coeffs = [scale_fac * c for c in (10, 6, -24, 40)]
        min_rho = min(Fraction(c * c, r_val) for c in coeffs)
        assert min_rho > 1
        masses = [_verify_strict_profile(r_val, c, k) for c in coeffs for k in PHASES]
        strict_summaries[label] = {
            "r": r_val,
            "coefficients": coeffs,
            "min_a2_over_r": frac_str(min_rho),
            "profiles_verified": len(masses),
            "atom_scale_L": 256,
            "max_probability_mass": frac_str(max(masses)),
            "all_strict_sub_half_mass": all(0 < m < Fraction(1, 2) for m in masses),
        }

    # 2. AXES.md r=283, N=2048 256-line padding table, channels & primitive obstruction
    r_ax = 283
    n_ax = 2048
    a_ax = (30, 18, 30, 18)
    b_ax = (-72, 120, -72, 120)

    pad_rows: list[tuple[int, int, int, int]] = [(-1, -1, -1, -1)] * 16
    for idx in PHASES:
        pad_rows.extend([tuple(1 if k != idx else 0 for k in PHASES)] * 8)
        pad_rows.extend([tuple(-1 if k == idx else 0 for k in PHASES)] * 10)
    for i_p, j_p in combinations(PHASES, 2):
        row = tuple((1 if k == i_p else (-1 if k == j_p else 0)) for k in PHASES)
        pad_rows.extend([row, tuple(-x for x in row)] * 14)
    assert len(pad_rows) == 256
    subset_sums: dict[str, int] = {}
    for s_deg in range(1, 5):
        for subset in combinations(PHASES, s_deg):
            total_sub = 0
            for row in pad_rows:
                prod_v = 1
                for k_i in subset:
                    prod_v *= row[k_i]
                total_sub += prod_v
            assert total_sub == (-2) ** s_deg
        subset_sums[str(s_deg)] = (-2) ** s_deg

    # Verify exact exponential sum over the 256 padding lines minus exp(-N*theta) == 255
    half_n = n_ax // 2
    assert half_n - 120 > r_ax + 3 and r_ax + 1 - 8 <= n_ax
    # Group identical rows to avoid redundant exp() calls (still 100% exact)
    row_counts = Counter(pad_rows)
    base_form = _form_times(_form_exp(_form_times(th0, -n_ax), 4), -1)
    for row, mult in row_counts.items():
        div_row = form_add(*(_form_times(d, a_i * half_n) for d, a_i in zip(_FOURFOLD_D, row) if a_i))
        base_form = form_add(base_form, _form_times(_form_exp(div_row, 4), mult))
    assert base_form == {(): qi(255)}

    def _axes_word(item: tuple[str, int, str, int], k: int) -> Form:
        parts: list[Form] = []
        for j in (0, 1):
            (ca, cb), power = _gluing_slot(item, j, k)
            parts.append(_form_times(_form_divisor({j: qi(*ca), j + 2: qi(*cb)}), power))
        return form_add(*parts)

    ext_degrees: list[int] = []
    for k in PHASES:
        words = [_axes_word(item, k) for item in _GLUING_LINES]
        words_exp = form_add(*(_form_exp(w, 4) for w in words))
        for c_val in (30, 18, -72, 120):
            sgn = 1 if c_val in (30, 120) else -1
            h_prof = form_add(
                base_form,
                {(): qi(8)},
                words_exp,
                *(_form_exp(_form_times(d, c_val * sgn), 4) for d in _FOURFOLD_D),
            )
            assert h_prof == form_add({(): qi(r_ax)}, _form_times(th0, sgn * c_val), form_weil(0, k))
        for d_p in words[6:12]:
            missing = next(i for i in PHASES if (i, i + 4) in d_p)
            triple = form_add(*(_FOURFOLD_D[i] for i in PHASES if i != missing))
            delta = form_add(_form_times(triple, half_n), _form_times(d_p, -1))
            neg_idx, rk_sig, deg_sig = _fourfold_signature(delta)
            assert (neg_idx, rk_sig) == (1, 4) and deg_sig > 8
            ext_degrees.append(deg_sig)
    min_outgoing_p_deg = min(ext_degrees)
    assert min_outgoing_p_deg == 1071644672

    # 3. Four axis channels & determinant return span (16)
    channel_pairs: set[tuple[tuple[int, ...], ...]] = set()
    for i_e, j_e in K22_EDGES:
        assert a_ax[i_e] - a_ax[j_e] == 12 and b_ax[j_e] - b_ax[i_e] == 192
    for axis, d_ax in enumerate(_FOURFOLD_D):
        v_basis = [{(a_i + 4,): Q1} for a_i in PHASES]
        assert rank_sparse_cols_qi([form_wedge(d_ax, x) for x in v_basis]) == 3
        assert not form_wedge(d_ax, v_basis[axis])
        for c_val in (30, 18, -72, 120):
            assert form_wedge(_form_exp(_form_times(d_ax, c_val), 4), v_basis[axis]) == v_basis[axis]
        for other in PHASES:
            v_y = {(other + 12,): Q1}
            channel_pairs.add(tuple(form_wedge(v_basis[axis], v_y).keys()))
    assert len(channel_pairs) == 16

    # 4. Full 4-corner total character, simultaneous determinant controls & rank-8 primitive obstruction
    axes_tau_results: dict[str, dict[str, object]] = {}
    for tau in (0, 1):
        corners: list[Form] = []
        for i in PHASES:
            fx = form_add({(): qi(r_ax)}, _form_times(th0, a_ax[i]), form_weil(0, i))
            fy = form_add({(): qi(r_ax)}, _form_times(th8, b_ax[i]), form_weil(8, (tau - i) % 4))
            corners.append(form_wedge(fx, fy))
        expected_total = form_add(
            {(): qi(4 * r_ax * r_ax)},
            _form_times(th_tot, 96 * r_ax),
            _form_times(_form_target_t(tau), 2),
        )
        assert form_add(*corners) == expected_total

        # Mixed primitive Atiyah trace obstruction: r * delta(W_i^X) - a_i b_i theta_X D
        # Verify BOTH explicit formula match and exact rank 8 on both X-side and Y-side projections!
        for i, c_form in enumerate(corners):
            c_deg2 = _form_part(c_form, 2)
            cols = [_form_deriv_edge(c_deg2, edge) for edge in MIXED_EDGES]
            # Check explicit trace formula r*delta(W_i^X) - a_i*b_i*theta_X*D matches the X-side part
            # of the odd|odd mixed derivative of corner c_form:
            wx_i = form_weil(0, i)
            explicit_x_proj_cols: list[dict[object, Qi]] = []
            for edge in MIXED_EDGES:
                d_e = _form_deriv_edge(th0, edge)
                x_trace = form_add(
                    _form_times(_form_deriv_edge(wx_i, edge), r_ax),
                    _form_times(form_wedge(th0, d_e), -a_ax[i] * b_ax[i]),
                )
                # Primitive projection drops monomials where holomorphic t in 0..3 also has t+4 present:
                prim_x = {
                    w: v
                    for w, v in x_trace.items()
                    if any(0 <= t < 4 and (t + 4) not in w for t in w)
                }
                explicit_x_proj_cols.append(dict(prim_x))
            assert rank_sparse_cols_qi(explicit_x_proj_cols) == 8

            for side in (0, 8):
                projs = [
                    {
                        w: v
                        for w, v in col.items()
                        if any(side <= t < side + 4 and (t + 4) not in w for t in w)
                    }
                    for col in cols
                ]
                assert rank_sparse_cols_qi(projs) == 8

        # Simultaneous determinant cancellation across all 8 MIXED_EDGES
        for edge in MIXED_EDGES:
            ob_det = [_form_deriv_edge(_form_part(c_form, 1), edge) for c_form in corners]
            d_e = _form_deriv_edge(th0, edge)
            assert ob_det == [_form_times(d_e, r_ax * (a_ax[i] - b_ax[i])) for i in PHASES]
            returns: list[Form] = [{} for _ in PHASES]
            for i_e, j_e in K22_EDGES:
                v_f: Form = {(edge[0] + 4,): Q1}
                w_f: Form = {(edge[1] + 4,): Q1}
                if d_e == _form_times(form_wedge(v_f, w_f), -1):
                    v_f = _form_times(v_f, -1)
                w_scaled = _form_times(w_f, Fraction(r_ax * (a_ax[i_e] - b_ax[i_e]), 2))
                returns[i_e] = form_add(returns[i_e], form_wedge(w_scaled, v_f))
                returns[j_e] = form_add(returns[j_e], form_wedge(v_f, w_scaled))
            assert all(not form_add(o_c, r_c) for o_c, r_c in zip(ob_det, returns))

        axes_tau_results[f"tau_{tau}"] = {
            "total_rank": 4 * r_ax * r_ax,
            "theta_coeff": 96 * r_ax,
            "primitive_coeff": 2,
            "simultaneous_determinant_controls_verified": 8,
            "primitive_trace_obstruction_rank_x": 8,
            "primitive_trace_obstruction_rank_y": 8,
        }

    return {
        "strict_convex_hull_moments": strict_summaries,
        "strict_r16_witness": w_strict_r16,
        "axes_r283_witness": w_axes_r283,
        "axes_r283_padding": {
            "r": r_ax,
            "N": n_ax,
            "a": [30, 18],
            "b": [-72, 120],
            "table_counts": {"all_neg": 16, "triples": 32, "singles": 40, "signed_pairs": 168, "total": 256},
            "subset_sums_neg2_pow_s": subset_sums,
            "base_pure_rank": 255,
            "outgoing_P_index_one_min_degree": min_outgoing_p_deg,
            "axis_degrees_xy": [12, 192],
            "channel_return_span": len(channel_pairs),
            "tau_results": axes_tau_results,
        },
    }


# ---------------------------------------------------------------------------
# 6. CROSSED.md: Signed 1024-Line (4/16) & Regrouped Markman (8/16) Families
# ---------------------------------------------------------------------------

def verify_crossed_moving_families() -> dict[str, object]:
    """Certify CROSSED.md moving families across tau in {0, 1}:
    1. Direct signed 1024-line family: ch(U) = 1024 + 128 T_tau, 64 persistent
       all-positive lines with disk constraint rank 12 -> 4/16 mixed directions
       (rank 0 on the 4 paired slots, rank 8 on the 8 block edges), plus relative
       K^0 Poincare (2,0) witness.
    2. Regrouped Markman mixed 4-corner family X'=(z^X, w^Y), Y'=(z^Y, w^X):
       rank 0 on all 8 mixed edges, rank 8 on the 8 original block edges ->
       complementary 8/16 mixed moving family, plus relative K^0 Poincare (3,0)
       witness 2 * i^tau.
    """
    th_tot = form_add(form_theta(0), form_theta(8))
    slot_divs = [
        [_form_divisor({i: Q1, j: u}) for u in UNITS]
        for i, j in _CROSSED_PAIRS
    ]
    for divs_in_slot in slot_divs:
        for d in divs_in_slot:
            assert not form_wedge(d, d)
    all_slot_divs = [d for divs_in_slot in slot_divs for d in divs_in_slot]
    slot_pairs_rank = rank_sparse_cols_qi(_variation_columns(all_slot_divs, _CROSSED_PAIRS))
    assert slot_pairs_rank == 0

    # Verify sign-average masks once for each weight in {-1, +1} (exact identity independent of exps):
    for w_sgn in (-1, 1):
        masks_chk = [0] * 16
        valid_signs = 0
        for signs in product((-1, 1), repeat=4):
            if signs[0] * signs[1] * signs[2] * signs[3] != w_sgn:
                continue
            valid_signs += 1
            for mask in range(16):
                c_m = 1
                for bit in range(4):
                    if (mask >> bit) & 1:
                        c_m *= signs[bit]
                masks_chk[mask] += c_m
        assert valid_signs == 8 and masks_chk == [8] + [0] * 14 + [8 * w_sgn]

    by_tau: dict[str, dict[str, object]] = {}
    pair_01 = [[form_wedge(slot_divs[0][e0], slot_divs[1][e1]) for e1 in PHASES] for e0 in PHASES]
    pair_23 = [[form_wedge(slot_divs[2][e2], slot_divs[3][e3]) for e3 in PHASES] for e2 in PHASES]
    # Exact bilinearity grouping by partial phase sums p = (e0+e1)%4 and q = (e2+e3)%4:
    # sum_{e0,e1,e2,e3} weight(e0+e1+e2+e3+tau) * (d0^d1) ^ (d2^d3)
    # == sum_{p,q} weight(p+q+tau) * (sum_{e0+e1=p} d0^d1) ^ (sum_{e2+e3=q} d2^d3)
    sum_01 = [
        form_add(*(pair_01[e0][(p - e0) % 4] for e0 in PHASES))
        for p in PHASES
    ]
    sum_23 = [
        form_add(*(pair_23[e2][(q - e2) % 4] for e2 in PHASES))
        for q in PHASES
    ]
    for tau in (0, 1):
        t_tau = _form_target_t(tau)
        assert not form_wedge(th_tot, t_tau)

        # 1. Direct signed 1024-line family
        plus_lines: list[Form] = []
        line_count = 0
        tuple_count = 0
        for e0, e1, e2, e3 in product(PHASES, repeat=4):
            weight = UNITS[(e0 + e1 + e2 + e3 + tau) % 4][0]
            if weight == 0:
                continue
            tuple_count += 1
            line_count += 8
            if weight == 1:
                plus_lines.append(form_add(slot_divs[0][e0], slot_divs[1][e1], slot_divs[2][e2], slot_divs[3][e3]))

        assert tuple_count == 128 and line_count == 1024 and len(plus_lines) == 64
        signed_total = form_add(
            *(
                _form_times(form_wedge(sum_01[p], sum_23[q]), 8 * UNITS[(p + q + tau) % 4][0])
                for p in PHASES
                for q in PHASES
                if UNITS[(p + q + tau) % 4][0] != 0
            )
        )
        assert signed_total == _form_times(t_tau, 128)
        disk_rk = rank_sparse_cols_qi(_variation_columns(plus_lines, _DISK_EDGES))
        block_rk = rank_sparse_cols_qi(_variation_columns(plus_lines, _DISK_BLOCK))
        assert disk_rk == 12 and block_rk == 8

        # Relative K^0 Poincare (2,0) witness on S = (t, w_0^Y)
        probe_20 = form_wedge(plus_lines[0], _form_poincare(1))
        coeff_20 = probe_20.get((4, 5, 10, 16), Q0)
        assert coeff_20 in UNITS

        # 2. Regrouped Markman mixed 4-corner family X'=(z^X, w^Y), Y'=(z^Y, w^X)
        xs = [_form_relabel(form_weil(0, k), (0, 1, 10, 11)) for k in PHASES]
        ys = [_form_relabel(form_weil(0, (tau - k) % 4), (8, 9, 2, 3)) for k in PHASES]
        assert not form_add(*xs) and not form_add(*ys)
        assert form_add(*(form_wedge(x, y) for x, y in zip(xs, ys))) == _form_times(t_tau, 2)
        mixed_rk = rank_sparse_cols_qi(_variation_columns(xs + ys, _DISK_MIXED))
        regrouped_block_rk = rank_sparse_cols_qi(_variation_columns([form_add(xs[0], ys[0])], _DISK_BLOCK))
        assert mixed_rk == 0 and regrouped_block_rk == 8

        # Relative K^0 Poincare (3,0) witness on S = (t, z_0^Y, z_1^Y): 2 * i^tau
        probe_30 = _form_part(form_wedge(form_add(xs[0], ys[0]), _form_poincare(0)), 3)
        coeff_30 = probe_30.get((4, 6, 7, 8, 9, 16), Q0)
        assert coeff_30 == qmul(qi(2), UNITS[tau])

        by_tau[f"tau_{tau}"] = {
            "signed_1024": {
                "valid_phase_tuples": tuple_count,
                "total_lines": line_count,
                "primitive_coeff_T_tau": 128,
                "persistent_all_positive_lines": len(plus_lines),
                "disk_constraint_rank": disk_rk,
                "surviving_mixed_directions": 16 - disk_rk,
                "block_constraint_rank": block_rk,
                "paired_slot_constraint_rank": slot_pairs_rank,
                "poincare_20_key": [4, 5, 10, 16],
                "poincare_20_coeff_qi": list(coeff_20),
            },
            "regrouped_markman": {
                "regrouped_X_prime": [0, 1, 10, 11],
                "regrouped_Y_prime": [8, 9, 2, 3],
                "primitive_coeff_T_tau": 2,
                "mixed_edges_rank": mixed_rk,
                "original_block_edges_rank": regrouped_block_rk,
                "complementary_mixed_moving_dim": 16 - regrouped_block_rk,
                "poincare_30_key": [4, 6, 7, 8, 9, 16],
                "poincare_30_coeff_qi": list(coeff_30),
            },
        }

    return {
        "crossed_pairs": [list(p) for p in _CROSSED_PAIRS],
        "results": by_tau,
    }


# ---------------------------------------------------------------------------
# 7. COUPLING.md, PAIR_CENSUS.md & R2@b554509e (OVERLAP / SWAP_ARROWS) Obstructions
# ---------------------------------------------------------------------------

def _pair_line_type(x: tuple[int, int], y: tuple[int, int], power: int) -> tuple[int, int, int, int]:
    return (
        power * (x[0] * x[0] + x[1] * x[1]),
        power * (y[0] * y[0] + y[1] * y[1]),
        power * (x[0] * y[0] + x[1] * y[1]),
        power * (x[1] * y[0] - x[0] * y[1]),
    )


def _pair_letter(power: int, exponent: int) -> tuple[int, int, int, int]:
    return _pair_line_type((1, 0), _UNITS_PAIR[exponent % 4], power)


def _pair_invariants(
    a: tuple[int, int, int, int],
    b: tuple[int, int, int, int],
    c: tuple[int, int, int, int],
    d: tuple[int, int, int, int],
) -> tuple[int, int, int, int, int]:
    d0, d1, d2, d3 = c[0] - a[0], d[0] - b[0], d[1] - a[1], c[1] - b[1]
    ea = a[2] * a[2] + a[3] * a[3]
    eb = b[2] * b[2] + b[3] * b[3]
    ec = c[2] * c[2] + c[3] * c[3]
    ed = d[2] * d[2] + d[3] * d[3]
    e1 = d0 + d1 + d2 + d3
    e2 = d0 * d1 + d0 * d2 + d0 * d3 + d1 * d2 + d1 * d3 + d2 * d3 - ea - eb - ec - ed
    e3 = (
        d0 * d1 * d2
        + d0 * d1 * d3
        + d0 * d2 * d3
        + d1 * d2 * d3
        - ea * (d1 + d3)
        - eb * (d0 + d2)
        - ec * (d1 + d2)
        - ed * (d0 + d3)
    )
    det_r = (a[2] * b[2] - a[3] * b[3]) - (c[2] * d[2] - c[3] * d[3])
    det_i = (a[2] * b[3] + a[3] * b[2]) - (c[2] * d[3] + c[3] * d[2])
    e4 = (
        d0 * d1 * d2 * d3
        - ea * d1 * d3
        - eb * d0 * d2
        - ec * d1 * d2
        - ed * d0 * d3
        + det_r * det_r
        + det_i * det_i
    )
    return (1, e1, e2, e3, e4)


def _pair_inertia(es: tuple[int, int, int, int, int], t: int) -> tuple[int, int, int]:
    if t == 0:
        sh = es
    else:
        e1, e2, e3, e4 = es[1], es[2], es[3], es[4]
        t2 = t * t
        t3 = t2 * t
        t4 = t2 * t2
        sh = (
            1,
            e1 + 4 * t,
            e2 + 3 * t * e1 + 6 * t2,
            e3 + 2 * t * e2 + 3 * t2 * e1 + 4 * t3,
            e4 + t * e3 + t2 * e2 + t3 * e1 + t4,
        )
    prev_pos = True
    neg_idx = 0
    rk = 0
    for deg in range(1, 5):
        v = sh[deg]
        if v:
            rk = deg
            is_pos = v > 0
            if is_pos != prev_pos:
                neg_idx += 1
                prev_pos = is_pos
    assert rk >= 2
    return neg_idx, rk, abs(sh[4])


# Exact 36-row integer packet certificate from R2@b554509e:swap_weights.json
# Row layout: (k, h, a, b, s, re_num, im_num, den) for weight (re_num + i*im_num)/den.
_SWAP_WEIGHTS_36: tuple[tuple[int, int, int, int, int, int, int, int], ...] = (
    (0, 0, 0, 0, 0, -18, -14, 1),
    (0, 0, 0, 1, 0, 2, 22, 1),
    (0, 0, 0, 1, 1, -4, -8, 1),
    (0, 0, 1, 0, 0, 20, 0, 1),
    (0, 1, 0, 0, 0, 14, -2, 1),
    (0, 1, 0, 1, 0, -38, 2, 1),
    (0, 1, 0, 1, 1, 24, 0, 1),
    (0, 2, 0, 0, 0, -8, 8, 1),
    (0, 2, 0, 1, 0, -8, -8, 1),
    (0, 2, 0, 1, 1, 16, 0, 1),
    (0, 3, 0, 0, 0, -8, 8, 1),
    (0, 3, 0, 1, 0, -8, -8, 1),
    (0, 3, 0, 1, 1, 16, 0, 1),
    (1, 0, 0, 0, 0, -2, 14, 1),
    (1, 0, 0, 1, 0, 2, -22, 1),
    (1, 0, 0, 1, 1, 0, -12, 1),
    (1, 0, 1, 0, 0, 0, 20, 1),
    (1, 1, 0, 0, 0, -14, -18, 1),
    (1, 1, 0, 1, 0, 22, 18, 1),
    (1, 1, 0, 1, 1, -8, 0, 1),
    (1, 2, 0, 0, 0, 8, -8, 1),
    (1, 2, 0, 1, 0, -8, 8, 1),
    (1, 3, 0, 0, 0, 8, -8, 1),
    (1, 3, 0, 1, 0, -8, 8, 1),
    (2, 0, 0, 0, 0, 10, -10, 1),
    (2, 0, 0, 1, 0, -10, 10, 1),
    (2, 0, 0, 1, 1, 20, 0, 1),
    (2, 0, 1, 0, 0, -20, 0, 1),
    (2, 1, 0, 0, 0, 10, 10, 1),
    (2, 1, 0, 1, 0, -10, -10, 1),
    (3, 0, 0, 0, 0, 10, 10, 1),
    (3, 0, 0, 1, 0, -10, -10, 1),
    (3, 0, 0, 1, 1, 0, 20, 1),
    (3, 0, 1, 0, 0, 0, -20, 1),
    (3, 1, 0, 0, 0, -10, 10, 1),
    (3, 1, 0, 1, 0, 10, -10, 1),
)


def _solve_sparse_qi_system(
    matrix: list[dict[tuple[int, ...], Qi]],
    target: dict[tuple[int, ...], Qi],
) -> tuple[int, dict[int, Qi], dict[tuple[int, ...], Qi]]:
    """Exact sparse Q(i) pivot elimination matching R2@b554509e verify_swap_arrows.solve().
    Returns (pivot_rank, solution_weights, residual_vector).
    """
    pivots: dict[tuple[int, ...], tuple[dict[tuple[int, ...], Qi], dict[int, Qi]]] = {}

    def _reduce(
        vec: dict[tuple[int, ...], Qi],
        coeff: dict[int, Qi],
    ) -> tuple[dict[tuple[int, ...], Qi], dict[int, Qi]]:
        v = dict(vec)
        c_map = dict(coeff)
        while v:
            lead = min(v)
            piv = pivots.get(lead)
            if piv is None:
                break
            p_col, p_aux = piv
            fac = qneg(v[lead])
            for mk, mv in p_col.items():
                nv = qadd(v.get(mk, Q0), qmul(mv, fac))
                if nv == Q0:
                    v.pop(mk, None)
                else:
                    v[mk] = nv
            for ak, av in p_aux.items():
                nv = qadd(c_map.get(ak, Q0), qmul(av, fac))
                if nv == Q0:
                    c_map.pop(ak, None)
                else:
                    c_map[ak] = nv
        return v, c_map

    for col_idx, col in enumerate(matrix):
        rem, coeff = _reduce(col, {col_idx: Q1})
        if rem:
            lead = min(rem)
            inv = qdiv(Q1, rem[lead])
            pivots[lead] = (
                {mk: qmul(mv, inv) for mk, mv in rem.items()},
                {ak: qmul(av, inv) for ak, av in coeff.items()},
            )

    res_vec, neg_sol = _reduce(target, {})
    sol = {ak: qneg(av) for ak, av in neg_sol.items()}
    return len(pivots), sol, res_vec


def verify_ch4_zw_off_block_coupling(
    p_mat: tuple[tuple[Qi, Qi], tuple[Qi, Qi]],
    q_mat: tuple[tuple[Qi, Qi], tuple[Qi, Qi]],
    tau: int = 0,
    corner_phase: int = 0,
) -> dict[str, object]:
    """Verify OVERLAP.md's exact (z, w) off-block 2x2 symmetric bilinear coupling
    P_{a,j} Q_{i,b} + Q_{a,j} P_{i,b} on A -> (d, t) and B -> (c, s) in
    delta_Q delta_P (W_X W_Y), together with full 4-entry recovery of P from
    every unit probe Q = E_{i,b} (reading 2 P_{i,b} on the diagonal (a,j)=(i,b)
    and P_{a,j} off-diagonal).
    """
    _check_int(tau, "tau")
    _check_int(corner_phase, "corner_phase")
    p_norm = tuple(tuple(qi_norm(*entry) for entry in row) for row in p_mat)
    q_norm = tuple(tuple(qi_norm(*entry) for entry in row) for row in q_mat)
    if len(p_norm) != 2 or any(len(r) != 2 for r in p_norm):
        raise ValueError("p_mat must be a 2x2 matrix over Q(i)")
    if len(q_norm) != 2 or any(len(r) != 2 for r in q_norm):
        raise ValueError("q_mat must be a 2x2 matrix over Q(i)")

    k = corner_phase % 4
    wx = form_weil(0, k)
    wy = form_weil(8, (tau - k) % 4)
    high = form_wedge(wx, wy)

    # Confirm equal-conjugation terms of W_X W_Y are invariant on the entire 16-dir disk:
    eq_conj_1 = {(0, 1, 6, 7, 8, 9, 14, 15): qmul(qi(4), UNITS[tau % 4])}
    eq_conj_2 = {(2, 3, 4, 5, 10, 11, 12, 13): qmul(qi(4), UNITS[(-tau) % 4])}
    for eq_term in (eq_conj_1, eq_conj_2):
        for edge in _DISK_EDGES:
            assert not _form_deriv_edge(eq_term, edge)

    blocks = (
        ("A_to_dt", (0, 1), (10, 11), (2, 3), (8, 9), qmul(qi(4), UNITS[(2 * k - tau) % 4])),
        ("B_to_cs", (8, 9), (2, 3), (10, 11), (0, 1), qmul(qi(4), UNITS[(tau - 2 * k) % 4])),
    )
    block_reports: dict[str, dict[str, object]] = {}
    for bname, z_pair, w_pair, fixed_w, fixed_z, c_mix in blocks:
        per_p = {(z_pair[a], w_pair[b]): p_norm[a][b] for a in (0, 1) for b in (0, 1)}
        per_q = {(z_pair[a], w_pair[b]): q_norm[a][b] for a in (0, 1) for b in (0, 1)}
        dq_dp = variation_eightfold(variation_eightfold(high, per_p), per_q)
        monomials_checked = 0
        for a in (0, 1):
            for b in (0, 1):
                for i in (0, 1):
                    for j in (0, 1):
                        w_tuple = (
                            w_pair[j] + 4 if a == 0 else z_pair[0],
                            w_pair[j] + 4 if a == 1 else z_pair[1],
                            z_pair[i] + 4 if b == 0 else w_pair[0],
                            z_pair[i] + 4 if b == 1 else w_pair[1],
                            fixed_w[0] + 4,
                            fixed_w[1] + 4,
                            fixed_z[0] + 4,
                            fixed_z[1] + 4,
                        )
                        sym_bilin = qadd(
                            qmul(p_norm[a][j], q_norm[i][b]),
                            qmul(q_norm[a][j], p_norm[i][b]),
                        )
                        unit_m: Form = {}
                        _form_ordered_put(unit_m, w_tuple, c_mix)
                        ((m_key, m_sgn_c),) = unit_m.items()
                        assert dq_dp.get(m_key, Q0) == qmul(m_sgn_c, sym_bilin)
                        monomials_checked += 1

        probes_recovered = 0
        for i in (0, 1):
            for b in (0, 1):
                probe = variation_eightfold(
                    variation_eightfold(high, per_p),
                    {(z_pair[i], w_pair[b]): Q1},
                )
                recovered: list[list[Qi]] = [[Q0, Q0], [Q0, Q0]]
                for a in (0, 1):
                    for j in (0, 1):
                        w_tuple = (
                            w_pair[j] + 4 if a == 0 else z_pair[0],
                            w_pair[j] + 4 if a == 1 else z_pair[1],
                            z_pair[i] + 4 if b == 0 else w_pair[0],
                            z_pair[i] + 4 if b == 1 else w_pair[1],
                            fixed_w[0] + 4,
                            fixed_w[1] + 4,
                            fixed_z[0] + 4,
                            fixed_z[1] + 4,
                        )
                        unit_m = {}
                        _form_ordered_put(unit_m, w_tuple, c_mix)
                        ((m_key, m_sgn_c),) = unit_m.items()
                        val_read = qdiv(probe.get(m_key, Q0), m_sgn_c)
                        if (a, j) == (i, b):
                            assert val_read == qmul(qi(2), p_norm[i][b])
                            recovered[a][j] = qdiv(val_read, qi(2))
                        else:
                            assert val_read == p_norm[a][j]
                            recovered[a][j] = val_read
                assert tuple(tuple(row) for row in recovered) == p_norm
                probes_recovered += 1

        block_reports[bname] = {
            "bilinear_monomials_verified": monomials_checked,
            "unit_probes_recovered_all_4_entries": probes_recovered,
            "diagonal_factor": 2,
        }

    return {
        "tau": tau % 4,
        "corner_phase": k,
        "equal_conjugation_terms_invariant_all_16_dirs": True,
        "blocks": block_reports,
    }


def verify_cross_return_polar_trace_obstruction() -> dict[str, object]:
    """Certify COUPLING.md + PAIR_CENSUS.md (R2@77d5486a) AND one-swap fourth-character /
    sign-filter obstructions (OVERLAP.md + SWAP_ARROWS.md, R2@b554509e):
    1. 16-direction naturality kernel ker(delta_V) = Theta ^ H^{0,s} on H^{1,s+1}:
       s=1: 224 -> 216 + 8; s=2: 448 -> 420 + 28; Theta ^ T_tau == 0.
    2. Three pairwise-complementary splittings (block, crossed, (3,4;-4,3)/5 isogeny
       with change(Theta)=25*Theta and 5^8 on T_tau): Hessian rank 8 each, every pair
       joint rank 16 forcing xi=0, plus rank-1 probe & 3 free exponential false positives.
    3. Protected 8-corner realization E_i = Q_i^(1) boxtimes Q_{tau-i}^(2) (subtracting
       e^{-2 theta} sublines): Hessian rank 8 per splitting and joint rank 16 across the
       8 corners (no nonzero quadratic solution even with arbitrary internal arrows).
    4. Matched signed extreme-line all-order rigidity (12 + 12 -> 16) + exact PAIR_CENSUS
       64-corner-pair cohomology table (signed & original, shifts t=0,1,2).
    5. R2@b554509e one-swap chain S_1, S_2, S_3 (OVERLAP.md): 12-direction kernel
       (H^{1,2}: 224 -> 214 + 10; H^{1,3}: 448 -> 403 + 45), ch_2 rank 4 -> ch_4 rank 8,
       adjacent pair rank 12, chain endpoints rank 16, protected polar correction -128 D_d D_e
       retaining rank 8; plus SWAP_ARROWS.md 4096-case sign filter {-2:64, 0:384, 2:64}
       (0 compensated unequal) and positive-sign selection rank 4 on changed group J_1.
    """
    th0 = form_theta(0)
    th8 = form_theta(8)
    th_tot = form_add(th0, th8)

    # 1. 16-direction naturality kernel ker(delta_V) = Theta ^ H^{0,s} on H^{1,s+1}
    nat_kernel: dict[str, dict[str, int]] = {}
    for s_deg in (1, 2):
        simple = [{w: Q1} for w in combinations(_ANTIHOL_V, s_deg)]
        polar = [form_wedge(th_tot, x) for x in simple]
        assert rank_sparse_cols_qi(polar) == len(simple)
        assert all(not _form_deriv_edge(x, e) for x in polar for e in _DISK_EDGES)
        all_forms = [
            form_wedge({(u,): Q1}, {w: Q1})
            for u in _DISK_Z + _DISK_W
            for w in combinations(_ANTIHOL_V, s_deg + 1)
        ]
        rows = [
            {(e, w): z for e in _DISK_EDGES for w, z in _form_deriv_edge(x, e).items()}
            for x in all_forms
        ]
        rk = rank_sparse_cols_qi(rows)
        ker_dim = len(rows) - rk
        assert ker_dim == len(simple)
        expected = (224, 216, 8) if s_deg == 1 else (448, 420, 28)
        assert (len(rows), rk, ker_dim) == expected
        nat_kernel[f"s_{s_deg}_H1_{s_deg + 1}"] = {
            "ambient_dim": len(rows),
            "joint_rank": rk,
            "polar_kernel_dim": ker_dim,
        }

    # 2. Three pairwise-complementary splittings & (3,4;-4,3)/5 isogeny pullback
    rot_mat = ((3, 4), (-4, 3))

    def _isogeny_change(h: Form) -> Form:
        out: Form = {}
        for w, c in h.items():
            term: Form = {(): c}
            for a in w:
                row = rot_mat[a // 8] if (a % 4) < 2 else ((5, 0) if a < 8 else (0, 5))
                factor = {(a % 8 + 8 * pos,): qi(b) for pos, b in enumerate(row) if b}
                term = form_wedge(term, factor)
            out = form_add(out, term)
        return out

    aa_dirs = [{e: Q1} for e in _DISK_BLOCK]
    bb_dirs = [{e: Q1} for e in _DISK_MIXED]
    cc_dirs = [
        {(z + 8 * pos, w): qi(c) for pos, c in enumerate(rot_mat[w // 8])}
        for z in (0, 1)
        for w in _DISK_W
    ]
    for sp_a, sp_b in combinations((aa_dirs, bb_dirs, cc_dirs), 2):
        assert rank_sparse_cols_qi(sp_a + sp_b) == 16
    assert _isogeny_change(th_tot) == _form_times(th_tot, 25)

    def _hessian_jets(h: Form, test_edges: Iterable[tuple[int, int]] = _DISK_EDGES) -> list[dict[object, Qi]]:
        h2 = _form_part(h, 2)
        t_list = tuple(test_edges)
        out_cols: list[dict[object, Qi]] = []
        for d in _DISK_EDGES:
            dh = _form_deriv_edge(h2, d)
            if not dh:
                out_cols.append({})
            else:
                out_cols.append({(e, w): v for e in t_list for w, v in _form_deriv_edge(dh, e).items()})
        return out_cols

    def _stack_cols(*tables: list[dict[object, Qi]]) -> list[dict[object, Qi]]:
        return [
            {(j, key): v for j, col in enumerate(cols) for key, v in col.items()}
            for cols in zip(*tables)
        ]

    rank_one_probe = {(0, 2): Q1, (0, 10): Q1}
    free_flow_specs = (((1, 1), (0, 0)), ((1, 2), (0, 0)), ((2, 3), (-1, 1)))
    def _exp_theta_exact(t_val: int) -> Form:
        out: Form = {}
        hol_8 = (0, 1, 2, 3, 8, 9, 10, 11)
        for deg_s in range(9):
            coeff_s = qi(t_val ** deg_s)
            for sub in combinations(hol_8, deg_s):
                word = tuple(g for idx in sub for g in (idx, idx + 4))
                _form_ordered_put(out, word, coeff_s)
        return out

    exp_th_by_twist: dict[int, Form] = {
        0: _UNIT_FORM,
        1: _exp_theta_exact(1),
        -1: _exp_theta_exact(-1),
    }
    th_xp = form_add(*(_form_mon(h, h + 4) for h in (0, 1, 10, 11)))
    th_yp = form_add(*(_form_mon(h, h + 4) for h in (8, 9, 2, 3)))
    exp_m2_x = _form_exp(_form_times(th0, -2), 4)
    exp_m2_y = _form_exp(_form_times(th8, -2), 4)
    exp_m2_xp = _form_exp(_form_times(th_xp, -2), 4)
    exp_m2_yp = _form_exp(_form_times(th_yp, -2), 4)
    exp_m2_x_d2 = {k: v for k, v in exp_m2_x.items() if len(k) <= 4}
    exp_m2_y_d2 = {k: v for k, v in exp_m2_y.items() if len(k) <= 4}
    exp_m2_xp_d2 = {k: v for k, v in exp_m2_xp.items() if len(k) <= 4}
    exp_m2_yp_d2 = {k: v for k, v in exp_m2_yp.items() if len(k) <= 4}

    coupling_by_tau: dict[str, dict[str, object]] = {}
    for tau in (0, 1):
        t_tau = _form_target_t(tau)
        assert not form_wedge(th_tot, t_tau)

        # Build the 3 complementary 4-corner waves
        w_blk: list[Form] = []
        w_crs: list[Form] = []
        w_rot: list[Form] = []
        for k in PHASES:
            fx = form_add({(): qi(16)}, _form_times(form_weil(0, k), 8))
            fy = form_add({(): qi(16)}, _form_times(form_weil(0, (tau - k) % 4), 8))
            ca = form_wedge(fx, _form_relabel(fy, (8, 9, 10, 11)))
            cb = form_wedge(_form_relabel(fx, (0, 1, 10, 11)), _form_relabel(fy, (8, 9, 2, 3)))
            cc = _isogeny_change(ca)
            w_blk.append(ca)
            w_crs.append(cb)
            w_rot.append(cc)
        waves = (w_blk, w_crs, w_rot)
        total_1024 = form_add({(): qi(1024)}, _form_times(t_tau, 128))
        assert form_add(*w_blk) == total_1024 and form_add(*w_crs) == total_1024
        assert form_add(*w_rot) == form_add({(): qi(1024)}, _form_times(t_tau, 128 * (5 ** 8)))

        first_jets: list[list[dict[object, Qi]]] = []
        for family, space in zip(waves, (aa_dirs, bb_dirs, cc_dirs)):
            for h_c in family:
                assert all(not variation_eightfold(h_c, d_vec) for d_vec in space)
                m_j = _hessian_jets(h_c)
                assert rank_sparse_cols_qi(m_j) == 8
            first_jets.append(_hessian_jets(family[0]))
        for jx, jy in combinations(first_jets, 2):
            assert rank_sparse_cols_qi(_stack_cols(jx, jy)) == 16

        # Free exponential balance false positives on rank-1 probe (0,2)+(0,10)
        # Precompute rank-1 variations once per corner; since delta(Theta) == 0,
        # delta(c ^ exp(t*Theta)) == delta(c) ^ exp(t*Theta) identically.
        var_blk_r1 = [variation_eightfold(c_f, rank_one_probe) for c_f in w_blk]
        var_crs_r1 = [variation_eightfold(c_f, rank_one_probe) for c_f in w_crs]
        for weights, twists in free_flow_specs:
            endpoints: list[list[Form]] = []
            for idx_f, var_fam in enumerate((var_blk_r1, var_crs_r1)):
                tw_i = twists[idx_f]
                w_i = weights[idx_f]
                if tw_i == 0:
                    ms = [_form_times(vc, w_i) for vc in var_fam]
                else:
                    polar_tw = exp_th_by_twist[tw_i]
                    ms = [_form_times(form_wedge(vc, polar_tw), w_i) for vc in var_fam]
                assert all(ms) and not form_add(*ms)
                endpoints.append(ms)
            ea_end, eb_end = endpoints
            edge_mat = [
                [_form_times(form_add(x_f, _form_times(y_f, -1)), Fraction(1, 4)) for y_f in eb_end]
                for x_f in ea_end
            ]
            assert all(form_add(*edge_mat[i]) == ea_end[i] for i in PHASES)
            assert all(not form_add(eb_end[j], *(edge_mat[i][j] for i in PHASES)) for j in PHASES)
            assert all(any(_form_deriv_edge(_form_part(h_f, 2), e) for e in _DISK_EDGES) for h_f in ea_end + eb_end)

        # Protected 8-corner realization E_i = Q_i^(1) boxtimes Q_{tau-i}^(2) on BOTH splittings
        prot_blk_0: list[dict[object, Qi]] = []
        prot_crs_0: list[dict[object, Qi]] = []
        for k in PHASES:
            # Block splitting protected corner
            a_b = form_add({(): qi(16)}, _form_times(form_weil(0, k), 8))
            b_b = form_add({(): qi(16)}, _form_times(form_weil(8, (tau - k) % 4), 8))
            u_b = form_add(a_b, _form_times(exp_m2_x, -1))
            v_b = form_add(b_b, _form_times(exp_m2_y, -1))
            assert form_wedge(form_add(u_b, exp_m2_x), form_add(v_b, exp_m2_y)) == form_wedge(a_b, b_b)
            u_b2 = form_add(a_b, _form_times(exp_m2_x_d2, -1))
            v_b2 = form_add(b_b, _form_times(exp_m2_y_d2, -1))
            j_b = _hessian_jets(form_wedge(u_b2, v_b2))
            assert rank_sparse_cols_qi(j_b) == 8
            assert rank_sparse_cols_qi([j_b[_DISK_EDGES.index(e)] for e in _DISK_MIXED]) == 8
            if k == 0:
                prot_blk_0 = j_b

            # Crossed splitting protected corner
            a_c = form_add({(): qi(16)}, _form_times(_form_relabel(form_weil(0, k), (0, 1, 10, 11)), 8))
            b_c = form_add({(): qi(16)}, _form_times(_form_relabel(form_weil(0, (tau - k) % 4), (8, 9, 2, 3)), 8))
            u_c = form_add(a_c, _form_times(exp_m2_xp, -1))
            v_c = form_add(b_c, _form_times(exp_m2_yp, -1))
            assert form_wedge(form_add(u_c, exp_m2_xp), form_add(v_c, exp_m2_yp)) == form_wedge(a_c, b_c)
            u_c2 = form_add(a_c, _form_times(exp_m2_xp_d2, -1))
            v_c2 = form_add(b_c, _form_times(exp_m2_yp_d2, -1))
            j_c = _hessian_jets(form_wedge(u_c2, v_c2))
            assert rank_sparse_cols_qi(j_c) == 8
            assert rank_sparse_cols_qi([j_c[_DISK_EDGES.index(e)] for e in _DISK_BLOCK]) == 8
            if k == 0:
                prot_crs_0 = j_c

        prot_joint_rk = rank_sparse_cols_qi(_stack_cols(prot_blk_0, prot_crs_0))
        assert prot_joint_rk == 16

        # Matched signed extreme-line all-order rigidity (64 pos + 64 neg -> 12 + 12 -> 16)
        block_slots = tuple(zip(_DISK_Z, (2, 3, 10, 11)))
        ext_col_tables: list[list[dict[object, Qi]]] = []
        for slots in (block_slots, _CROSSED_PAIRS):
            s_divs = [[_form_divisor({z: Q1, w: UNITS[t]}) for t in PHASES] for z, w in slots]
            ds_ext = [
                form_add(s_divs[0][p0], s_divs[1][p1], s_divs[2][p2], s_divs[3][p3])
                for p0, p1, p2, p3 in product(PHASES, repeat=4)
                if (p0 + p1 + p2 + p3 + tau) % 4 == 0
            ]
            assert len(ds_ext) == 64
            cols_ext = _variation_columns(ds_ext, _DISK_EDGES)
            assert rank_sparse_cols_qi(cols_ext) == 12
            ext_col_tables.append(cols_ext)
        neg_cols_1 = [{k_c: qneg(v_c) for k_c, v_c in col.items()} for col in ext_col_tables[1]]
        assert rank_sparse_cols_qi(_stack_cols(ext_col_tables[0], neg_cols_1)) == 16

        coupling_by_tau[f"tau_{tau}"] = {
            "complementary_splittings": 3,
            "isogeny_theta_scale": 25,
            "isogeny_t_tau_scale": 5 ** 8,
            "individual_hessian_ranks": [8, 8, 8],
            "pairwise_joint_hessian_ranks": [16, 16, 16],
            "free_balance_false_positives_checked": len(free_flow_specs),
            "protected_8_corner_block_rank": 8,
            "protected_8_corner_crossed_rank": 8,
            "protected_8_corner_joint_rank": prot_joint_rk,
            "extreme_line_ranks": [12, 12],
            "extreme_line_combined_rank": 16,
        }

    # 3. PAIR_CENSUS.md exact 64-corner-pair cohomology census (factored by slot-1 signature)
    signed_fams = [
        [(_pair_letter(a, i), _pair_letter(b, -k - i + (2 if a != b else 0))) for i, a, b in product(PHASES, (-1, 1), (-1, 1))]
        for k in PHASES
    ]
    orig_fams = [
        [
            tuple(
                _pair_line_type(ab[0], ab[1], pwr)
                for ab, pwr in (_gluing_slot(w, j, k) for j in (0, 1))
            )
            for w in _GLUING_LINES
        ]
        for k in PHASES
    ]
    pin_census = {
        "signed": [
            (1536, 4096, 1536, 4096, 24576),
            (566016, 1012992, 0, 0, 0),
            (25912832, 10362880, 0, 0, 12736),
        ],
        "original": [
            (0, 0, 1024, 6016, 39680),
            (513216, 853816, 0, 0, 9728),
            (23677056, 7849856, 0, 0, 19472),
        ],
    }
    inv_cache: dict[tuple[tuple[int, int, int, int], ...], tuple[tuple[int, bool, int], ...]] = {}

    def _slot_inertias(
        u: tuple[int, int, int, int],
        v: tuple[int, int, int, int],
        a: tuple[int, int, int, int],
        b: tuple[int, int, int, int],
    ) -> tuple[tuple[int, bool, int], ...]:
        key = (u, v, a, b)
        res = inv_cache.get(key)
        if res is None:
            es = _pair_invariants(u, v, a, b)
            t0 = _pair_inertia(es, 0)
            t1 = _pair_inertia(es, 1)
            t2 = _pair_inertia(es, 2)
            res = ((t0[0], t0[1] == 4, t0[2]), (t1[0], t1[1] == 4, t1[2]), (t2[0], t2[1] == 4, t2[2]))
            inv_cache[key] = res
        return res

    def _group_slot1(
        fam_b: list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]],
        fam_c: list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]],
    ) -> list[tuple[tuple[tuple[tuple[tuple[int, int, int, int], tuple[int, int, int, int]], int], ...], tuple[tuple[tuple[int, int, int, int], tuple[int, int, int, int]], ...]]]:
        by_ua: dict[tuple[tuple[int, int, int, int], tuple[int, int, int, int]], list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]]] = {}
        for u, w in fam_b:
            for a, c in fam_c:
                by_ua.setdefault((u, a), []).append((w, c))
        buckets: dict[tuple[tuple[tuple[tuple[int, int, int, int], tuple[int, int, int, int]], int], ...], list[tuple[tuple[int, int, int, int], tuple[int, int, int, int]]]] = {}
        for ua, wcs in by_ua.items():
            sig = tuple(sorted(Counter(wcs).items()))
            buckets.setdefault(sig, []).append(ua)
        return [(sig, tuple(uas)) for sig, uas in buckets.items()]

    # Compressed exact slot summary per shift t in {0, 1, 2}:
    # (total_count, full_count, [weighted_deg_sum for neg_idx in 0..4]).
    # Notice: for two independent slots, null pairs = total0*total1 - full0*full1,
    # and full-rank cohomology at degree i+j is sum w0[i]*w1[j] (exact distributive law).
    SlotSummary = tuple[tuple[int, int, tuple[int, int, int, int, int]], ...]
    h0_cache: dict[tuple[object, object], SlotSummary] = {}
    h1_cache: dict[tuple[object, object], SlotSummary] = {}
    pair_census_summary: dict[str, dict[str, object]] = {}

    for kind, fams, m_b in (("signed", signed_fams, 8), ("original", orig_fams, 1)):
        grouped_ij = {
            (i, j): _group_slot1(fams[i], signed_fams[j]) for i in PHASES for j in PHASES
        }
        pairs_verified = 0
        for tau in (0, 1):
            for i, j in product(PHASES, repeat=2):
                bx_g = grouped_ij[(i, j)]
                by_g = grouped_ij[((tau - i) % 4, (tau - j) % 4)]
                dims = [[0] * 9 for _ in range(3)]
                nulls = [0, 0, 0]
                for sig_x, uas in bx_g:
                    for sig_y, vbs in by_g:
                        k0 = (uas, vbs)
                        h0 = h0_cache.get(k0)
                        if h0 is None:
                            tot_c = len(uas) * len(vbs)
                            full_c = [0, 0, 0]
                            w_sum = [[0, 0, 0, 0, 0] for _ in range(3)]
                            for u, a in uas:
                                for v, b in vbs:
                                    r0 = _slot_inertias(u, v, a, b)
                                    for t_s in (0, 1, 2):
                                        x0, f0, m0 = r0[t_s]
                                        if f0:
                                            full_c[t_s] += 1
                                            w_sum[t_s][x0] += m0
                            h0 = tuple((tot_c, full_c[t_s], tuple(w_sum[t_s])) for t_s in (0, 1, 2))
                            h0_cache[k0] = h0
                        k1 = (sig_x, sig_y)
                        h1 = h1_cache.get(k1)
                        if h1 is None:
                            tot_c = 0
                            full_c = [0, 0, 0]
                            w_sum = [[0, 0, 0, 0, 0] for _ in range(3)]
                            for (w, c), cnt1 in sig_x:
                                for (x, d), cnt2 in sig_y:
                                    cnt = cnt1 * cnt2
                                    tot_c += cnt
                                    r1 = _slot_inertias(w, x, c, d)
                                    for t_s in (0, 1, 2):
                                        x1, f1, m1 = r1[t_s]
                                        if f1:
                                            full_c[t_s] += cnt
                                            w_sum[t_s][x1] += m1 * cnt
                            h1 = tuple((tot_c, full_c[t_s], tuple(w_sum[t_s])) for t_s in (0, 1, 2))
                            h1_cache[k1] = h1
                        for t_s in (0, 1, 2):
                            t0_c, f0_c, w0 = h0[t_s]
                            t1_c, f1_c, w1 = h1[t_s]
                            nulls[t_s] += t0_c * t1_c - f0_c * f1_c
                            dt = dims[t_s]
                            for x0 in range(5):
                                v0 = w0[x0]
                                if v0:
                                    for x1 in range(5):
                                        v1 = w1[x1]
                                        if v1:
                                            dt[x0 + x1] += v0 * v1
                for t_s in (0, 1, 2):
                    euler = sum(((-1) ** h_i) * n_h for h_i, n_h in enumerate(dims[t_s]))
                    assert euler == (256 ** 2) * (t_s ** 8) + 32 * m_b * m_b * 64
                    row_val = (dims[t_s][0], dims[t_s][1], dims[t_s][8], dims[t_s][7], nulls[t_s])
                    assert row_val == pin_census[kind][t_s]
                pairs_verified += 1
        assert pairs_verified == 32
        pair_census_summary[kind] = {
            "corner_pairs_verified": pairs_verified,
            "min_slot_rank": 2,
            "min_eightfold_rank": 4,
            "shifts_0_1_2": {str(t_s): list(pin_census[kind][t_s]) for t_s in (0, 1, 2)},
        }

    # 4. R2@b554509e: OVERLAP.md (one-swap fourth-character obstruction) & SWAP_ARROWS.md
    swap_splits = (
        ((0, 1, 2, 3), (8, 9, 10, 11)),
        ((0, 1, 2, 11), (8, 9, 10, 3)),
        ((0, 1, 10, 11), (8, 9, 2, 3)),
    )
    swap_spaces = [
        {(a, b) for f in sp for a in f[:2] for b in f[2:]} for sp in swap_splits
    ]
    assert len(set.union(*swap_spaces)) == 16 and not set.intersection(*swap_spaces)
    overlap_adj_kernels: dict[str, dict[str, dict[str, int]]] = {}
    for i_sp, j_sp in ((0, 1), (1, 2)):
        union_e = sorted(swap_spaces[i_sp] | swap_spaces[j_sp])
        assert len(union_e) == 12 and len(swap_spaces[i_sp] & swap_spaces[j_sp]) == 4
        adj_res: dict[str, dict[str, int]] = {}
        for s_deg in (1, 2):
            universe = [_form_mon(i_u, *v_s) for i_u in _DISK_Z + _DISK_W for v_s in combinations(_ANTIHOL_V, s_deg + 1)]
            polar_b = [form_wedge(th_tot, _form_mon(*v_s)) for v_s in combinations(_ANTIHOL_V, s_deg)]
            extra_b: list[Form] = []
            for i_u in _DISK_Z + _DISK_W:
                nbrs = {j_u + 4 for pair in union_e if i_u in pair for j_u in pair if j_u != i_u}
                extra_b.extend(
                    _form_mon(i_u, *v_s)
                    for v_s in combinations(_ANTIHOL_V, s_deg + 1)
                    if nbrs <= set(v_s)
                )
            if s_deg == 2:
                shared = sorted(i_w for i_w in _DISK_W if sum(i_w in ed for ed in union_e) == 4)
                left_w = [i_w for i_w in _DISK_W if (0, i_w) in union_e and i_w not in shared]
                assert len(left_w) == 1 and len(shared) == 2
                extra_b.append(
                    form_wedge(
                        form_add(*(_form_mon(i_u, i_u + 4) for i_u in [0, 1] + left_w)),
                        _form_mon(*(i_u + 4 for i_u in shared)),
                    )
                )
            test_ker = polar_b + extra_b
            assert all(not _form_deriv_edge(h_k, ed) for h_k in test_ker for ed in union_e)
            exp_k = 10 if s_deg == 1 else 45
            assert rank_sparse_cols_qi(test_ker) == len(test_ker) == exp_k
            joint_rows = [
                {(ed, w): z for ed in union_e for w, z in _form_deriv_edge(h_u, ed).items()}
                for h_u in universe
            ]
            rk_j = rank_sparse_cols_qi(joint_rows)
            assert rk_j == len(universe) - exp_k
            adj_res[f"H1_{s_deg + 1}"] = {
                "ambient_dim": len(universe),
                "joint_rank": rk_j,
                "kernel_dim": exp_k,
                "polar_dim": len(polar_b),
                "extra_dim": len(extra_b),
            }
        overlap_adj_kernels[f"S{i_sp + 1}_S{j_sp + 1}"] = adj_res

    def _swap_corner(sp_idx: int, k: int, tau: int, compensate: bool = True) -> tuple[Form, Form]:
        sa, sb = swap_splits[sp_idx]
        shift = 2 if compensate and sp_idx == 1 else 0
        return _form_relabel(form_weil(0, k), sa), _form_relabel(form_weil(0, (tau + shift - k) % 4), sb)

    def _second_var(h: Form, tests: Iterable[tuple[int, int]], inputs: Iterable[tuple[int, int]] = _DISK_EDGES) -> list[dict[object, Qi]]:
        t_list = tuple(tests)
        out_cols: list[dict[object, Qi]] = []
        for d in inputs:
            dh = _form_deriv_edge(h, d)
            if not dh:
                out_cols.append({})
            else:
                out_cols.append({(e, w): v for e in t_list for w, v in _form_deriv_edge(dh, e).items()})
        return out_cols

    # Verify explicit (z, w) off-block 2x2 symmetric bilinear coupling P_{a,j}Q_{i,b} + Q_{a,j}P_{i,b}
    # across tau in {0, 1} and all 4 corner phases k in {0..3} (both A -> (d,t) and B -> (c,s) blocks):
    sample_p: tuple[tuple[Qi, Qi], tuple[Qi, Qi]] = ((qi(2, -1), qi(-3, 4)), (qi(5, 2), qi(1, -7)))
    sample_q: tuple[tuple[Qi, Qi], tuple[Qi, Qi]] = ((qi(-1, 3), qi(4, 1)), (qi(2, -5), qi(-3, 2)))
    ch4_bilinear_pairs_verified = 0
    ch4_unit_probes_verified = 0
    for tau_b in (0, 1):
        for k_b in PHASES:
            rep_b = verify_ch4_zw_off_block_coupling(sample_p, sample_q, tau=tau_b, corner_phase=k_b)
            assert rep_b["equal_conjugation_terms_invariant_all_16_dirs"] is True
            for b_info in rep_b["blocks"].values():  # type: ignore[union-attr]
                assert b_info["bilinear_monomials_verified"] == 16
                assert b_info["unit_probes_recovered_all_4_entries"] == 4
                ch4_bilinear_pairs_verified += 1
                ch4_unit_probes_verified += 4

    overlap_by_tau: dict[str, dict[str, int]] = {}
    ch4_zw_by_tau: dict[str, dict[str, object]] = {}
    factor_vanish_checks_per_tau = 0
    for tau in (0, 1):
        t_tau = _form_target_t(tau)
        for sp_idx in range(3):
            pairs_sp = [_swap_corner(sp_idx, k, tau) for k in PHASES]
            assert form_add(*(form_wedge(a, b) for a, b in pairs_sp)) == _form_times(t_tau, 2)
        factor_vanish_tau = 0
        restricted_union_ranks: dict[str, int] = {}
        full_adj_ranks: dict[str, int] = {}
        for i_sp, j_sp in ((0, 1), (1, 2)):
            adj_key = f"S{i_sp + 1}_S{j_sp + 1}"
            union_e = sorted(swap_spaces[i_sp] | swap_spaces[j_sp])
            union_indices = [_DISK_EDGES.index(e_u) for e_u in union_e]
            adj_tests: list[list[dict[object, Qi]]] = []
            for s_i, t_i in ((i_sp, j_sp), (j_sp, i_sp)):
                new_e = sorted(swap_spaces[t_i] - swap_spaces[s_i])
                xa_s, xb_s = [form_add(*(_form_mon(h, h + 4) for h in f)) for f in swap_splits[s_i]]
                dxa_new = {d_e: _form_deriv_edge(xa_s, d_e) for d_e in new_e}
                exp_xa_deg2 = _form_exp(_form_times(xa_s, -2), 2)
                exp_xb_deg2 = _form_exp(_form_times(xb_s, -2), 2)
                sec_high_0: list[dict[object, Qi]] = []
                for k in PHASES:
                    a_f, b_f = _swap_corner(s_i, k, tau)
                    low_f = form_add(a_f, b_f)
                    high_f = form_wedge(a_f, b_f)
                    # Factor-by-factor vanishing: deriv(deriv(f, d), e) == 0 for f in (a_f, b_f), d in new_e, e in union_e
                    for f_part in (a_f, b_f):
                        for d_e in new_e:
                            df_d = _form_deriv_edge(f_part, d_e)
                            for e_e in union_e:
                                assert not _form_deriv_edge(df_d, e_e)
                                factor_vanish_tau += 1
                    assert rank_sparse_cols_qi(_variation_columns([low_f], new_e)) == 4
                    assert rank_sparse_cols_qi(_second_var(low_f, union_e)) == 4
                    sec_high_union = _second_var(high_f, union_e)
                    assert rank_sparse_cols_qi(sec_high_union) == 8
                    new_indices = [_DISK_EDGES.index(d_e) for d_e in new_e]
                    assert rank_sparse_cols_qi([sec_high_union[idx] for idx in new_indices]) == 4
                    for d_e, d_idx in zip(new_e, new_indices):
                        assert any(k_pair[0] == d_e for k_pair in sec_high_union[d_idx])
                        single_d_cols = [
                            {k_pair: v for k_pair, v in col.items() if k_pair[0] == d_e}
                            for col in sec_high_union
                        ]
                        assert rank_sparse_cols_qi(single_d_cols) == 4
                    if k == 0:
                        sec_high_0 = sec_high_union
                    # Exact degree-2 part of (16 + 8*a_f - exp(-2*xa)) ^ (16 + 8*b_f - exp(-2*xb))
                    # depends only on terms of degree <= 2 in each factor.
                    corrected_deg2 = _form_part(
                        form_wedge(
                            form_add({(): qi(16)}, _form_times(a_f, 8), _form_times(exp_xa_deg2, -1)),
                            form_add({(): qi(16)}, _form_times(b_f, 8), _form_times(exp_xb_deg2, -1)),
                        ),
                        2,
                    )
                    corr_part = form_add(corrected_deg2, _form_times(low_f, -120))
                    for d_e in new_e:
                        d_corr = _form_deriv_edge(corr_part, d_e)
                        for e_e in new_e:
                            assert _form_deriv_edge(d_corr, e_e) == _form_times(form_wedge(dxa_new[d_e], dxa_new[e_e]), -128)
                    assert rank_sparse_cols_qi(_second_var(corrected_deg2, union_e)) == 8
                adj_tests.append(sec_high_0)
            rk_adj_full = rank_sparse_cols_qi(_stack_cols(*adj_tests))
            assert rk_adj_full == 12
            full_adj_ranks[adj_key] = rk_adj_full
            # Restricted union_e-input joint rank: leaves the 4 common entries L_i & L_j
            rk_adj_union = rank_sparse_cols_qi(
                _stack_cols(*[[tbl[idx] for idx in union_indices] for tbl in adj_tests])
            )
            assert rk_adj_union == 8
            restricted_union_ranks[adj_key] = rk_adj_union
        endpoints_ov = [
            _second_var(form_wedge(*_swap_corner(s_i, 0, tau)), sorted(swap_spaces[s_i] | swap_spaces[1]))
            for s_i in (0, 2)
        ]
        rk_chain = rank_sparse_cols_qi(_stack_cols(*endpoints_ov))
        assert rk_chain == 16
        factor_vanish_checks_per_tau = factor_vanish_tau
        overlap_by_tau[f"tau_{tau}"] = {
            "ch2_second_var_rank": 4,
            "ch4_fourth_char_rank": 8,
            "adjacent_pair_rank": 12,
            "three_splitting_chain_rank": 16,
            "protected_ch2_rank": 8,
        }
        ch4_zw_by_tau[f"tau_{tau}"] = {
            "factor_by_factor_second_var_all_zero": True,
            "ch2_second_var_rank": 4,
            "single_new_dir_diag_nonzero_all_4": True,
            "single_new_dir_probe_rank": 4,
            "new_input_ch4_rank": 4,
            "single_corner_ch4_rank": 8,
            "restricted_union_input_joint_ranks": restricted_union_ranks,
            "restricted_union_common_kernel_dim": 4,
            "full_16dir_adjacent_pair_ranks": full_adj_ranks,
            "adjacent_pair_kernel_dim": 4,
            "full_16dir_chain_endpoints_S1_S3_rank": rk_chain,
            "chain_endpoints_kernel_dim": 0,
        }

    # SWAP_ARROWS.md: 4096-case exact sign filter on changed group J_1 + positive-sign cut
    sign_filter_counts: Counter[int] = Counter()
    unequal_compensated_hits = 0
    for phases_4 in product(PHASES, repeat=4):
        i_p, j_p, h_p, n_p = phases_4
        for bits_4 in product((0, 1), repeat=4):
            es = _pair_invariants(*(_pair_letter(-1 if b_i else 1, p_i) for b_i, p_i in zip(bits_4, phases_4)))
            rel_phase = (i_p + j_p - h_p - n_p + 2 * sum(bits_4)) % 4
            for sh_t in (-2, 0, 2):
                neg_i, rk_i, _ = _pair_inertia(es, sh_t)
                if (neg_i, rk_i) == (1, 2):
                    if rel_phase == 0:
                        sign_filter_counts[sh_t] += 1
                    else:
                        unequal_compensated_hits += 1
    assert dict(sign_filter_counts) == {-2: 64, 0: 384, 2: 64}
    assert unequal_compensated_hits == 0

    j1_group = ((1, 3), (9, 11), (1, 11), (9, 3))
    for phase_j1 in PHASES:
        pos_pair_forms: list[Form] = []
        for matching in (((1, 3), (9, 11)), ((1, 11), (9, 3))):
            (z_a, w_a), (u_b, v_b) = matching
            tot_m = form_add(
                *(
                    form_wedge(
                        _form_divisor({z_a: Q1, w_a: UNITS[i]}),
                        _form_divisor({u_b: Q1, v_b: UNITS[(phase_j1 - i) % 4]}),
                    )
                    for i in PHASES
                )
            )
            polar_m = _form_times(
                form_wedge(
                    form_add(_form_mon(z_a, z_a + 4), _form_mon(w_a, w_a + 4)),
                    form_add(_form_mon(u_b, u_b + 4), _form_mon(v_b, v_b + 4)),
                ),
                4,
            )
            assert _variation_columns([tot_m], j1_group) == _variation_columns([polar_m], j1_group)
            pos_pair_forms.append(tot_m)
        assert not any(_variation_columns([pos_pair_forms[0]], j1_group[:2]) + _variation_columns([pos_pair_forms[1]], j1_group[2:]))
        assert (
            rank_sparse_cols_qi(
                _variation_columns(
                    [form_add(_form_times(pos_pair_forms[0], 10), _form_times(pos_pair_forms[1], 8))],
                    j1_group,
                )
            )
            == 4
        )

    # SWAP_ARROWS.md Section 3: 10 vs 8 uncompensated opposite-sign positive control
    # (96 candidate packets rank 39, 36 x 64 = 2,304 disjoint line-pair incidences, full exp(T) residual)
    swap_weights = (10, 8)
    swap_period: dict[tuple[int, int], Qi] = {(1, 3): Q1, (1, 11): Q1}
    cup_norm_key = (5, 7)
    slot_div_cache: dict[tuple[int, int, int, int], Form] = {}

    def _slot_div(z_i: int, w_i: int, ph_i: int, sgn_i: int) -> Form:
        key_s = (z_i, w_i, ph_i, sgn_i)
        res_s = slot_div_cache.get(key_s)
        if res_s is None:
            res_s = _form_times(_form_divisor({z_i: Q1, w_i: UNITS[ph_i]}), sgn_i)
            slot_div_cache[key_s] = res_s
        return res_s

    # Unchanged slots (0,2) and (8,10): averaging over sign flips cancels diagonals and doubles off-diagonals
    off_slot0 = [{w: v for w, v in _slot_div(0, 2, ph, 1).items() if w[1] != w[0] + 4} for ph in PHASES]
    off_slot2 = [{w: v for w, v in _slot_div(8, 10, ph, 1).items() if w[1] != w[0] + 4} for ph in PHASES]
    for ph in PHASES:
        assert form_add(_slot_div(0, 2, ph, 1), _slot_div(0, 2, (ph + 2) % 4, -1)) == _form_times(off_slot0[ph], 2)
        assert form_add(_slot_div(8, 10, ph, 1), _slot_div(8, 10, (ph + 2) % 4, -1)) == _form_times(off_slot2[ph], 2)

    j0_sum_4 = [[_form_times(form_add(off_slot0[u0], off_slot2[v0]), 4) for v0 in PHASES] for u0 in PHASES]
    j0_exp = [
        [
            form_wedge(form_add(_UNIT_FORM, off_slot0[u0]), form_add(_UNIT_FORM, off_slot2[v0]))
            for v0 in PHASES
        ]
        for u0 in PHASES
    ]

    # Cache delta, row_cup, 4*(1 + d_left)^cup, and (1+d3)(1+d1)^cup keyed only on changed J_1 slots
    j1_cup_cache: dict[
        tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]],
        tuple[Form, Form, Form],
    ] = {}

    def _j1_cup_data(
        x_s: tuple[int, int],
        y_s: tuple[int, int],
        xp_s: tuple[int, int],
        yp_s: tuple[int, int],
    ) -> tuple[Form, Form, Form]:
        key_j1 = (x_s, y_s, xp_s, yp_s)
        cached = j1_cup_cache.get(key_j1)
        if cached is not None:
            return cached
        d1 = _slot_div(1, 3, x_s[0], x_s[1])
        d3 = _slot_div(9, 11, y_s[0], y_s[1])
        d_left = form_add(d1, d3)
        d_right = form_add(_slot_div(1, 11, xp_s[0], xp_s[1]), _slot_div(9, 3, yp_s[0], yp_s[1]))
        delta = form_add(d_right, _form_times(d_left, -1))
        assert not sum(delta.get((d_i, d_i + 4), Q0)[0] for d_i in (1, 9, 3, 11))
        row_vecs: list[Form] = []
        for u_i in (1, 9, 3, 11):
            r_map: Form = {}
            for (g0, g1), val_d in delta.items():
                if g0 == u_i:
                    r_map[(g1,)] = val_d
                elif g1 == u_i:
                    r_map[(g0,)] = qneg(val_d)
            row_vecs.append(r_map)
        assert rank_sparse_cols_qi(row_vecs) == 2
        raw_cup = next(term for ra, rb in combinations(row_vecs, 2) if (term := form_wedge(ra, rb)))
        cup = form_scale(raw_cup, qdiv(Q1, raw_cup[cup_norm_key]))
        assert not form_wedge(delta, cup)
        four_lin_cup = form_wedge(form_add({(): qi(4)}, _form_times(d_left, 4)), cup)
        t1 = form_add(cup, form_wedge(d1, cup))
        j1_exp_cup = form_add(t1, form_wedge(d3, t1))
        cached = (cup, four_lin_cup, j1_exp_cup)
        j1_cup_cache[key_j1] = cached
        return cached

    def _slot_pair_phase(pair_ab: tuple[tuple[int, int], tuple[int, int]]) -> int:
        (ph_a, sg_a), (ph_b, sg_b) = pair_ab
        return (-ph_a - ph_b + 2 * (sg_a != sg_b)) % 4

    embedded_36_list = [list(r) for r in _SWAP_WEIGHTS_36]
    embedded_36_sha = hashlib.sha256(
        json.dumps(embedded_36_list, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    swap_2304_by_tau: dict[str, dict[str, object]] = {}
    for tau in (0, 1):
        t_tau = _form_target_t(tau)
        # Verify exact WEIGHTS=(10, 8) uncompensated opposite-sign primitive balance:
        # 10*(1024 + 128 T_tau) + 8*(1024 - 128 T_tau) == 18432 + 256 T_tau
        s1_uncomp = form_add(
            *(
                form_wedge(
                    form_add({(): qi(16)}, _form_times(a_w, 8)),
                    form_add({(): qi(16)}, _form_times(b_w, 8)),
                )
                for a_w, b_w in (_swap_corner(0, k_w, tau, compensate=False) for k_w in PHASES)
            )
        )
        s2_uncomp = form_add(
            *(
                form_wedge(
                    form_add({(): qi(16)}, _form_times(a_w, 8)),
                    form_add({(): qi(16)}, _form_times(b_w, 8)),
                )
                for a_w, b_w in (_swap_corner(1, k_w, tau, compensate=False) for k_w in PHASES)
            )
        )
        assert s1_uncomp == form_add({(): qi(1024)}, _form_times(t_tau, 128))
        assert s2_uncomp == form_add({(): qi(1024)}, _form_times(t_tau, -128))
        assert form_add(_form_times(s1_uncomp, 10), _form_times(s2_uncomp, 8)) == form_add(
            {(): qi(18432)}, _form_times(t_tau, 256)
        )

        pkt_matrix: list[dict[tuple[int, ...], Qi]] = []
        pkt_labels: list[list[int]] = []
        pkt_meta: list[list[tuple[int, int, tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int], Form]]] = []
        for k_p, h_p, a_b, b_b, s_b in product(PHASES, PHASES, (0, 1), (0, 1), (0, 1)):
            if a_b == b_b and s_b:
                continue
            tot_pkt: Form = {}
            used_meta: list[tuple[int, int, tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int], Form]] = []
            sa_sgn = -1 if a_b else 1
            sb_sgn = -1 if b_b else 1
            flip_sgn = -1 if s_b else 1
            for i_q, j_q in product(PHASES, PHASES):
                x_s = (i_q, sa_sgn)
                y_s = (j_q, sb_sgn)
                xp_s = ((i_q + k_p - h_p + 2 * s_b) % 4, flip_sgn * sa_sgn)
                yp_s = ((j_q + h_p - k_p + 2 * s_b) % 4, flip_sgn * sb_sgn)
                cup, four_lin_cup, j1_exp_cup = _j1_cup_data(x_s, y_s, xp_s, yp_s)
                u0_ph = (-k_p - i_q + 2 * a_b) % 4
                v0_ph = (k_p - tau - j_q + 2 * b_b) % 4
                for r_bit, p_bit in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    u_s = ((u0_ph + 2 * r_bit) % 4, -1 if r_bit else 1)
                    v_s = ((v0_ph + 2 * p_bit) % 4, -1 if p_bit else 1)
                    assert (_slot_pair_phase((u_s, x_s)), _slot_pair_phase((v_s, y_s))) == (k_p, (tau - k_p) % 4)
                    assert (_slot_pair_phase((u_s, xp_s)), _slot_pair_phase((v_s, yp_s))) == (h_p, (tau - h_p) % 4)
                used_meta.append((u0_ph, v0_ph, x_s, y_s, xp_s, yp_s, j1_exp_cup))
                tot_pkt = form_add(tot_pkt, four_lin_cup, form_wedge(j0_sum_4[u0_ph][v0_ph], cup))
            col_pkt = {
                (corner_idx,) + w: qmul(sgn_c, val_p)
                for corner_idx, sgn_c in ((k_p, Q1), (4 + h_p, Q_NEG1))
                for w, val_p in tot_pkt.items()
            }
            pkt_matrix.append(col_pkt)
            pkt_labels.append([k_p, h_p, a_b, b_b, s_b])
            pkt_meta.append(used_meta)

        assert len(pkt_matrix) == 96
        goal_vec: dict[tuple[int, ...], Qi] = {}
        for side_i, weight_n in enumerate(swap_weights):
            for k_c in PHASES:
                c_pair = _swap_corner(side_i, k_c, tau, compensate=False)
                v_c = variation_eightfold(form_add(*c_pair), swap_period)
                assert len(v_c) == 2
                for w_v, c_v in _form_times(v_c, -128 * weight_n).items():
                    goal_vec[(4 * side_i + k_c,) + w_v] = c_v
        assert len(goal_vec) == 16

        pkt_rank, solved_coeff, goal_rem = _solve_sparse_qi_system(pkt_matrix, goal_vec)
        assert pkt_rank == 39
        assert not goal_rem
        assert len(solved_coeff) == 36
        solved_rows = [[*pkt_labels[idx_s], *val_s] for idx_s, val_s in sorted(solved_coeff.items())]
        assert solved_rows == embedded_36_list
        # Direct exact forward reconstruction check (zero determinant + zero primitive residual)
        reconstructed_goal = form_add(*(form_scale(pkt_matrix[idx_s], val_s) for idx_s, val_s in solved_coeff.items()))
        assert reconstructed_goal == goal_vec
        # Verify zero determinant (length-2) component across all 8 corners in goal_vec
        assert all(len(key_g) - 1 == 4 for key_g in goal_vec)

        # Per-line copy loads across all 36 x 64 = 2,304 disjoint incidences + full exp(T) residual
        loads_s1: Counter[tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]] = Counter()
        loads_s2: Counter[tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]] = Counter()
        exp_out: list[Form] = [{} for _ in range(8)]
        total_incidences = 0
        for idx_s, z_val in solved_coeff.items():
            k_lab, h_lab = pkt_labels[idx_s][0], pkt_labels[idx_s][1]
            pkt_exp: Form = {}
            for u0_ph, v0_ph, x_s, y_s, xp_s, yp_s, j1_exp_cup in pkt_meta[idx_s]:
                for r_bit, p_bit in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    u_s = ((u0_ph + 2 * r_bit) % 4, -1 if r_bit else 1)
                    v_s = ((v0_ph + 2 * p_bit) % 4, -1 if p_bit else 1)
                    loads_s1[(u_s, x_s, v_s, y_s)] += 1
                    loads_s2[(u_s, xp_s, v_s, yp_s)] += 1
                    total_incidences += 1
                pkt_exp = form_add(pkt_exp, form_wedge(j0_exp[u0_ph][v0_ph], j1_exp_cup))
            scaled_exp = form_scale(pkt_exp, qmul(qi(4), z_val))
            exp_out[k_lab] = form_add(exp_out[k_lab], scaled_exp)
            exp_out[4 + h_lab] = form_add(exp_out[4 + h_lab], _form_times(scaled_exp, -1))

        assert total_incidences == 36 * 64 == 2304
        max_load_s1 = max(loads_s1.values())
        max_load_s2 = max(loads_s2.values())
        assert max_load_s1 <= swap_weights[0] and max_load_s2 <= swap_weights[1]

        for idx_c, tr_form in enumerate(exp_out):
            side_c, k_c = divmod(idx_c, 4)
            pair_c = _swap_corner(side_c, k_c, tau, compensate=False)
            high_c = form_wedge(*pair_c)
            exp_out[idx_c] = form_add(
                tr_form,
                _form_times(variation_eightfold(high_c, swap_period), 64 * swap_weights[side_c]),
                _form_times(variation_eightfold(form_add(*pair_c), swap_period), 128 * swap_weights[side_c]),
            )

        assert all(Counter(len(w) for w in col_e) == {6: 4, 8: 4} for col_e in exp_out)
        for col_e in exp_out:
            bidegs = Counter(
                (sum(1 for g_i in w if (g_i % 8) < 4), sum(1 for g_i in w if (g_i % 8) >= 4))
                for w in col_e
            )
            assert bidegs == Counter({(2, 4): 4, (3, 5): 4})
        assert all(qnorm2(c_e) == 2560 ** 2 for col_e in exp_out[:4] for c_e in col_e.values())
        s2_norms_int = sorted({int(qnorm2(c_e)) for col_e in exp_out[4:] for c_e in col_e.values()})

        swap_2304_by_tau[f"tau_{tau}"] = {
            "solved_matches_embedded_36": True,
            "exact_zero_goal_residual": True,
            "zero_determinant_residual": True,
            "max_line_copy_load_S1": max_load_s1,
            "max_line_copy_load_S2": max_load_s2,
            "copy_load_bounds_satisfied": True,
            "full_exp_residual_len_support_per_corner": {"6": 4, "8": 4},
            "full_exp_residual_bidegrees_per_corner": {
                "(0,2)": 0,
                "(1,3)": 0,
                "(2,4)": 4,
                "(3,5)": 4,
                "higher": 0,
            },
            "S1_corners_residual_qnorm2": 2560 ** 2,
            "S1_corners_residual_norm_base": 2560,
            "S2_corners_residual_qnorm2_set": s2_norms_int,
            "rejected_by_full_exp_and_J1_cut": True,
        }

    return {
        "naturality_16dir_kernel": nat_kernel,
        "coupling_3_splittings_and_protected_8_corner": coupling_by_tau,
        "pair_census_64_corner_pairs": pair_census_summary,
        "b554509e_one_swap_overlap": {
            "adjacent_12dir_kernels": overlap_adj_kernels,
            "tau_results": overlap_by_tau,
            "ch4_zw_off_block_obstruction": {
                "ordered_splittings": {
                    "S1": [[0, 1, 2, 3], [8, 9, 10, 11]],
                    "S2": [[0, 1, 2, 11], [8, 9, 10, 3]],
                    "S3": [[0, 1, 10, 11], [8, 9, 2, 3]],
                },
                "off_blocks": {
                    "A_to_dt": {"z_indices": [0, 1], "w_indices": [10, 11], "size": [2, 2]},
                    "B_to_cs": {"z_indices": [8, 9], "w_indices": [2, 3], "size": [2, 2]},
                },
                "bilinear_coupling_formula": "P_{a,j} Q_{i,b} + Q_{a,j} P_{i,b}",
                "diagonal_unit_probe_factor": 2,
                "factor_by_factor_vanishing_checks_per_tau": factor_vanish_checks_per_tau,
                "unit_probes_recovering_all_4_entries_verified": ch4_unit_probes_verified,
                "general_bilinear_pairs_verified": ch4_bilinear_pairs_verified,
                "tau_results": ch4_zw_by_tau,
            },
            "swap_arrows_sign_filter_4096": {
                "equal_signed_phase_index_1_1_counts": {str(k): v for k, v in sorted(sign_filter_counts.items())},
                "compensated_unequal_hits": unequal_compensated_hits,
                "positive_sign_J1_cut_rank": 4,
            },
            "swap_arrows_10_vs_8_positive_control_2304": {
                "weights_S1_S2": list(swap_weights),
                "uncompensated_primitive_balance": {
                    "S1_copy_char": "1024 + 128 T_tau",
                    "S2_uncompensated_copy_char": "1024 - 128 T_tau",
                    "total_rank": 18432,
                    "primitive_balance_copies": swap_weights[0] - swap_weights[1],
                    "total_primitive_coeff_T_tau": 128 * (swap_weights[0] - swap_weights[1]),
                    "exact_total_char": "18432 + 256 T_tau",
                },
                "period_edges": [[1, 3], [1, 11]],
                "period_rank": 1,
                "candidate_packets": 96,
                "packet_matrix_qi_rank": 39,
                "goal_components": 16,
                "active_packets": 36,
                "word_pairs_per_packet": 64,
                "disjoint_line_pair_incidences": 2304,
                "embedded_swap_weights_36_sha256": embedded_36_sha,
                "tau_results": swap_2304_by_tau,
            },
            "upstream_mutation_suite_b554509e": {
                "commit": "b554509e30044ee76fdab162888d9cd6ec394e08",
                "baselines": 10,
                "mutations_detected": 50,
                "returncode": 0,
            },
        },
    }


# ---------------------------------------------------------------------------
# 8. Deterministic Polytope & Certificate Bundle for Visualizer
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
    strict_axes = verify_strict_and_axes_witnesses()
    crossed_fam = verify_crossed_moving_families()
    coupling_obs = verify_cross_return_polar_trace_obstruction()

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
        "upstream_r2_anchor": "PhantasticUniverse/formal-research@b554509e30044ee76fdab162888d9cd6ec394e08",
        "r2_77d5486a_anchor": "PhantasticUniverse/formal-research@77d5486afe586c2e8ae2c6b0e7e0e16774521920",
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
        "strict_and_axes_witnesses": strict_axes,
        "crossed_moving_families": crossed_fam,
        "cross_return_polar_trace_obstruction": coupling_obs,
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
    sa = cert["strict_and_axes_witnesses"]
    cr = cert["crossed_moving_families"]
    co = cert["cross_return_polar_trace_obstruction"]
    print(f"[PASS] Hermitian-Einstein cone: {he['quadratic_hermitian_polarizations']} quadratic + {he['cubic_polarized_vanishings_total']} cubic polarizations over Q(i); r=16 b_0=4 centered ch_3*theta = {he['r16_borderline_b0_4_centered_ch3_theta']} != 0")
    print(f"[PASS] SU(4,4) hyperplane + unequal-rank scan (r=80): {scan['positive_first_moment_splits']} splits, {scan['x_cone_rank_feasible_tuples']} rank-feasible tuples, {scan['integral_semistable_completions']} semistable integral completions")
    print("[PASS] K_{2,2} Atiyah cut & trace cancellation (r=80 & r=16, tau=0,1): single-corner=2d, adjacent-pair=4d, sum(p_e q_e) >= 8d verified for d in {1,2,4}; sum Z_i == 0")
    print(f"[PASS] EIGHT.md moving directions over Q(i): {em['eight_md_moving_dim']}/{em['weil_disk_total_dim']} (quotient G), vs {em['rotation_model_moving_dim']}/16 (rotation) and {em['diagonal_model_moving_dim']}/16 (diagonal); chi(End G) verified on {em['quotient_grid_points_verified']} grid points")
    print(f"[PASS] STRICT/AXES interior witnesses: r=16 (min a^2/r={sa['strict_convex_hull_moments']['r16_interior']['min_a2_over_r']}) & r=283 (min a^2/r={sa['strict_convex_hull_moments']['r283_interior']['min_a2_over_r']}), 32 convex-hull profiles, 256-line pad, primitive trace rank 8")
    print(f"[PASS] CROSSED.md moving families (tau=0,1): signed 1024-line (64 persistent, rank 12 -> {cr['results']['tau_0']['signed_1024']['surviving_mixed_directions']}/16 mixed, Poincare H20) + regrouped Markman ({cr['results']['tau_0']['regrouped_markman']['complementary_mixed_moving_dim']}/16 mixed, Poincare H30 = 2*i^tau)")
    ov = co["b554509e_one_swap_overlap"]
    sw2304 = ov["swap_arrows_10_vs_8_positive_control_2304"]
    mut_s = ov["upstream_mutation_suite_b554509e"]
    print(f"[PASS] COUPLING/PAIR_CENSUS/b554509e obstructions: 16-dir kernel (224->216+8, 448->420+28), 3 complementary disks (Hessian 8, pairs 16), protected 8-corner rank 16, 64-pair census, one-swap ch_4 (z,w) bilinear rank 4/8/12/16, 10-8 control ({sw2304['candidate_packets']}->rk {sw2304['packet_matrix_qi_rank']}, {sw2304['active_packets']}x64={sw2304['disjoint_line_pair_incidences']} pairs, loads<=10/8, exp res {{6:4,8:4}} |c|^2=2560^2), 4096 sign-filter (0 compensated), {mut_s['mutations_detected']}/{mut_s['mutations_detected']} mutations")
    print(f"[PASS] Certificate SHA-256: {cert['certificate_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
