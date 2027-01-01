#!/usr/bin/env python3
"""Exact-Q holonomic / Fuchsian Picard-Fuchs differential operator verifier,
finite-to-infinite multiplicity zero-gate, and JSON-RPC 2.0 MCP exporter.

Demonstrates on concrete 1-parameter Split-Weil / Kummer K3 / Dwork K3 /
Fermat Sextic X_6 period recurrences plus exact 10^-15 and 10^-14 rational
perturbation traps that defeat float-tolerance gates while failing exact Q.

Pure Python 3.12+ standard library only (zero floats, zero NumPy, zero tolerances).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import pathlib
from typing import Sequence


# ---------------------------------------------------------------------------
# Exact Rational Validation & Polynomial Arithmetic over Q[x]
# ---------------------------------------------------------------------------

PolyQ = dict[int, Fraction]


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


def frac_str(val: int | Fraction) -> str:
    f = _check_rat(val)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def poly_norm(raw: dict[int, int | Fraction]) -> PolyQ:
    out: PolyQ = {}
    for deg, coeff in raw.items():
        d = _check_int(deg, "degree")
        if d < 0:
            raise ValueError(f"Negative polynomial degree {d}")
        c = _check_rat(coeff, "coeff")
        if c != 0:
            out[d] = out.get(d, Fraction(0)) + c
            if out[d] == 0:
                del out[d]
    return out


def poly_add(a: PolyQ, b: PolyQ) -> PolyQ:
    out = dict(a)
    for d, c in b.items():
        nv = out.get(d, Fraction(0)) + c
        if nv == 0:
            out.pop(d, None)
        else:
            out[d] = nv
    return out


def poly_scale(a: PolyQ, scalar: int | Fraction) -> PolyQ:
    s = _check_rat(scalar, "scalar")
    if s == 0:
        return {}
    return {d: c * s for d, c in a.items()}


def poly_mul(a: PolyQ, b: PolyQ) -> PolyQ:
    if not a or not b:
        return {}
    out: PolyQ = {}
    for da, ca in a.items():
        for db, cb in b.items():
            d = da + db
            nv = out.get(d, Fraction(0)) + ca * cb
            if nv == 0:
                out.pop(d, None)
            else:
                out[d] = nv
    return out


def poly_eval(p: PolyQ, x: int | Fraction) -> Fraction:
    xv = _check_rat(x, "x")
    total = Fraction(0)
    for d, c in p.items():
        total += c * (xv ** d)
    return total


def poly_deg(p: PolyQ) -> int:
    return max(p.keys()) if p else -1


def poly_falling_factorial(k: int, shift: int = 0) -> PolyQ:
    """Return polynomial (x + shift)_k = prod_{j=0}^{k-1} (x + shift - j) in Q[x]."""
    _check_int(k, "k")
    _check_int(shift, "shift")
    if k < 0:
        raise ValueError("Falling factorial order must be non-negative")
    acc: PolyQ = {0: Fraction(1)}
    for j in range(k):
        acc = poly_mul(acc, {1: Fraction(1), 0: Fraction(shift - j)})
    return acc


def stirling2_table(max_n: int) -> list[list[int]]:
    """Exact Stirling numbers of the second kind S(n, k) for 0 <= k <= n <= max_n."""
    _check_int(max_n, "max_n")
    if max_n < 0:
        raise ValueError("max_n must be non-negative")
    s = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    s[0][0] = 1
    for n in range(1, max_n + 1):
        for k in range(1, n + 1):
            s[n][k] = k * s[n - 1][k] + s[n - 1][k - 1]
    return s


def poly_cauchy_root_bound(p: PolyQ) -> int:
    """Exact integer upper bound B such that every real/complex root rho of p(rho) == 0
    satisfies |rho| < B (Cauchy's bound: 1 + max_{d < deg(p)} |a_d / a_n|).
    """
    deg = poly_deg(p)
    if deg <= 0:
        return 0
    lead = abs(p[deg])
    max_ratio = Fraction(0)
    for d, c in p.items():
        if d < deg:
            r = abs(c) / lead
            if r > max_ratio:
                max_ratio = r
    # Strict upper bound: floor(1 + max_ratio) + 1
    bound_frac = Fraction(1) + max_ratio
    return (bound_frac.numerator // bound_frac.denominator) + 1


def poly_nonneg_int_roots(p: PolyQ) -> tuple[list[int], int]:
    """Return (sorted list of all nonnegative integer roots of p, Cauchy bound B)."""
    if not p:
        raise ValueError("Zero indicial polynomial has infinitely many roots")
    bound = poly_cauchy_root_bound(p)
    roots = [n for n in range(0, bound + 1) if poly_eval(p, n) == 0]
    return roots, bound


# ---------------------------------------------------------------------------
# Fuchsian Picard-Fuchs Differential Operator L in Q[t][d/dt]
# ---------------------------------------------------------------------------

class PicardFuchsOperator:
    """Exact differential operator L = sum_{k=0}^r P_k(t) (d/dt)^k in Q[t][d/dt]."""

    def __init__(self, name: str, terms: dict[int, dict[int, int | Fraction]]) -> None:
        if not name or not isinstance(name, str):
            raise ValueError("Operator name must be a non-empty string")
        self.name = name
        self.terms: dict[int, PolyQ] = {}
        for k, raw_poly in terms.items():
            ko = _check_int(k, "deriv_order")
            if ko < 0:
                raise ValueError(f"Negative derivative order {ko}")
            p = poly_norm(raw_poly)
            if p:
                self.terms[ko] = p
        if not self.terms:
            raise ValueError("Picard-Fuchs operator cannot be identically zero")
        self.order = max(self.terms.keys())

    @classmethod
    def from_theta_operator(
        cls,
        name: str,
        theta_terms: dict[int, dict[int, int | Fraction]],
        divide_common_t_power: bool = True,
    ) -> "PicardFuchsOperator":
        """Build L in Q[t][d/dt] from sum_{m >= 0} t^m Q_m(theta), where theta = t d/dt.
        Uses exact Stirling expansion theta^p = sum_{k=0}^p S(p, k) t^k (d/dt)^k.
        """
        max_p = 0
        norm_theta: dict[int, PolyQ] = {}
        for m, raw_q in theta_terms.items():
            mo = _check_int(m, "t_power")
            if mo < 0:
                raise ValueError(f"Negative t power {mo}")
            q_poly = poly_norm(raw_q)
            if q_poly:
                norm_theta[mo] = q_poly
                max_p = max(max_p, poly_deg(q_poly))
        if not norm_theta:
            raise ValueError("Zero theta operator")

        s2 = stirling2_table(max_p)
        dt_terms: dict[int, dict[int, Fraction]] = {}
        for m, q_poly in norm_theta.items():
            for p_deg, coeff in q_poly.items():
                for k in range(0, p_deg + 1):
                    st = s2[p_deg][k]
                    if st == 0:
                        continue
                    t_pow = m + k
                    bucket = dt_terms.setdefault(k, {})
                    bucket[t_pow] = bucket.get(t_pow, Fraction(0)) + coeff * st

        if divide_common_t_power:
            min_t = min(
                t_pow
                for poly in dt_terms.values()
                for t_pow, c in poly.items()
                if c != 0
            )
            if min_t > 0:
                dt_terms = {
                    k: {t_pow - min_t: c for t_pow, c in poly.items() if c != 0}
                    for k, poly in dt_terms.items()
                }
        return cls(name, dt_terms)

    def min_shift(self) -> int:
        """Minimum shift sigma = min { j - k : coeff of t^j D^k is nonzero }."""
        return min(
            j - k
            for k, poly in self.terms.items()
            for j in poly.keys()
        )

    def is_fuchsian_at_zero(self) -> bool:
        """Regular singular (Fuchsian) at t=0 iff highest order k=r achieves min_shift."""
        sigma = self.min_shift()
        lead_poly = self.terms[self.order]
        lead_min_shift = min(j - self.order for j in lead_poly.keys())
        return lead_min_shift == sigma

    def indicial_polynomial(self) -> PolyQ:
        """Exact indicial polynomial I_L(rho) in Q[rho] at t = 0."""
        sigma = self.min_shift()
        ind: PolyQ = {}
        for k, poly in self.terms.items():
            j = k + sigma
            coeff = poly.get(j, Fraction(0))
            if coeff != 0:
                ind = poly_add(ind, poly_scale(poly_falling_factorial(k, 0), coeff))
        return ind

    def effective_multiplicity_threshold(self) -> tuple[int, list[int], int]:
        """Compute exact sharpness threshold M_min such that for ALL n > M_min, I_L(n) != 0.
        Returns (M_min, nonneg_int_roots, cauchy_bound).
        """
        if not self.is_fuchsian_at_zero():
            raise ValueError(f"Operator {self.name} is not Fuchsian at t=0")
        ind = self.indicial_polynomial()
        roots, bound = poly_nonneg_int_roots(ind)
        m_min = max(roots) if roots else -1
        return m_min, roots, bound

    def recurrence_shift_polynomials(self) -> dict[int, PolyQ]:
        """Exact recurrence polynomials Q_d(n) in Q[n] such that for y(t) = sum_{n>=0} c_n t^n,
        [t^{n + sigma}] L(y) = sum_{d >= 0} Q_d(n) * c_{n - d}, with Q_0(n) == I_L(n).
        """
        sigma = self.min_shift()
        shifts: dict[int, PolyQ] = {}
        for k, poly in self.terms.items():
            for j, coeff in poly.items():
                d = (j - k) - sigma  # d >= 0
                # Term a_{k,j} t^j D^k (c_{n-d} t^{n-d}) has coeff a_{k,j} (n-d)_k at t^{n+sigma}
                term_poly = poly_scale(poly_falling_factorial(k, -d), coeff)
                shifts[d] = poly_add(shifts.get(d, {}), term_poly)
        return {d: p for d, p in sorted(shifts.items()) if p}

    def apply_to_series(self, coeffs: Sequence[int | Fraction], max_order: int | None = None) -> list[Fraction]:
        """Compute exact [t^{n + sigma}] L(y) for n = 0 .. N using exact Q recurrence.
        Notice: for n = 0 .. len(coeffs)-1, the recurrence evaluates [t^{n + sigma}] L(y)
        without truncation error because d >= 0 only reads c_{n - d} with n - d <= n.
        """
        c_list = [_check_rat(c, f"c[{idx}]") for idx, c in enumerate(coeffs)]
        if not c_list:
            return []
        limit = len(c_list) - 1 if max_order is None else _check_int(max_order, "max_order")
        if limit < 0:
            raise ValueError("max_order must be non-negative")
        if limit >= len(c_list):
            raise ValueError(f"Need at least {limit + 1} coefficients, got {len(c_list)}")
        rec = self.recurrence_shift_polynomials()
        residuals: list[Fraction] = []
        for n in range(limit + 1):
            acc = Fraction(0)
            for d, q_poly in rec.items():
                idx = n - d
                if idx >= 0:
                    acc += poly_eval(q_poly, n) * c_list[idx]
            residuals.append(acc)
        return residuals

    def generate_series_from_initial(
        self,
        initial: dict[int, int | Fraction],
        max_order: int,
    ) -> list[Fraction]:
        """Uniquely generate c_0 .. c_{max_order} from initial algebraic conditions at
        indicial roots via exact Q recurrence (requires Fuchsian regularity at t=0).
        """
        _check_int(max_order, "max_order")
        if max_order < 0:
            raise ValueError("max_order must be non-negative")
        if not self.is_fuchsian_at_zero():
            raise ValueError(f"Operator {self.name} is not Fuchsian at t=0")
        norm_initial: dict[int, Fraction] = {}
        for k, v in initial.items():
            ko = _check_int(k, "initial_order")
            if ko < 0:
                raise ValueError(f"Negative initial condition order {ko}")
            norm_initial[ko] = _check_rat(v, f"initial[{ko}]")
        rec = self.recurrence_shift_polynomials()
        q0 = rec[0]
        coeffs: list[Fraction] = []
        for n in range(max_order + 1):
            lead = poly_eval(q0, n)
            rhs = Fraction(0)
            for d, q_poly in rec.items():
                if d > 0 and n - d >= 0:
                    rhs -= poly_eval(q_poly, n) * coeffs[n - d]
            if lead == 0:
                if rhs != 0:
                    raise ValueError(f"Inconsistent recurrence at indicial root n={n}: rhs={rhs}")
                if n not in norm_initial:
                    raise ValueError(f"Missing initial condition at indicial root n={n}")
                coeffs.append(norm_initial[n])
            else:
                val = rhs / lead
                if n in norm_initial:
                    init_v = norm_initial[n]
                    if init_v != val:
                        raise ValueError(f"Overdetermined initial condition mismatch at n={n}: {init_v} != {val}")
                coeffs.append(val)
        return coeffs

    def serialize_dt(self) -> list[dict[str, object]]:
        return [
            {
                "deriv_order": k,
                "poly_t_q": {str(deg): frac_str(c) for deg, c in sorted(poly.items())},
            }
            for k, poly in sorted(self.terms.items())
        ]


# ---------------------------------------------------------------------------
# Finite-to-Infinite Gate Verifier
# ---------------------------------------------------------------------------

def verify_finite_to_infinite_gate(
    op: PicardFuchsOperator,
    candidate_coeffs: Sequence[int | Fraction],
    multiplicity_bound: int,
    initial_conditions: dict[int, int | Fraction] | None = None,
    require_zero_series: bool = False,
) -> dict[str, object]:
    """Exact-Q Picard-Fuchs finite-to-infinite gate.

    Verifies:
    1. Fuchsian regularity at t = 0 and exact indicial polynomial I_L(rho).
    2. Soundness of multiplicity bound M >= M_min(L) (so I_L(n) != 0 for all n > M).
    3. Initial algebraic condition match (if provided) or zero-series match (if require_zero_series).
    4. Exact recurrence / power-series annihilation [t^{n+sigma}] L(y) == 0 for ALL 0 <= n <= M
       with ZERO float tolerance.
    """
    _check_int(multiplicity_bound, "multiplicity_bound")
    if multiplicity_bound < 0:
        raise ValueError("multiplicity_bound must be non-negative")
    c_list = [_check_rat(c, f"c[{idx}]") for idx, c in enumerate(candidate_coeffs)]
    if len(c_list) < multiplicity_bound + 1:
        raise ValueError(f"Candidate series needs >= {multiplicity_bound + 1} coefficients, got {len(c_list)}")

    is_fuchsian = op.is_fuchsian_at_zero()
    ind = op.indicial_polynomial()
    m_min, int_roots, cauchy_bound = op.effective_multiplicity_threshold()
    bound_sound = is_fuchsian and (multiplicity_bound >= m_min)

    init_mismatches: list[dict[str, object]] = []
    max_abs_init_err = Fraction(0)
    if initial_conditions is not None:
        validated_init: list[tuple[int, Fraction]] = []
        for raw_idx, expected in initial_conditions.items():
            idx = _check_int(raw_idx, "initial_order")
            ev = _check_rat(expected, f"initial[{idx}]")
            if idx < 0 or idx > multiplicity_bound:
                raise ValueError(f"Initial condition index {idx} outside 0..{multiplicity_bound}")
            validated_init.append((idx, ev))
        validated_init.sort(key=lambda pair: pair[0])
        for idx, ev in validated_init:
            diff = abs(c_list[idx] - ev)
            if diff > max_abs_init_err:
                max_abs_init_err = diff
            if c_list[idx] != ev:
                init_mismatches.append(
                    {"order": idx, "got_q": frac_str(c_list[idx]), "expected_q": frac_str(ev)}
                )

    series_nonzero_orders: list[int] = []
    max_abs_series_coeff = max((abs(c_list[n]) for n in range(multiplicity_bound + 1)), default=Fraction(0))
    if require_zero_series:
        series_nonzero_orders = [n for n in range(multiplicity_bound + 1) if c_list[n] != 0]
    first_nonzero_series_order = series_nonzero_orders[0] if series_nonzero_orders else None

    residuals = op.apply_to_series(c_list, max_order=multiplicity_bound)
    nonzero_residual_orders = [n for n, r in enumerate(residuals) if r != 0]
    first_nonzero_order = nonzero_residual_orders[0] if nonzero_residual_orders else None
    max_abs_res = max((abs(r) for r in residuals), default=Fraction(0))

    # Compare against a hypothetical float 10^-12 tolerance gate (strictly using exact Fraction):
    # A float gate using the same bound M accepts iff bound_sound holds and every checked
    # residual, initial condition error, and (when require_zero_series) series coeff is < 10^-12.
    float_1e12_threshold = Fraction(1, 10**12)
    float_init_ok = max_abs_init_err < float_1e12_threshold
    float_zero_series_ok = (not require_zero_series) or (max_abs_series_coeff < float_1e12_threshold)
    float_1e12_would_accept = (
        bound_sound
        and (max_abs_res < float_1e12_threshold)
        and float_init_ok
        and float_zero_series_ok
    )

    exact_annihilated = (len(nonzero_residual_orders) == 0)
    init_ok = (len(init_mismatches) == 0)
    zero_series_ok = (not require_zero_series) or (len(series_nonzero_orders) == 0)
    verified = bound_sound and exact_annihilated and init_ok and zero_series_ok

    step_trace = [
        {
            "n": n,
            "c_n_q": frac_str(c_list[n]),
            "c_n_is_zero": c_list[n] == 0,
            "indicial_n_q": frac_str(poly_eval(ind, n)),
            "residual_q": frac_str(residuals[n]),
            "is_exact_zero": residuals[n] == 0,
        }
        for n in range(multiplicity_bound + 1)
    ]

    verdict = "CERTIFIED_ZERO" if verified else "REJECTED_NONZERO_EXACT_Q"
    if not bound_sound:
        verdict = "REJECTED_INSUFFICIENT_MULTIPLICITY_BOUND"

    report: dict[str, object] = {
        "operator_name": op.name,
        "operator_order": op.order,
        "fuchsian_at_zero": is_fuchsian,
        "min_shift_sigma": op.min_shift(),
        "indicial_poly_q": {str(d): frac_str(c) for d, c in sorted(ind.items())},
        "indicial_nonneg_int_roots": int_roots,
        "cauchy_root_bound": cauchy_bound,
        "effective_min_multiplicity_M_min": m_min,
        "multiplicity_bound_M": multiplicity_bound,
        "gate_sound_for_all_n": bound_sound,
        "require_zero_series": require_zero_series,
        "zero_series_ok": zero_series_ok,
        "series_nonzero_orders": series_nonzero_orders,
        "first_nonzero_series_order": first_nonzero_series_order,
        "max_abs_series_coeff_q": frac_str(max_abs_series_coeff),
        "initial_conditions_ok": init_ok,
        "initial_mismatches": init_mismatches,
        "exact_annihilated_through_M": exact_annihilated,
        "nonzero_residual_count": len(nonzero_residual_orders),
        "first_nonzero_order": first_nonzero_order,
        "max_abs_residual_q": frac_str(max_abs_res),
        "float_1e12_trap_would_accept": float_1e12_would_accept and not verified,
        "verified_exact_zero": verified,
        "verdict": verdict,
        "operator_dt": op.serialize_dt(),
        "step_trace": step_trace,
    }
    digest_src = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    report["witness_sha256"] = hashlib.sha256(digest_src).hexdigest()
    return report


# ---------------------------------------------------------------------------
# Concrete Geometric Picard-Fuchs Operators & Closed-Form Exact Witnesses
# ---------------------------------------------------------------------------

def build_legendre_elliptic_operator() -> PicardFuchsOperator:
    """L_Leg = t(1-t) D^2 + (1-2t) D - 1/4  <=>  theta^2 - t (theta + 1/2)^2."""
    return PicardFuchsOperator(
        "legendre_split_weil_elliptic_2F1",
        {
            2: {1: 1, 2: -1},
            1: {0: 1, 1: -2},
            0: {0: Fraction(-1, 4)},
        },
    )


def build_kummer_k3_clausen_operator() -> PicardFuchsOperator:
    """Kummer K3 symmetric-square period L_K3 = t^{-1} (theta^3 - t (theta + 1/2)^3)
    = t^2(1-t) D^3 + t(3 - 9/2 t) D^2 + (1 - 13/4 t) D - 1/8.
    """
    return PicardFuchsOperator(
        "kummer_k3_clausen_3F2",
        {
            3: {2: 1, 3: -1},
            2: {1: 3, 2: Fraction(-9, 2)},
            1: {0: 1, 1: Fraction(-13, 4)},
            0: {0: Fraction(-1, 8)},
        },
    )


def build_dwork_quartic_k3_operator() -> PicardFuchsOperator:
    """Dwork quartic K3 pencil: theta^3 - 256 t (theta+1/4)(theta+1/2)(theta+3/4)."""
    rhs = poly_mul(
        poly_mul({1: Fraction(1), 0: Fraction(1, 4)}, {1: Fraction(1), 0: Fraction(1, 2)}),
        {1: Fraction(1), 0: Fraction(3, 4)},
    )
    return PicardFuchsOperator.from_theta_operator(
        "dwork_quartic_k3_pencil",
        {0: {3: Fraction(1)}, 1: poly_scale(rhs, -256)},
        divide_common_t_power=True,
    )


def build_fermat_sextic_x6_operator() -> PicardFuchsOperator:
    """Fermat sextic fourfold X_6 Dwork pencil: theta^5 - 6^6 t prod_{k=1..5} (theta + k/6)."""
    rhs: PolyQ = {0: Fraction(1)}
    for k in range(1, 6):
        rhs = poly_mul(rhs, {1: Fraction(1), 0: Fraction(k, 6)})
    return PicardFuchsOperator.from_theta_operator(
        "fermat_sextic_x6_dwork_order5",
        {0: {5: Fraction(1)}, 1: poly_scale(rhs, -(6 ** 6))},
        divide_common_t_power=True,
    )


def build_shifted_indicial_operator() -> PicardFuchsOperator:
    """Fuchsian operator L = theta*(theta - 3) - t*(theta + 1)*(theta + 2)
    with indicial roots {0, 3} => sharp effective multiplicity threshold M_min = 3!
    Tests that M = 2 is insufficient while M = 3 closes the finite-to-infinite gate.
    """
    q0 = poly_mul({1: Fraction(1)}, {1: Fraction(1), 0: Fraction(-3)})
    q1 = poly_scale(poly_mul({1: Fraction(1), 0: Fraction(1)}, {1: Fraction(1), 0: Fraction(2)}), -1)
    return PicardFuchsOperator.from_theta_operator(
        "shifted_indicial_roots_0_and_3",
        {0: q0, 1: q1},
        divide_common_t_power=False,
    )


def series_cauchy_product(a: Sequence[Fraction], b: Sequence[Fraction], max_order: int) -> list[Fraction]:
    out: list[Fraction] = []
    for n in range(max_order + 1):
        s = Fraction(0)
        for k in range(n + 1):
            s += a[k] * b[n - k]
        out.append(s)
    return out


def clausen_elliptic_half_factor_series(max_order: int) -> list[Fraction]:
    """Exact rational coefficients of {}_2F_1(1/4, 1/4; 1; t) through max_order."""
    coeffs = [Fraction(1)]
    for n in range(max_order):
        # c_{n+1} = ((n + 1/4)^2 / (n + 1)^2) * c_n
        num = (Fraction(n) + Fraction(1, 4)) ** 2
        den = Fraction((n + 1) ** 2)
        coeffs.append(coeffs[-1] * num / den)
    return coeffs


# ---------------------------------------------------------------------------
# Full Exact Verification Suite & JSON-RPC 2.0 MCP Exporter
# ---------------------------------------------------------------------------

def build_picard_fuchs_certificate() -> dict[str, object]:
    # 1. Legendre / Split-Weil Elliptic Period (order 2, M=24)
    op_leg = build_legendre_elliptic_operator()
    # Cross-check against theta-form builder:
    op_leg_theta = PicardFuchsOperator.from_theta_operator(
        "legendre_check",
        {0: {2: Fraction(1)}, 1: poly_scale(poly_mul({1: Fraction(1), 0: Fraction(1, 2)}, {1: Fraction(1), 0: Fraction(1, 2)}), -1)},
        divide_common_t_power=True,
    )
    assert op_leg.terms == op_leg_theta.terms
    leg_closed = [Fraction(math.comb(2 * n, n) ** 2, 16 ** n) for n in range(25)]
    leg_gen = op_leg.generate_series_from_initial({0: 1}, 24)
    assert leg_closed == leg_gen
    gate_leg = verify_finite_to_infinite_gate(op_leg, leg_closed, 24, initial_conditions={0: 1})
    assert gate_leg["verified_exact_zero"] is True

    # 2. Kummer K3 / Clausen Product Period (order 3, M=24) + Clausen Square Identity Proof
    op_k3 = build_kummer_k3_clausen_operator()
    op_k3_theta = PicardFuchsOperator.from_theta_operator(
        "k3_check",
        {
            0: {3: Fraction(1)},
            1: poly_scale(
                poly_mul(
                    poly_mul({1: Fraction(1), 0: Fraction(1, 2)}, {1: Fraction(1), 0: Fraction(1, 2)}),
                    {1: Fraction(1), 0: Fraction(1, 2)},
                ),
                -1,
            ),
        },
        divide_common_t_power=True,
    )
    assert op_k3.terms == op_k3_theta.terms
    k3_closed = [Fraction(math.comb(2 * n, n) ** 3, 64 ** n) for n in range(25)]
    k3_gen = op_k3.generate_series_from_initial({0: 1}, 24)
    assert k3_closed == k3_gen
    gate_k3 = verify_finite_to_infinite_gate(op_k3, k3_closed, 24, initial_conditions={0: 1})
    assert gate_k3["verified_exact_zero"] is True

    # Clausen identity: y_K3(t) - ({}_2F_1(1/4, 1/4; 1; t))^2 == 0 to ALL orders!
    w_half = clausen_elliptic_half_factor_series(24)
    w_sq = series_cauchy_product(w_half, w_half, 24)
    assert w_sq == k3_closed
    diff_clausen = [a - b for a, b in zip(k3_closed, w_sq)]
    gate_clausen = verify_finite_to_infinite_gate(
        op_k3, diff_clausen, 24, initial_conditions={0: 0}, require_zero_series=True
    )
    assert gate_clausen["verified_exact_zero"] is True

    # 3. Dwork Quartic K3 Pencil (order 3, M=20)
    op_dwork = build_dwork_quartic_k3_operator()
    dwork_closed = [Fraction(math.factorial(4 * n), math.factorial(n) ** 4) for n in range(21)]
    assert dwork_closed == op_dwork.generate_series_from_initial({0: 1}, 20)
    gate_dwork = verify_finite_to_infinite_gate(op_dwork, dwork_closed, 20, initial_conditions={0: 1})
    assert gate_dwork["verified_exact_zero"] is True

    # 4. Fermat Sextic Fourfold X_6 Dwork Pencil (order 5, M=16)
    op_x6 = build_fermat_sextic_x6_operator()
    x6_closed = [Fraction(math.factorial(6 * n), math.factorial(n) ** 6) for n in range(17)]
    assert x6_closed == op_x6.generate_series_from_initial({0: 1}, 16)
    gate_x6 = verify_finite_to_infinite_gate(op_x6, x6_closed, 16, initial_conditions={0: 1})
    assert gate_x6["verified_exact_zero"] is True

    # 5. Shifted Indicial Root Sharpness Test (indicial roots {0, 3} => M_min = 3)
    op_shift = build_shifted_indicial_operator()
    # Nonzero solution starting at t^3 (vanishes for n=0,1,2!):
    sol_t3 = op_shift.generate_series_from_initial({0: 0, 3: 1}, 12)
    assert sol_t3[:3] == [Fraction(0), Fraction(0), Fraction(0)] and sol_t3[3] == Fraction(1)
    gate_shift_m2 = verify_finite_to_infinite_gate(op_shift, sol_t3, 2, require_zero_series=True)
    assert gate_shift_m2["gate_sound_for_all_n"] is False
    assert gate_shift_m2["verified_exact_zero"] is False
    assert gate_shift_m2["float_1e12_trap_would_accept"] is False
    assert gate_shift_m2["verdict"] == "REJECTED_INSUFFICIENT_MULTIPLICITY_BOUND"
    gate_shift_m3 = verify_finite_to_infinite_gate(op_shift, sol_t3, 3, require_zero_series=True)
    assert gate_shift_m3["gate_sound_for_all_n"] is True
    assert gate_shift_m3["verified_exact_zero"] is False  # Caught c_3 = 1 != 0!
    assert gate_shift_m3["zero_series_ok"] is False
    assert gate_shift_m3["first_nonzero_series_order"] == 3
    assert gate_shift_m3["float_1e12_trap_would_accept"] is False

    # 6. Exact 10^-15 Rational Perturbation Trap (for MCP JSONL & float-vs-exact test)
    trap_eps_1e15 = Fraction(1, 10**15)
    k3_trap_1e15 = list(k3_closed)
    k3_trap_1e15[1] = k3_trap_1e15[1] + trap_eps_1e15
    gate_trap_1e15 = verify_finite_to_infinite_gate(op_k3, k3_trap_1e15, 24, initial_conditions={0: 1})
    assert gate_trap_1e15["verified_exact_zero"] is False
    assert gate_trap_1e15["first_nonzero_order"] == 1
    assert gate_trap_1e15["float_1e12_trap_would_accept"] is True

    # 7. Exact 10^-14 Float-Gradient Trap (for Tab 3 Visualizer step-by-step contrast)
    trap_eps_1e14 = Fraction(1, 10**14)
    k3_trap_1e14 = list(k3_closed)
    k3_trap_1e14[2] = k3_trap_1e14[2] + trap_eps_1e14
    gate_trap_1e14 = verify_finite_to_infinite_gate(op_k3, k3_trap_1e14, 24, initial_conditions={0: 1})
    assert gate_trap_1e14["verified_exact_zero"] is False
    assert gate_trap_1e14["first_nonzero_order"] == 2
    assert gate_trap_1e14["float_1e12_trap_would_accept"] is True

    payload: dict[str, object] = {
        "schema": "picard-fuchs-finite-gate-certificate/v1",
        "exact_arithmetic": "Q_stdlib_zero_float",
        "benchmarks": {
            "legendre_elliptic": gate_leg,
            "kummer_k3_clausen": gate_k3,
            "kummer_k3_clausen_square_identity": gate_clausen,
            "dwork_quartic_k3": gate_dwork,
            "fermat_sextic_x6_order5": gate_x6,
        },
        "sharpness_controls": {
            "shifted_indicial_m2_rejected_insufficient": gate_shift_m2,
            "shifted_indicial_m3_catches_t3_solution": gate_shift_m3,
        },
        "rational_traps": {
            "kummer_k3_perturbation_1e15": {
                "perturbation_order": 1,
                "perturbation_q": frac_str(trap_eps_1e15),
                "gate": gate_trap_1e15,
            },
            "kummer_k3_perturbation_1e14": {
                "perturbation_order": 2,
                "perturbation_q": frac_str(trap_eps_1e14),
                "gate": gate_trap_1e14,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def build_mcp_jsonl_records(cert: dict[str, object]) -> list[dict[str, object]]:
    """Build valid JSON-RPC 2.0 MCP tools/call payloads for glove_symbolic_gradient
    plus an exact-Q ground-truth witness key and the 10^-15 rational trap case.
    """
    benchmarks = cert["benchmarks"]
    traps = cert["rational_traps"]
    assert isinstance(benchmarks, dict) and isinstance(traps, dict)

    cases = [
        ("pf-legendre-split-weil-01", benchmarks["legendre_elliptic"], False, None),
        ("pf-kummer-k3-clausen-02", benchmarks["kummer_k3_clausen"], False, None),
        ("pf-clausen-square-identity-03", benchmarks["kummer_k3_clausen_square_identity"], False, None),
        ("pf-dwork-quartic-k3-04", benchmarks["dwork_quartic_k3"], False, None),
        ("pf-fermat-sextic-x6-05", benchmarks["fermat_sextic_x6_order5"], False, None),
        (
            "pf-kummer-k3-trap-10m15-06",
            traps["kummer_k3_perturbation_1e15"]["gate"],
            True,
            traps["kummer_k3_perturbation_1e15"]["perturbation_q"],
        ),
    ]

    records: list[dict[str, object]] = []
    for req_id, gate, is_trap, pert_q in cases:
        step_trace = gate["step_trace"]
        series_q = [row["c_n_q"] for row in step_trace]
        rec: dict[str, object] = {
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "tools/call",
            "params": {
                "name": "glove_symbolic_gradient",
                "arguments": {
                    "operator_id": gate["operator_name"],
                    "operator_order": gate["operator_order"],
                    "operator_dt_q": gate["operator_dt"],
                    "indicial_poly_q": gate["indicial_poly_q"],
                    "multiplicity_bound_M": gate["multiplicity_bound_M"],
                    "series_coefficients_q": series_q,
                    "tolerance_mode": "EXACT_Q_ZERO_TOLERANCE",
                    "is_rational_trap": is_trap,
                    "trap_perturbation_q": pert_q,
                },
            },
            "exact_q_ground_truth": {
                "verdict": gate["verdict"],
                "verified_exact_zero": gate["verified_exact_zero"],
                "gate_sound_for_all_n": gate["gate_sound_for_all_n"],
                "effective_min_multiplicity_M_min": gate["effective_min_multiplicity_M_min"],
                "cauchy_root_bound": gate["cauchy_root_bound"],
                "first_nonzero_order": gate["first_nonzero_order"],
                "max_abs_residual_q": gate["max_abs_residual_q"],
                "float_1e12_trap_would_accept": gate["float_1e12_trap_would_accept"],
                "witness_sha256": gate["witness_sha256"],
            },
        }
        records.append(rec)
    return records


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact-Q Picard-Fuchs finite-to-infinite recurrence gate & MCP JSON-RPC exporter."
    )
    parser.add_argument("--json-out", type=pathlib.Path, default=None, help="Write deterministic JSON certificate.")
    parser.add_argument(
        "--export-mcp-jsonl",
        type=pathlib.Path,
        default=None,
        help="Write JSON-RPC 2.0 MCP tools/call JSONL payloads (including 10^-15 rational trap).",
    )
    args = parser.parse_args(argv)

    cert = build_picard_fuchs_certificate()
    mcp_records = build_mcp_jsonl_records(cert)

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(cert, indent=2, sort_keys=False) + "\n", encoding="utf-8", newline="\n")

    if args.export_mcp_jsonl is not None:
        args.export_mcp_jsonl.parent.mkdir(parents=True, exist_ok=True)
        lines = [json.dumps(rec, separators=(",", ":")) for rec in mcp_records]
        args.export_mcp_jsonl.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    b = cert["benchmarks"]
    t = cert["rational_traps"]["kummer_k3_perturbation_1e15"]["gate"]
    print(f"[PASS] Legendre / Split-Weil Elliptic (ord 2, M=24, M_min={b['legendre_elliptic']['effective_min_multiplicity_M_min']}): exact residual = 0")
    print(f"[PASS] Kummer K3 Clausen (ord 3, M=24) & Clausen square identity y_K3 == (2F1(1/4,1/4;1;t))^2: exact residual = 0")
    print(f"[PASS] Dwork Quartic K3 (ord 3, M=20) & Fermat Sextic X_6 (ord 5, M=16): exact residual = 0")
    print("[PASS] Shifted indicial sharpness control (roots {0,3}, M_min=3): M=2 rejected as insufficient, M=3 catches t^3 solution")
    print(f"[PASS] Exact 10^-15 rational trap REJECTED at order n={t['first_nonzero_order']} (max_abs_res={t['max_abs_residual_q']}; 10^-12 float gate would falsely accept)")
    print(f"[PASS] Prepared {len(mcp_records)} JSON-RPC 2.0 MCP tools/call payloads (glove_symbolic_gradient)")
    print(f"[PASS] Certificate SHA-256: {cert['certificate_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
