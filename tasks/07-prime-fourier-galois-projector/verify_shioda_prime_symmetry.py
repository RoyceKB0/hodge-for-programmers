#!/usr/bin/env python3
"""
verify_shioda_prime_symmetry.py

Zero-dependency exact Q and cyclotomic polynomial Q[x]/(Phi_n(x)) verifier for:
  1. Exact cyclotomic polynomial construction Phi_n(x) in Z[x] and exact quotient
     field arithmetic in Q[x]/(Phi_n(x)) (Euclidean division, extended GCD inverse,
     and exact algebraic norm / resultant det(M_alpha)).
  2. All odd primes p in {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}:
     - Exact RREF rank rank_Q(K_p) = rank_Q(M_p^odd) = (p-1)/2 and nonzero exact
       determinant det(M_p^odd), proving complementary-pair symmetry m_a = m_{p-a}
       for every length-6 Shioda Hodge character.
     - Exact Dirichlet character diagonalization in Q[x]/(Phi_{p-1}(x)) for every
       odd character chi_k (k = 1, 3, ..., p-2):
         sum_{a=1}^{p-1} (2a - p) conj(chi_k(a)) = 2 p B_{1, conj(chi_k)},
       with explicit polynomial inverse mu_k satisfying lambda(chi_k) * mu_k == 1
       mod Phi_{p-1}(x) and nonzero exact norm/resultant (proving B_{1, chi_k} != 0
       and L(0, chi_k) != 0 with zero floats).
     - Exact additive cyclotomic mod Phi_p(x) residue symmetry verification:
       (x - 1) K_p(x) == p (x + 1) mod Phi_p(x), K_p(x^{-1}) == -K_p(x) mod Phi_p(x),
       explicit inverse of K_p(x) mod Phi_p(x), and real/palindromic invariance of
       pair-symmetric characters in Q[x]/(Phi_p(x)).
     - Exact Burnside orbit counts pairTripleOrbitCount((p-1)/2) matching
       PrimeSymmetryTracks.lean.
  3. Composite modulus m = 33 = 3 * 11 (phi(33) = 20, h = 10 odd pairs)
     conductor-shell diagnostics:
     - Exact unit-only odd matrix rank 9 < 10 (1D kernel defect caused by the
       Euler factor 1 - Legendre(3/11) = 1 - 1 = 0 since 5^2 == 3 mod 11, with
       explicit odd kernel vector v_ker[a] = Legendre(a/11)).
     - Exact full rank 10 == 10 restoration when augmented with the conductor-11
       divisor shell (d = 3, residues 3u mod 33 where B_{1, Legendre(./11)} = -1 != 0).

Zero external dependencies, zero floats (Python 3.10+ standard library only).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from typing import Any, Sequence

Poly = list[Fraction]
Matrix = list[list[Fraction]]

DEFAULT_ODD_PRIMES: tuple[int, ...] = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)


# =============================================================================
# 1. Exact Q-Rational Formatting & Matrix Algebra (Zero Floats)
# =============================================================================


def q_str(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def poly_str(p: Poly) -> str:
    p = poly_trim(p)
    if not p:
        return "0"
    terms: list[str] = []
    for deg, coeff in enumerate(p):
        if coeff == 0:
            continue
        cs = q_str(coeff)
        if deg == 0:
            terms.append(cs)
        elif deg == 1:
            if coeff == 1:
                terms.append("x")
            elif coeff == -1:
                terms.append("-x")
            else:
                terms.append(f"{cs}*x")
        else:
            if coeff == 1:
                terms.append(f"x^{deg}")
            elif coeff == -1:
                terms.append(f"-x^{deg}")
            else:
                terms.append(f"{cs}*x^{deg}")
    return " + ".join(terms).replace("+ -", "- ")


def rref_q(A: Matrix) -> tuple[Matrix, list[int]]:
    """Exact Gauss-Jordan RREF over Q; returns (reduced_matrix, pivot_columns)."""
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
        M[row] = [x / scale for x in M[row]]
        for r in range(m):
            if r != row and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [M[r][c] - factor * M[row][c] for c in range(n)]
        pivots.append(col)
        row += 1
    return M, pivots


def rank_q(A: Matrix) -> int:
    _, pivots = rref_q(A)
    return len(pivots)


def nullspace_basis_q(A: Matrix) -> list[list[Fraction]]:
    """Exact basis for ker_Q(A) from RREF."""
    if not A:
        return []
    n = len(A[0])
    R, pivots = rref_q(A)
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        v = [Fraction(0) for _ in range(n)]
        v[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            v[pc] = -R[row_idx][fc]
        basis.append(v)
    return basis


def det_q(A: Matrix) -> Fraction:
    """Exact determinant of square matrix over Q via Gaussian elimination."""
    n = len(A)
    if n == 0:
        return Fraction(1)
    M = [row[:] for row in A]
    sign = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        pv = M[col][col]
        for r in range(col + 1, n):
            if M[r][col] != 0:
                factor = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= factor * M[col][c]
    prod = sign
    for i in range(n):
        prod *= M[i][i]
    return prod


def bareiss_det_int(rows: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(rows)
    if n == 0:
        return 1
    a = [list(r) for r in rows]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv_row = None
        for r in range(k, n):
            if a[r][k] != 0:
                piv_row = r
                break
        if piv_row is None:
            return 0
        if piv_row != k:
            a[k], a[piv_row] = a[piv_row], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * piv - a[i][k] * a[k][j]
                q_val, rem = divmod(num, prev_piv)
                if rem != 0:
                    raise ArithmeticError("Bareiss exact division failed")
                a[i][j] = q_val
        for i in range(k + 1, n):
            a[i][k] = 0
        prev_piv = piv
    return sign * a[n - 1][n - 1]


# =============================================================================
# 2. Exact Polynomial Arithmetic in Q[x] and Q[x]/(Phi_n(x))
# =============================================================================


def poly_trim(a: Poly) -> Poly:
    res = list(a)
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_deg(a: Poly) -> int:
    a = poly_trim(a)
    return len(a) - 1


def poly_from_ints(coeffs: Sequence[int]) -> Poly:
    return poly_trim([Fraction(c) for c in coeffs])


def poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_scale(c: Fraction, a: Poly) -> Poly:
    if c == 0:
        return []
    return poly_trim([c * x for x in a])


def poly_mul(a: Poly, b: Poly) -> Poly:
    a = poly_trim(a)
    b = poly_trim(b)
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    return poly_trim(res)


def poly_divmod(a: Poly, b: Poly) -> tuple[Poly, Poly]:
    """Exact polynomial Euclidean division a = q*b + r in Q[x] with deg(r) < deg(b)."""
    rem = poly_trim(a)
    b = poly_trim(b)
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    db = len(b) - 1
    lc_b = b[-1]
    if len(rem) - 1 < db:
        return [], rem
    quot = [Fraction(0)] * (len(rem) - db)
    while len(rem) - 1 >= db:
        shift = len(rem) - 1 - db
        coeff = rem[-1] / lc_b
        quot[shift] = coeff
        for j in range(db + 1):
            rem[shift + j] -= coeff * b[j]
        rem = poly_trim(rem)
    return poly_trim(quot), rem


def poly_mod(a: Poly, mod_poly: Poly) -> Poly:
    _, r = poly_divmod(a, mod_poly)
    return r


def poly_mul_mod(a: Poly, b: Poly, mod_poly: Poly) -> Poly:
    return poly_mod(poly_mul(a, b), mod_poly)


def poly_pow_mod(base: Poly, exp: int, mod_poly: Poly) -> Poly:
    if exp < 0:
        raise ValueError("Exponent must be nonnegative")
    res: Poly = [Fraction(1)]
    cur = poly_mod(base, mod_poly)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, cur, mod_poly)
        cur = poly_mul_mod(cur, cur, mod_poly)
        e >>= 1
    return res


def poly_xgcd(a: Poly, b: Poly) -> tuple[Poly, Poly, Poly]:
    """
    Extended Euclidean algorithm in Q[x]:
    returns (g, u, v) with g monic (or [] if a=b=0) and u*a + v*b == g.
    """
    r0, r1 = poly_trim(a), poly_trim(b)
    s0, s1 = [Fraction(1)], []
    t0, t1 = [], [Fraction(1)]
    while r1:
        q_poly, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, poly_sub(s0, poly_mul(q_poly, s1))
        t0, t1 = t1, poly_sub(t0, poly_mul(q_poly, t1))
    if not r0:
        return [], [], []
    inv_lc = Fraction(1) / r0[-1]
    g = poly_scale(inv_lc, r0)
    u = poly_scale(inv_lc, s0)
    v = poly_scale(inv_lc, t0)
    # Self-check Bezout identity
    if poly_add(poly_mul(u, a), poly_mul(v, b)) != g:
        raise AssertionError("poly_xgcd Bezout check failed")
    return g, u, v


def poly_inv_mod(a: Poly, mod_poly: Poly) -> Poly:
    """Compute exact multiplicative inverse of a in Q[x]/(mod_poly) and verify a*inv == 1."""
    g, u, _ = poly_xgcd(poly_mod(a, mod_poly), mod_poly)
    if g != [Fraction(1)]:
        raise ZeroDivisionError("Element is not invertible modulo mod_poly")
    inv = poly_mod(u, mod_poly)
    if poly_mul_mod(a, inv, mod_poly) != [Fraction(1)]:
        raise AssertionError("Inverse verification failed in Q[x]/(mod_poly)")
    return inv


def poly_norm_mod(a: Poly, mod_poly: Poly) -> Fraction:
    """
    Exact algebraic norm N_{Q[x]/(mod_poly)/Q}(a) = det(M_a),
    equal to Res(mod_poly, a) when mod_poly is monic.
    """
    mod_poly = poly_trim(mod_poly)
    d = len(mod_poly) - 1
    if d <= 0:
        raise ValueError("mod_poly must have positive degree")
    if mod_poly[-1] != 1:
        raise ValueError("mod_poly must be monic for exact resultant-norm equality")
    a_red = poly_mod(a, mod_poly)
    cols: list[list[Fraction]] = []
    cur = a_red
    x_poly = [Fraction(0), Fraction(1)]
    for _ in range(d):
        col = [cur[i] if i < len(cur) else Fraction(0) for i in range(d)]
        cols.append(col)
        cur = poly_mul_mod(cur, x_poly, mod_poly)
    mat = [[cols[j][i] for j in range(d)] for i in range(d)]
    return det_q(mat)


def divisors(n: int) -> list[int]:
    small: list[int] = []
    large: list[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + list(reversed(large))


def euler_totient(n: int) -> int:
    res = n
    tmp = n
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            while tmp % d == 0:
                tmp //= d
            res = (res // d) * (d - 1)
        d += 1 if d == 2 else 2
    if tmp > 1:
        res = (res // tmp) * (tmp - 1)
    return res


_CYCLOTOMIC_CACHE: dict[int, Poly] = {}


def cyclotomic_poly(n: int) -> Poly:
    """
    Build exact n-th cyclotomic polynomial Phi_n(x) in Z[x] (stored as Fraction coeffs)
    via x^n - 1 = prod_{d | n} Phi_d(x), verifying exact integer coefficients and degree phi(n).
    """
    if n <= 0:
        raise ValueError("n must be positive")
    if n in _CYCLOTOMIC_CACHE:
        return _CYCLOTOMIC_CACHE[n][:]
    # x^n - 1
    xn_minus_1 = [Fraction(0)] * (n + 1)
    xn_minus_1[0] = Fraction(-1)
    xn_minus_1[n] = Fraction(1)
    denom: Poly = [Fraction(1)]
    for d in divisors(n):
        if d < n:
            denom = poly_mul(denom, cyclotomic_poly(d))
    phi_n, rem = poly_divmod(xn_minus_1, denom)
    if rem:
        raise AssertionError(f"Nonzero remainder constructing Phi_{n}(x)")
    if poly_deg(phi_n) != euler_totient(n):
        raise AssertionError(f"Degree mismatch for Phi_{n}(x)")
    if any(c.denominator != 1 for c in phi_n) or phi_n[-1] != 1:
        raise AssertionError(f"Phi_{n}(x) is not monic in Z[x]")
    _CYCLOTOMIC_CACHE[n] = phi_n
    return phi_n[:]


# =============================================================================
# 3. Number-Theoretic Helpers & Burnside Orbit Formula
# =============================================================================


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def distinct_prime_factors(n: int) -> list[int]:
    factors: list[int] = []
    tmp = n
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        factors.append(tmp)
    return factors


def smallest_primitive_root(p: int) -> int:
    """Smallest generator g of (Z/pZ)^* for odd prime p."""
    order = p - 1
    pfs = distinct_prime_factors(order)
    for g in range(2, p):
        if all(pow(g, order // q_fac, p) != 1 for q_fac in pfs):
            return g
    raise ValueError(f"No primitive root found mod {p}")


def legendre_symbol(a: int, p: int) -> int:
    """Exact Legendre symbol (a / p) in {-1, 0, 1} for odd prime p."""
    a_mod = a % p
    if a_mod == 0:
        return 0
    val = pow(a_mod, (p - 1) // 2, p)
    return 1 if val == 1 else -1


def pair_triple_count(h: int) -> int:
    """Matches PrimeSymmetryTracks.pairTripleCount h = choose (h + 2) 3."""
    return math.comb(h + 2, 3)


def pair_triple_orbit_count(h: int) -> int:
    """Matches PrimeSymmetryTracks.pairTripleOrbitCount h."""
    fixed = 2 * (h // 3) if h % 3 == 0 else 0
    num = pair_triple_count(h) + fixed
    if num % h != 0:
        raise AssertionError(f"Burnside numerator not divisible by h={h}")
    return num // h


def direct_galois_orbit_count_prime(p: int) -> int:
    """Direct exact enumeration of Galois orbits of pair-symmetric 6-tuples mod p."""
    h = (p - 1) // 2

    def scale_label(a: int, t: int) -> int:
        r = (t * a) % p
        return min(r, p - r)

    orbits: set[tuple[int, int, int]] = set()
    for a in range(1, h + 1):
        for b in range(a, h + 1):
            for c in range(b, h + 1):
                rep = min(
                    tuple(sorted((scale_label(a, t), scale_label(b, t), scale_label(c, t))))
                    for t in range(1, p)
                )
                orbits.add(rep)
    return len(orbits)


# =============================================================================
# 4. Prime-Modulus Verification (RREF + Cyclotomic Diagonalization + Additive Phi_p)
# =============================================================================


def certify_odd_prime(p: int) -> dict[str, Any]:
    if not is_prime(p) or p == 2:
        raise ValueError(f"{p} is not an odd prime")
    h = (p - 1) // 2

    # --- Track A: Full centered kernel K_p ((p-1)x(p-1)) and odd minor M_p^odd (h x h) ---
    K_p_mat: Matrix = [
        [Fraction(2 * ((t * a) % p) - p) for a in range(1, p)]
        for t in range(1, p)
    ]
    M_odd_int: list[list[int]] = [
        [2 * ((t * a) % p) - p for a in range(1, h + 1)]
        for t in range(1, h + 1)
    ]
    M_odd_q: Matrix = [[Fraction(x) for x in row] for row in M_odd_int]

    rank_Kp = rank_q(K_p_mat)
    rank_Modd = rank_q(M_odd_q)
    det_Modd_bareiss = bareiss_det_int(M_odd_int)
    det_Modd_q = det_q(M_odd_q)

    if rank_Kp != h or rank_Modd != h:
        raise AssertionError(f"Rank defect at prime p={p}: K_p={rank_Kp}, M_odd={rank_Modd}, h={h}")
    if det_Modd_bareiss == 0 or det_Modd_q != Fraction(det_Modd_bareiss):
        raise AssertionError(f"Determinant mismatch or zero at prime p={p}")

    # Verify K_p anti-symmetry K_p(t, p - a) == -K_p(t, a)
    antisym_ok = all(
        K_p_mat[t - 1][p - a - 1] == -K_p_mat[t - 1][a - 1]
        for t in range(1, p)
        for a in range(1, h + 1)
    )
    if not antisym_ok:
        raise AssertionError(f"Antisymmetry check failed at p={p}")

    # --- Track B: Exact Dirichlet Character Diagonalization in Q[x]/(Phi_{p-1}(x)) ---
    phi_pm1 = cyclotomic_poly(p - 1)
    g = smallest_primitive_root(p)
    # Discrete log table ind_g(a) for a in 1..p-1
    ind_g: dict[int, int] = {}
    cur_pow = 1
    for e in range(p - 1):
        ind_g[cur_pow] = e
        cur_pow = (cur_pow * g) % p

    x_poly: Poly = [Fraction(0), Fraction(1)]
    # Precompute zeta^e mod Phi_{p-1}(x) for e in 0..p-2
    zeta_pows: list[Poly] = [poly_pow_mod(x_poly, e, phi_pm1) for e in range(p - 1)]

    # Verify zeta^h == -1 mod Phi_{p-1}(x) (parity of odd vs even characters)
    zeta_h_is_neg_one = zeta_pows[h] == [Fraction(-1)]
    if not zeta_h_is_neg_one:
        raise AssertionError(f"zeta^h != -1 mod Phi_{p-1}(x)")

    odd_characters_report: list[dict[str, Any]] = []
    # Product of (lambda(chi_k) / 2) over all odd k = 1, 3, ..., p-2 in Q[x]/(Phi_{p-1}(x))
    half_eig_prod: Poly = [Fraction(1)]

    for k in range(1, p - 1, 2):
        # chi_k(a) = zeta^{k * ind_g(a)}, conj(chi_k)(a) = zeta^{((p-1) - k) * ind_g(a)}
        chi_vals = {a: zeta_pows[(k * ind_g[a]) % (p - 1)] for a in range(1, p)}
        conj_chi_vals = {
            a: zeta_pows[((p - 1 - k) * ind_g[a]) % (p - 1)] for a in range(1, p)
        }

        # Confirm character is odd: chi_k(p - 1) == -1
        if chi_vals[p - 1] != [Fraction(-1)]:
            raise AssertionError(f"chi_{k} mod {p} is not odd")

        # Compute lambda(chi_k) = sum_{a=1}^{p-1} (2a - p) conj(chi_k)(a)
        lam_poly: Poly = []
        bernoulli_num: Poly = []
        char_sum: Poly = []
        for a in range(1, p):
            w = conj_chi_vals[a]
            lam_poly = poly_add(lam_poly, poly_scale(Fraction(2 * a - p), w))
            bernoulli_num = poly_add(bernoulli_num, poly_scale(Fraction(a), w))
            char_sum = poly_add(char_sum, w)
        lam_poly = poly_mod(lam_poly, phi_pm1)
        b1_conj = poly_mod(poly_scale(Fraction(1, p), bernoulli_num), phi_pm1)

        # Verify orthogonality sum_{a=1}^{p-1} conj(chi_k)(a) == 0
        if poly_mod(char_sum, phi_pm1) != []:
            raise AssertionError(f"Non-principal character sum nonzero for k={k}, p={p}")

        # Verify exact Bernoulli identity: lambda(chi_k) == 2 * p * B_{1, conj(chi_k)}
        two_p_b1 = poly_mod(poly_scale(Fraction(2 * p), b1_conj), phi_pm1)
        if lam_poly != two_p_b1:
            raise AssertionError(f"Bernoulli eigenvalue identity failed for k={k}, p={p}")

        # Verify exact matrix eigenvector action:
        #   (M_p^odd @ conj_chi^{(h)})_t == (lambda(chi_k) / 2) * chi_k(t)  for all t in 1..h
        half_lam = poly_scale(Fraction(1, 2), lam_poly)
        d_phi = poly_deg(phi_pm1)
        conj_int = {
            a: [int(conj_chi_vals[a][i]) if i < len(conj_chi_vals[a]) else 0 for i in range(d_phi)]
            for a in range(1, h + 1)
        }
        for t in range(1, h + 1):
            acc_int = [0] * d_phi
            row_t = M_odd_int[t - 1]
            for a in range(1, h + 1):
                m_ta = row_t[a - 1]
                cv = conj_int[a]
                for i in range(d_phi):
                    if cv[i]:
                        acc_int[i] += m_ta * cv[i]
            lhs_t = poly_from_ints(acc_int)
            rhs_t = poly_mul_mod(half_lam, chi_vals[t], phi_pm1)
            if lhs_t != rhs_t:
                raise AssertionError(f"M_odd eigen-action failed for p={p}, k={k}, t={t}")

        # Explicit polynomial inverse mu_k in Q[x]/(Phi_{p-1}(x)) proving lambda(chi_k) != 0
        mu_poly = poly_inv_mod(lam_poly, phi_pm1)
        prod_check = poly_mul_mod(lam_poly, mu_poly, phi_pm1)
        if prod_check != [Fraction(1)]:
            raise AssertionError(f"Inverse check failed for p={p}, k={k}")

        # Exact algebraic norm / resultant Res(Phi_{p-1}, lambda(chi_k)) != 0
        norm_val = poly_norm_mod(lam_poly, phi_pm1)
        if norm_val == 0:
            raise AssertionError(f"Zero norm for lambda(chi_{k}) mod Phi_{p-1}")

        half_eig_prod = poly_mul_mod(half_eig_prod, half_lam, phi_pm1)

        odd_characters_report.append(
            {
                "k": k,
                "lambda_poly": poly_str(lam_poly),
                "B_1_conj_chi_poly": poly_str(b1_conj),
                "inverse_mu_poly": poly_str(mu_poly),
                "lambda_mul_mu_eq_1": prod_check == [Fraction(1)],
                "bernoulli_identity_2pB1_eq_lambda": lam_poly == two_p_b1,
                "exact_norm_resultant": q_str(norm_val),
                "nonzero_certified": norm_val != 0 and prod_check == [Fraction(1)],
            }
        )

    # Because prod_{k odd} (lambda(chi_k) / 2) is Galois-invariant in Q(zeta_{p-1}),
    # it reduces to a rational integer equal to +/- det(M_p^odd)!
    if len(half_eig_prod) != 1 or abs(half_eig_prod[0]) != abs(Fraction(det_Modd_bareiss)):
        raise AssertionError(
            f"Determinant / character product mismatch at p={p}: "
            f"prod={half_eig_prod}, det={det_Modd_bareiss}"
        )

    # --- Track C: Additive Cyclotomic mod Phi_p(x) Residue Symmetry Verification ---
    phi_p = cyclotomic_poly(p)
    # K_p(x) = sum_{a=1}^{p-1} (2a - p) x^a mod Phi_p(x)
    kp_add_poly = poly_mod(
        [Fraction(0)] + [Fraction(2 * a - p) for a in range(1, p)],
        phi_p,
    )
    # K_p(x^{-1}) = sum_{a=1}^{p-1} (2a - p) x^{p - a} mod Phi_p(x)
    kp_inv_poly = poly_mod(
        [Fraction(0)] + [Fraction(2 * (p - b) - p) for b in range(1, p)],
        phi_p,
    )
    additive_odd_symmetry = poly_mod(poly_add(kp_add_poly, kp_inv_poly), phi_p) == []

    # Exact identity: (x - 1) * K_p(x) == p * (x + 1) mod Phi_p(x)
    x_minus_1 = [Fraction(-1), Fraction(1)]
    p_times_x_plus_1 = [Fraction(p), Fraction(p)]
    additive_closed_form = (
        poly_mul_mod(x_minus_1, kp_add_poly, phi_p) == poly_mod(p_times_x_plus_1, phi_p)
    )

    # Explicit inverse of K_p(x) mod Phi_p(x) (proves K_p(zeta_p) != 0)
    kp_add_inv = poly_inv_mod(kp_add_poly, phi_p)
    additive_kernel_invertible = poly_mul_mod(kp_add_poly, kp_add_inv, phi_p) == [Fraction(1)]

    # Verify a canonical pair-symmetric length-6 character alpha = [1, p-1, 1, p-1, h, p-h]
    # is strictly real/palindromic in Q[x]/(Phi_p(x)): P_alpha(x) == P_alpha(x^{-1}) mod Phi_p(x),
    # and all Galois conjugates P_alpha(x^t) remain real/palindromic.
    sample_alpha = [1, p - 1, 1, p - 1, h, p - h]
    galois_palindromic_ok = True
    for t in range(1, p):
        p_t: Poly = []
        p_t_conj: Poly = []
        for a in sample_alpha:
            r = (t * a) % p
            p_t = poly_add(p_t, poly_pow_mod(x_poly, r, phi_p))
            p_t_conj = poly_add(p_t_conj, poly_pow_mod(x_poly, p - r, phi_p))
        if poly_mod(poly_sub(p_t, p_t_conj), phi_p) != []:
            galois_palindromic_ok = False
            break

    if not (
        additive_odd_symmetry
        and additive_closed_form
        and additive_kernel_invertible
        and galois_palindromic_ok
    ):
        raise AssertionError(f"Additive cyclotomic Phi_{p} verification failed")

    # --- Track D: Burnside Orbit Count matching PrimeSymmetryTracks.lean ---
    pair_triples = pair_triple_count(h)
    burnside_orbits = pair_triple_orbit_count(h)
    direct_orbits = direct_galois_orbit_count_prime(p)
    if direct_orbits != burnside_orbits:
        raise AssertionError(
            f"Orbit count mismatch at p={p}: direct={direct_orbits}, burnside={burnside_orbits}"
        )

    return {
        "p": p,
        "h": h,
        "primitive_root_g": g,
        "rank_K_p": rank_Kp,
        "rank_M_odd": rank_Modd,
        "full_rank_certified": rank_Kp == h and rank_Modd == h,
        "det_M_odd": str(det_Modd_bareiss),
        "det_matches_odd_character_product": abs(half_eig_prod[0]) == abs(Fraction(det_Modd_bareiss)),
        "odd_character_product_half_lambda": q_str(half_eig_prod[0]),
        "phi_pm1_degree": poly_deg(phi_pm1),
        "zeta_h_eq_neg_one_mod_phi_pm1": zeta_h_is_neg_one,
        "odd_characters_count": len(odd_characters_report),
        "all_odd_characters_invertible": all(
            c["nonzero_certified"] for c in odd_characters_report
        ),
        "odd_characters": odd_characters_report,
        "additive_cyclotomic_phi_p": {
            "phi_p_degree": poly_deg(phi_p),
            "kernel_odd_symmetry_mod_phi_p": additive_odd_symmetry,
            "closed_form_x_minus_1_K_eq_p_x_plus_1": additive_closed_form,
            "kernel_invertible_mod_phi_p": additive_kernel_invertible,
            "sample_pair_symmetric_galois_palindromic": galois_palindromic_ok,
        },
        "burnside_tracks": {
            "pair_triple_count": pair_triples,
            "burnside_orbit_count": burnside_orbits,
            "direct_orbit_count": direct_orbits,
            "matches_lean_pairTripleOrbitCount": direct_orbits == burnside_orbits,
        },
    }


# =============================================================================
# 5. Composite Modulus m = 33 = 3 * 11 Conductor-Shell Diagnostics
# =============================================================================


def certify_composite_m33_shells() -> dict[str, Any]:
    """
    Certify the exact conductor-shell phenomenon at composite modulus m = 33 = 3 * 11:
      - phi(33) = 20 units, h = 10 odd pairs U_33^+ = {u in (Z/33Z)^* : u < 33/2}.
      - Unit-only odd matrix M_33^{unit, odd} (10 x 10) has exact rank 9 < 10.
      - Exact 1D kernel is spanned by v_ker[a] = Legendre(a / 11) in {-1, +1},
        caused by Euler factor 1 - Legendre(3 / 11) = 1 - 1 = 0 (since 5^2 == 3 mod 11).
      - Augmenting with the conductor-11 divisor shell d = 3 (residues 3u mod 33,
        u in {1, 2, 3, 4, 5}, where B_{1, Legendre(./11)} = -1 != 0) restores exact
        full rank 10 == 10 (both column-augmented 10x15 and row-augmented 15x10).
    """
    m = 33
    units_pos = [a for a in range(1, m // 2 + 1) if math.gcd(a, m) == 1]
    assert len(units_pos) == 10
    assert euler_totient(m) == 20

    # Unit-only odd matrix (10 x 10)
    M_unit: Matrix = [
        [Fraction(2 * ((t * a) % m) - m) for a in units_pos]
        for t in units_pos
    ]
    unit_rank = rank_q(M_unit)
    unit_det = det_q(M_unit)
    ker_basis = nullspace_basis_q(M_unit)

    if unit_rank != 9 or unit_det != 0 or len(ker_basis) != 1:
        raise AssertionError(f"Expected rank 9 and 1D kernel for m=33 unit matrix, got rank={unit_rank}")

    # Normalize kernel vector so entry 0 (a = 1) is +1
    v_ker_raw = ker_basis[0]
    scale = Fraction(1) / v_ker_raw[0]
    v_ker = [x * scale for x in v_ker_raw]

    # Expected Legendre(a / 11) vector on U_33^+
    v_legendre = [Fraction(legendre_symbol(a, 11)) for a in units_pos]
    kernel_matches_legendre = v_ker == v_legendre
    if not kernel_matches_legendre:
        raise AssertionError("m=33 unit kernel does not match Legendre(./11)")

    # Verify M_unit * v_legendre == 0 directly
    mv_check = [
        sum((M_unit[i][j] * v_legendre[j] for j in range(10)), Fraction(0))
        for i in range(10)
    ]
    if any(x != 0 for x in mv_check):
        raise AssertionError("M_unit * v_legendre != 0")

    # Verify quadratic residue witness 5^2 == 3 (mod 11) and Euler factor 1 - Legendre(3/11) == 0
    leg_3_11 = legendre_symbol(3, 11)
    euler_factor_at_3 = 1 - leg_3_11
    quad_witness_ok = (5 * 5) % 11 == 3 and leg_3_11 == 1 and euler_factor_at_3 == 0
    if not quad_witness_ok:
        raise AssertionError("Euler factor check at 3 mod 11 failed")

    # Verify B_{1, Legendre(./11)} = (1/11) * sum_{b=1}^{10} b * Legendre(b/11) == -1
    b1_leg_11 = Fraction(sum(b * legendre_symbol(b, 11) for b in range(1, 11)), 11)
    if b1_leg_11 != Fraction(-1):
        raise AssertionError(f"Expected B_{{1, (./11)}} = -1, got {b1_leg_11}")

    # Conductor-11 divisor shell d = 3: residues 3*u mod 33 for u in {1, 2, 3, 4, 5}
    shell_d3_residues = [3 * u for u in range(1, 6)]
    M_shell_d3_cols: Matrix = [
        [Fraction(2 * ((t * a) % m) - m) for a in shell_d3_residues]
        for t in units_pos
    ]
    # Exact pairing of v_ker with each d = 3 shell column: should be -66 * Legendre(u / 11) != 0
    ker_vs_shell_pairings: list[Fraction] = []
    for col_idx in range(len(shell_d3_residues)):
        pair_val = sum(
            (v_legendre[row_idx] * M_shell_d3_cols[row_idx][col_idx] for row_idx in range(10)),
            Fraction(0),
        )
        expected_val = Fraction(-66 * legendre_symbol(col_idx + 1, 11))
        if pair_val != expected_val or pair_val == 0:
            raise AssertionError(f"Unexpected shell pairing at u={col_idx + 1}: {pair_val}")
        ker_vs_shell_pairings.append(pair_val)

    # Column-augmented 10 x 15 matrix [M_unit | M_shell_d3] -> rank 10
    M_aug_cols: Matrix = [
        M_unit[i] + M_shell_d3_cols[i] for i in range(10)
    ]
    aug_cols_rank = rank_q(M_aug_cols)

    # Row-augmented 15 x 10 matrix [M_unit ; M_shell_d3^T] -> rank 10, trivial kernel
    M_shell_d3_rows: Matrix = [
        [Fraction(2 * ((a * t) % m) - m) for t in units_pos]
        for a in shell_d3_residues
    ]
    M_aug_rows: Matrix = M_unit + M_shell_d3_rows
    aug_rows_rank = rank_q(M_aug_rows)
    aug_rows_ker = nullspace_basis_q(M_aug_rows)

    if aug_cols_rank != 10 or aug_rows_rank != 10 or len(aug_rows_ker) != 0:
        raise AssertionError(
            f"Shell restoration failed: aug_cols_rank={aug_cols_rank}, aug_rows_rank={aug_rows_rank}"
        )

    # Also verify full odd matrix across all 16 odd pairs (d=1: 10, d=3: 5, d=11: 1)
    all_odd_residues = units_pos + shell_d3_residues + [11]
    assert len(all_odd_residues) == 16
    M_full_odd: Matrix = [
        [Fraction(2 * ((t * a) % m) - m) for a in all_odd_residues]
        for t in units_pos
    ]
    full_odd_rank = rank_q(M_full_odd)
    if full_odd_rank != 10:
        raise AssertionError(f"Expected full odd rank 10, got {full_odd_rank}")

    return {
        "m": m,
        "factorization": "3 * 11",
        "totient_phi_33": 20,
        "odd_unit_pairs_h": 10,
        "odd_unit_representatives": units_pos,
        "unit_only_rank": unit_rank,
        "unit_only_det": q_str(unit_det),
        "unit_only_kernel_dim": len(ker_basis),
        "unit_kernel_vector": [int(x) for x in v_ker],
        "unit_kernel_matches_legendre_mod_11": kernel_matches_legendre,
        "euler_factor_obstruction": {
            "quadratic_residue_witness": "5^2 == 3 (mod 11)",
            "legendre_3_over_11": leg_3_11,
            "euler_factor_1_minus_legendre_3_over_11": euler_factor_at_3,
            "vanishes": euler_factor_at_3 == 0,
        },
        "conductor_11_shell_d3": {
            "divisor_d": 3,
            "shell_residues": shell_d3_residues,
            "B_1_legendre_mod_11": q_str(b1_leg_11),
            "B_1_nonzero": b1_leg_11 != 0,
            "kernel_vs_shell_pairings": [q_str(x) for x in ker_vs_shell_pairings],
            "augmented_cols_shape": [10, 15],
            "augmented_cols_rank": aug_cols_rank,
            "augmented_rows_shape": [15, 10],
            "augmented_rows_rank": aug_rows_rank,
            "augmented_rows_kernel_dim": len(aug_rows_ker),
            "full_odd_all_shells_rank": full_odd_rank,
            "full_rank_10_restored": aug_cols_rank == 10 and aug_rows_rank == 10,
        },
    }


# =============================================================================
# 6. Master Certificate Builder & CLI
# =============================================================================


def build_shioda_certificate(
    primes: Sequence[int] = DEFAULT_ODD_PRIMES,
) -> dict[str, Any]:
    """
    Build the complete deterministic exact-Q + cyclotomic Shioda prime symmetry
    and composite m=33 conductor-shell certificate with canonical SHA-256 hash.
    """
    prime_reports = [certify_odd_prime(p) for p in primes]
    m33_report = certify_composite_m33_shells()

    all_primes_full_rank = all(r["full_rank_certified"] for r in prime_reports)
    all_chars_invertible = all(r["all_odd_characters_invertible"] for r in prime_reports)
    all_additive_ok = all(
        all(r["additive_cyclotomic_phi_p"][k] for k in (
            "kernel_odd_symmetry_mod_phi_p",
            "closed_form_x_minus_1_K_eq_p_x_plus_1",
            "kernel_invertible_mod_phi_p",
            "sample_pair_symmetric_galois_palindromic",
        ))
        for r in prime_reports
    )
    all_burnside_ok = all(
        r["burnside_tracks"]["matches_lean_pairTripleOrbitCount"] for r in prime_reports
    )
    m33_ok = (
        m33_report["unit_only_rank"] == 9
        and m33_report["unit_kernel_matches_legendre_mod_11"]
        and m33_report["euler_factor_obstruction"]["vanishes"]
        and m33_report["conductor_11_shell_d3"]["full_rank_10_restored"]
    )

    payload: dict[str, Any] = {
        "schema": "shioda-prime-symmetry-cyclotomic-certificate/v1",
        "arithmetic": "exact_Q_and_cyclotomic_Q_mod_Phi_only",
        "primes_certified": list(primes),
        "prime_count": len(prime_reports),
        "total_odd_characters_inverted": sum(r["odd_characters_count"] for r in prime_reports),
        "prime_results": prime_reports,
        "composite_m33_shells": m33_report,
        "summary": {
            "all_primes_full_rank": all_primes_full_rank,
            "all_odd_characters_explicitly_inverted": all_chars_invertible,
            "all_additive_phi_p_checks_passed": all_additive_ok,
            "all_burnside_orbit_counts_matched": all_burnside_ok,
            "m33_unit_defect_rank_9_and_shell_restored_rank_10": m33_ok,
            "all_checks_passed": (
                all_primes_full_rank
                and all_chars_invertible
                and all_additive_ok
                and all_burnside_ok
                and m33_ok
            ),
        },
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Exact Q and cyclotomic Q[x]/(Phi_n(x)) Shioda prime symmetry & m=33 shell verifier"
    )
    parser.add_argument(
        "--primes",
        type=str,
        help="Optional comma-separated list of odd primes (default: 3..43)",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        help="Optional output path to write deterministic JSON certificate",
    )
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="Print compact summary instead of full per-character polynomial inverses",
    )
    args = parser.parse_args()

    if args.primes:
        primes = tuple(sorted({int(x.strip()) for x in args.primes.split(",") if x.strip()}))
    else:
        primes = DEFAULT_ODD_PRIMES

    cert = build_shioda_certificate(primes)
    full_text = json.dumps(cert, indent=2)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(full_text + "\n")

    if args.summary_only:
        compact = {
            "schema": cert["schema"],
            "primes_certified": cert["primes_certified"],
            "total_odd_characters_inverted": cert["total_odd_characters_inverted"],
            "m33_unit_rank": cert["composite_m33_shells"]["unit_only_rank"],
            "m33_restored_rank": cert["composite_m33_shells"]["conductor_11_shell_d3"]["augmented_cols_rank"],
            "summary": cert["summary"],
            "certificate_sha256": cert["certificate_sha256"],
        }
        print(json.dumps(compact, indent=2))
    else:
        print(full_text)


if __name__ == "__main__":
    main()
