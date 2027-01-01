# Task 08 — Gorenstein Liaison $\Delta_d$ Descent, $\mathrm{GL}_2(\mathbb{Z})$ LLL Reduction & Galois-Orbit Residual Coupling

Formal Lean 4 theorems and zero-dependency exact-$\mathbb{Q}/\mathbb{Z}$ Python certificates generalizing primitive Hodge discriminant descent, non-complete-intersection (non-CI) Gorenstein liaison, 2D lexicographic termination, $\mathrm{GL}_2(\mathbb{Z})$ unimodular lattice reduction, and prime-factor Galois-orbit Fourier residual detection to smooth degree-$d$ hypersurface fourfolds $X_d \subset \mathbb{P}^5$ across $d \in \{4, 6, 33, 50, 114\}$ (highlighting composite degrees $d \in \{6, 33, 50, 114\}$ alongside the quartic baseline $d = 4$).

## Deliverables

1. **[`GorensteinDeltaDDescent.lean`](GorensteinDeltaDDescent.lean)** (`namespace Hodge.GorensteinDeltaD`, Lean `4.33.1` + Mathlib `0df444a3`, also verified on Lean `4.35.0` + Mathlib `56a00585`):
   - Lightweight targeted Mathlib tactic imports (`Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`) with zero compiler warnings and strict standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - **Generalized Degree-$d$ Surface Chern & Discriminant Formulas** (`hodgeDiscriminant`, `primPairingD`, `surfaceSelfIntXd`):
     - Complete-intersection hyperplane section $H^2$: $\langle H^2, H^2 \rangle_{X_d} = d$, $\Delta_d(H^2) = 0$.
     - Plane $\mathbb{P}^2 \subset X_d$: $\Delta_d(\mathbb{P}^2) = (d - 1)^3$ ($27, 125, 32768, 117649, 1442897$ for $d = 4, 6, 33, 50, 114$).
     - Smooth quadric $Q_2 \subset X_d$: $\Delta_d(Q_2) = 2(d - 1)^2(d - 2)$ ($36, 200, 63488, 230496, 2860256$).
     - Cubic scroll $S(1,2) \subset X_d$: $\Delta_d(S(1,2)) = (d - 1)(3 d^2 - 10 d + 9)$ ($51, 285, 94272, 343441, 4277841$).
     - Quartic scroll $S(2,2) \subset X_d$: $\Delta_d(S(2,2)) = 2(d - 2)(2 d^2 - 5 d + 4)$ ($64, 368, 125054, 456384, 5695424$).
     - Strict canonical ladder ordering $0 < \Delta_d(\mathbb{P}^2) < \Delta_d(Q_2) < \Delta_d(S(1,2)) < \Delta_d(S(2,2))$ for all $d \ge 4$.
   - **Theorem 1 (`gorenstein_liaison_shift_law`):** Exact degree-$d$ shift law
     $$\Delta_d(G - S) - \Delta_d(S) = \Delta_d(G) - 2(d \cdot \iota - \deg(S)\deg(G)).$$
   - **Theorem 2 (`ci_link_discriminant_zero_and_level_set_trapped`):** Every CI link $G = k H^2$ satisfies $\Delta_d(G) = 0$ and $\Delta_d(k H^2 - S) = \Delta_d(S)$ identically for all $d, k, \deg(S), \langle S, S \rangle \in \mathbb{Z}$.
   - **Theorem 3 (`non_ci_gorenstein_strict_descent`, `non_ci_strict_descent_nonneg`, `union_disc_non_overlap_cutoff`):** Whenever $\Delta_d(G) < 2(d \cdot \iota - \deg(S)\deg(G))$, $\Delta_d(G - S) < \Delta_d(S)$ strictly escapes the CI level set.
   - **Theorem 4 (`lexPotential_strict_drop_non_ci`, `lexPotential_strict_drop_ci`, `lexicographic_2d_termination`):** Under $0 \le \deg \le D_{\mathrm{cap}}$ and $0 \le \Delta_d$, $\Phi(\Delta_d, \deg) = (D_{\mathrm{cap}} + 1)\Delta_d + \deg$ strictly drops on both horizontal CI degree reductions and vertical non-CI $\Delta_d$ drops, guaranteeing unconditional termination within $\Phi(s_0) + 1$ steps.
   - **Theorem 5 (`gl2_unimodular_preserves_gram_det`, `gauss_lll_shear_strict_norm_drop`, `gauss_lll_reduced_hermite_bound`):** Exact $\mathrm{GL}_2(\mathbb{Z})$ congruence $U^T G U$ preserves $\det(G)$ for $\det(U) \in \{+1, -1\}$, unimodular shear strictly drops $c' = c - 2 q b + q^2 a < c$ when $q(q a - 2 b) < 0$, and Gauss-reduced bases obey $3 a^2 \le 4 \det(G)$.
   - **Concrete Multi-Step Certificates (`descent_and_gl2_cert_d{4,6,33,50,114}`):** Kernel-checked 7-step mixed CI + non-CI descent chains and nontrivial $\mathrm{GL}_2(\mathbb{Z})$ reductions ($\det U = \pm 1$) across all five degrees.

2. **[`hodge_orbit_delta_d_lll_descent.py`](hodge_orbit_delta_d_lll_descent.py)** (pure Python standard library, zero floats/NumPy/PyTorch/mpmath, `< 1s` wall time):
   - Exact integer $\mathrm{GL}_2(\mathbb{Z})$ Lagrange/Gauss & Lovász LLL ($\delta = 3/4$) reduction (`gauss_lll_reduce_2x2`) certifying $\det(U) \in \{\pm 1\}$, $U^T G U = G_{\mathrm{red}}$, $\det(G_{\mathrm{red}}) = \det(G)$, and $2|b| \le a \le c$.
   - Exact degree-$d$ Chern calculator, CI level-set checker, non-CI Gorenstein shift verifier, and 7-step 2D $(\Delta_d, \deg)$ descent trajectories ($D_{\mathrm{cap}} = 200$) matching the Lean certificates.
   - Exact Galois-orbit prime-factor Fourier projector $\Pi_d = E_d P_K$ matching `tasks/07` (`hodge_prime_fourier_residual.py`), built on exact cyclotomic companion $\mathbb{Q}(\zeta_d)$ blocks with integer Ramanujan-sum SPD Gram matrices $B_d$ (certified via exact $LDL^T$), certifying the sharp $\omega(d)$-step spectral sweep $\prod_{k=1}^{\omega(d)}(I - L_d/k) = E_d$ ($\omega = 1, 2, 2, 2, 3$ for $d = 4, 6, 33, 50, 114$), exact pairing preservation $B_d(r, \Pi_d z_0) = B_d(r, z_0) \ne 0$, strict span rank increase ($2 \to 3$), and exact target reconstruction ($r \to 0$).
   - Deterministic JSON export via `--json-out` with `certificate_sha256`.

3. **Tests & Receipt:**
   - [`tests/GorensteinDeltaDDescentTest.lean`](tests/GorensteinDeltaDDescentTest.lean): definitional checks, concrete instantiations, and single-line `#print axioms` audit on all 29 theorems.
   - [`tests/test_gorenstein_delta_d_descent.py`](tests/test_gorenstein_delta_d_descent.py): 13 unit tests covering AST purity, blocked-third-party CLI execution, $\mathrm{GL}_2(\mathbb{Z})$ LLL, degree-$d$ Chern & Gorenstein descent, Galois-orbit residual coupling, LF/token/Markdown hygiene, receipt integrity, and live Lean 4 + `leanchecker -v` replay.
   - [`VERIFICATION_RECEIPT.json`](VERIFICATION_RECEIPT.json): exact byte size, SHA-256, Git blob SHA-1, Lean/leanchecker replay results, and certificate digest.

## Verification Summary across $d \in \{4, 6, 33, 50, 114\}$

| $d$ | Primes ($\omega(d)$) | $\Delta_d(\mathbb{P}^2)$ | $\Delta_d(Q_2)$ | $\Delta_d(S(1,2))$ | $\Delta_d(S(2,2))$ | $\mathrm{GL}_2(\mathbb{Z})$ $\det(U)$ | 2D Descent ($\Delta_d$, 7 steps) | $\mathrm{rank}(\Pi_d)$ | $B_d(r, \Pi_d z_0)$ |
|---:|---|---:|---:|---:|---:|---:|---|---:|---:|
| 4 | $\{2\}$ (1) | 27 | 36 | 51 | 64 | $-1$ | $115 \to 0$ | 2 | $9$ |
| 6 | $\{2, 3\}$ (2) | 125 | 200 | 285 | 368 | $+1$ | $533 \to 0$ | 2 | $16$ |
| 33 | $\{3, 11\}$ (2) | 32,768 | 63,488 | 94,272 | 125,054 | $-1$ | $158,078 \to 0$ | 20 | $1197/20$ |
| 50 | $\{2, 5\}$ (2) | 117,649 | 230,496 | 343,441 | 456,384 | $+1$ | $574,425 \to 0$ | 20 | $60$ |
| 114 | $\{2, 3, 19\}$ (3) | 1,442,897 | 2,860,256 | 4,277,841 | 5,695,424 | $-1$ | $7,139,225 \to 0$ | 36 | $1295/12$ |

## How to Reproduce

```bash
# Run exact-Q/Z coupled pipeline across d in {4, 6, 33, 50, 114}
python -B tasks/08-gorenstein-liaison-delta-d-descent/hodge_orbit_delta_d_lll_descent.py

# Run full unit test suite (including live Lean 4 + leanchecker -v replay when REQUIRE_LEAN=1)
REQUIRE_LEAN=1 python -B -m unittest discover -s tasks/08-gorenstein-liaison-delta-d-descent/tests -p "test_*.py" -v
```
