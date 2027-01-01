# Task 07: Exact Prime-Factor Fourier Projector, Spectral Sweep, OMA Stream Prefix Reduction, and Shioda Prime Symmetry

This directory contains the Phase 3 Lean 4 and exact-$\mathbb{Q}$ / cyclotomic-field deliverables for `hodge-for-programmers`:

1. **[PrimeFourierProjector.lean](PrimeFourierProjector.lean)** — Lean 4 formalization of the prime-factor averaging operators $A_p$, primitive-order projector $E_m = \prod_{p \mid m} (I - A_p)$, character-kernel averaging $P_K$, rational Galois-orbit projector $\Pi = E_m P_K$, positive-semidefinite evolution Laplacian $L_m = \sum_{p \mid m} A_p$, the **finite-step $\omega(m)$-step spectral sweep theorem**, and a concrete **$m = 6$ witness on $\mathbb{Q}^8$**.
2. **[OMAStreamPrefixReduction.lean](OMAStreamPrefixReduction.lean)** — Compiled and kernel-replayed (`leanchecker -v`) stream-prefix stabilization theorem upgrading `OMAInfiniteToFiniteSetReduction.hilbert_basis_infinite_equations_collapse_to_finset`, together with an honest scope audit.
3. **[hodge_prime_fourier_residual.py](hodge_prime_fourier_residual.py)** — Zero-dependency exact-$\mathbb{Q}$ implementation of `LDL^T` SPD pairing validation, orthogonal residual decomposition, Galois-orbit projection, Laplacian energy / damped flow, and a deterministic multi-modulus spectral-sweep certificate over $m \in \{6, 30, 33, 114\}$.
4. **[verify_shioda_prime_symmetry.py](verify_shioda_prime_symmetry.py)** — Zero-dependency exact-$\mathbb{Q}$ and cyclotomic quotient $\mathbb{Q}[x]/(\Phi_n(x))$ verifier certifying full odd rank, explicit polynomial inverses of all 133 odd Dirichlet eigenvalues $2 p B_{1, \overline{\chi_k}}$ across all odd primes $3 \le p \le 43$, additive $\Phi_p(x)$ symmetry, Burnside orbit counts matching `PrimeSymmetryTracks.lean`, and composite $m = 33 = 3 \cdot 11$ conductor-shell rank restoration ($9 \to 10$).
5. **[tests/PrimeFourierProjectorTest.lean](tests/PrimeFourierProjectorTest.lean)** & **[tests/test_prime_fourier_and_shioda.py](tests/test_prime_fourier_and_shioda.py)** — Automated `#print axioms` audit, live Lean 4 + `leanchecker -v` replay, exact Python test suite, hygiene checks, and byte-exact receipt validation.
6. **[upstream_orig/](upstream_orig/)** — Immutable LF-normalized snapshot of the incoming upstream source files (`gemini-code-1798551094747.txt`, `hodge_prime_fourier_residual.py`, `OMAStreamPrefixReduction.lean`, `FINITE_TO_INFINITE_RESEARCH_NOTE.md`, `README_OMAStreamPrefixReduction.md`).

---

## 1. Prime-Factor Fourier Projector and $\omega(m)$-Step Spectral Sweep (`PrimeFourierProjector.lean`)

Using targeted `Mathlib.<Submodule>` imports (no monolithic `import Mathlib`), `PrimeFourierProjector.lean` compiles with **zero warnings**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms** under both **Lean 4.33.1** (Mathlib `0df444a3`) and **Lean 4.35.0** (Mathlib `56a00585`), passing independent kernel replay via `leanchecker -v`.

### Missing Finite-Step Spectral Sweep Theorem (Formalized & Proved)

Because `Module.End K V` is noncommutative in general and lacks a global `CommMonoid` instance in Mathlib, `Finset.prod` cannot be applied directly in `Module.End K V`. We resolve this in four layered theorems inside `namespace Hodge.PrimeFourier`:

1. **Universal commutative-algebra identity (`commuting_idempotent_spectral_sweep`):**
   For any field $K$ with `[CharZero K]`, any `[CommRing R] [Algebra K R]`, and any finite family of idempotents $\{e_i : i \in s\}$ ($e_i^2 = e_i$):
   $$\prod_{k=1}^{|s|} \left(1 - k^{-1} \cdot \sum_{i \in s} e_i\right) = \prod_{i \in s} (1 - e_i).$$
   Proved by `Finset.induction_on s`, decomposing $P = (1 - e_a) P + e_a P$: the $(1 - e_a)$ branch reduces to $(1 - e_a) E_s$ via $L_s E_s = 0$, while the $e_a$ branch peels $k = 1$ to yield $-e_a L_s$ and reindexes $k = j + 1$ via $1 - (j+1)^{-1}(1 + L_s) = \frac{j}{j+1}(1 - j^{-1} L_s)$, producing a scalar multiple of $-e_a (L_s E_s) = 0$.
2. **Commutative subalgebra form (`primeLaplacian_spectral_sweep_subalgebra`):**
   Instantiates the commutative `K`-subalgebra `TSubalgebra K T := (Polynomial.aeval (R := K) T).range` with its natural `CommRing` instance and proves, whenever $T^m = 1$:
   $$\prod_{k=1}^{\omega(m)} \left(1 - k^{-1} \cdot \mathrm{primeLaplacianSub}\; K\; T\; m\right) = \mathrm{primProjSub}\; K\; T\; m.$$
3. **Polynomial-evaluation form (`aeval_spectralSweep_eq_primProj`):**
   $$\mathrm{Polynomial.aeval}\; T \left(\prod_{k=1}^{\omega(m)} \left(1 - k^{-1} \cdot \mathrm{laplacianPoly}\; K\; m\right)\right) = \mathrm{primProj}\; K\; T\; m.$$
4. **Direct `Module.End K V` form (`primeLaplacian_spectral_sweep_noncommProd`):**
   Lifts the identity directly to `Module.End K V` via `Finset.noncommProd` over `Finset.Icc 1 m.primeFactors.card` using `primeLaplacian_sweep_commute`.

### Concrete $m = 6$ Witness on $\mathbb{Q}^8$

With $T_6 \in \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^8)$ acting as a $6$-cycle on coordinates $0\dots 5$ and a $2$-cycle swap on coordinates $6\dots 7$, we prove without `native_decide`:

- `T6_pow_six`: $T_6^6 = 1$
- `six_primeFactors` & `six_primeFactors_card`: $(6 : \mathbb{N}).\mathrm{primeFactors} = \{2, 3\}$ and $\omega(6) = 2$
- `T6_spectral_sweep`: $(1 - L_6)(1 - \tfrac{1}{2} L_6) = E_6$
- `T6_primProj_fixes_u1`: $E_6(1, 0, -1, -1, 0, 1, 0, 0) = (1, 0, -1, -1, 0, 1, 0, 0)$
- `T6_primProj_kills_ones`: $E_6(1, 1, 1, 1, 1, 1, 0, 0) = 0$

In `tests/PrimeFourierProjectorTest.lean`, all 36 exported theorems of `PrimeFourierProjector` plus 5 instantiation tests (41 total) pass single-line `#print axioms` checks with strictly standard axioms $\subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}$.

---

## 2. `OMAStreamPrefixReduction.lean` Compilation & Honest Audit

`OMAStreamPrefixReduction.lean` imports `OMAInfiniteToFiniteSetReduction` (from `patrickkelava1994-bot/rationalhodge@7b000fa6`) and proves:

- `OMAStreamPrefixReduction.homogeneous_stream_stabilizes_at_finite_prefix`: for any countable stream $f : \mathbb{N} \to \mathbb{C}[x_0, \dots, x_n]$ of homogeneous polynomials, there exists $N : \mathbb{N}$ such that $\mathrm{Ideal.span}(\mathrm{range}\; f) = \mathrm{Ideal.span}\{f_0, \dots, f_N\}$ and $\mathrm{projZeroLocus}\; n\; (\mathrm{range}\; f) = \mathrm{projZeroLocus}\; n\; \{f_0, \dots, f_N\}$.

**Audit findings:**
- **Compilation Repairs vs. Untested Upstream Candidate (`upstream_orig/OMAStreamPrefixReduction.lean`):** The incoming `README_OMAStreamPrefixReduction.md` noted it had not been compiled locally. Compiling against the full 21-module transitive dependency closure of `OMAInfiniteToFiniteSetReduction.lean` under Lean 4.33.1 + Mathlib `0df444a3` surfaced three small syntax/elaboration issues, all repaired minimally without altering the theorem statement or mathematical proof:
  1. Added `set_option autoImplicit false` and `open OMAProjectiveLiaisonAdapter` so `projZeroLocus` resolves to `OMAProjectiveLiaisonAdapter.projZeroLocus` (rather than being treated as an unbound auto-implicit variable).
  2. Replaced the illegal in-tactic doc-comment `/-- ... -/` before `let firstIndex` with a standard line comment `-- ...`.
  3. Replaced `simpa [firstIndex, hp]` in `hfirstIndex_spec` with `dsimp only [firstIndex]; rw [dif_pos hp]; exact Classical.choose_spec (hF_sub hp)` so the dependent `if` reduces cleanly.
- **Kernel & Axiom Status:** Compiled cleanly with Lean 4.33.1 (0 warnings, `15.12s`) and independently kernel-replayed via `leanchecker -v OMAStreamPrefixReduction` (`25.46s`, exit 0) and `leanchecker -v OMAInfiniteToFiniteSetReduction` (`25.78s`, exit 0). `#print axioms OMAStreamPrefixReduction.homogeneous_stream_stabilizes_at_finite_prefix` reports only `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).
- **Existential Scope & Conditional Gap:** The theorem is purely existential (Noetherianity gives $\exists N$, not a computable a-priori bound on $N$ from an arbitrary stream). Furthermore, `OMAInfiniteToFiniteSetReduction.lean` does **not** prove the unconditional Hodge conjecture: its end-to-end closure `reduced_finite_venn_section_closes_end_to_end_OMA_hodge` remains conditional on `ClassicalKnownGeometryInputs` and the open geometric hypothesis `FiniteAsymmetricVennSectionHypothesis`.

---

## 3. Exact-$\mathbb{Q}$ Prime-Fourier Residual & Spectral-Sweep Certificate (`hodge_prime_fourier_residual.py`)

Pure Python stdlib (`fractions.Fraction` only; zero floats, zero `numpy`, zero `mpmath`):

- Preserves the full exact `LDL^T` SPD validator, $B$-orthogonal residual decomposition, $m = 6$ ($K = \mathbb{Z}/2\mathbb{Z}$ on $\mathbb{Q}^8$) residual detection and exact target reconstruction, and `--self-test`, `--input`, `--output` CLI flags.
- Adds `build_fourier_sweep_certificate()` (and `--sweep-certificate`) certifying exact $\mathbb{Q}[C_m]$ operator identities and comparing constant-step damped flow $u_{t+1} = (I - \eta L_m) u_t$ ($\eta = 1/\omega(m)$) against the exact $\omega(m)$-step spectral sweep $u_k = (I - k^{-1} L_m) u_{k-1}$ for $m \in \{6, 30, 33, 114\}$:

| $m$ | Prime factors | $\omega(m)$ | $\varphi(m) = \mathrm{rank}(E_m)$ | $\mathrm{rank}(L_m)$ | Damped energy at step $\omega(m)$ | Exact $\omega(m)$-step sweep energies |
|---:|:---|---:|---:|---:|---:|:---|
| $6$ | $2, 3$ | $2$ | $2$ | $4$ | $5/96 > 0$ | $5/2 \to 5/3 \to 0$ |
| $30$ | $2, 3, 5$ | $3$ | $8$ | $22$ | $517/3645 > 0$ | $31/10 \to 3 \to 1/2 \to 0$ |
| $33$ | $3, 11$ | $2$ | $20$ | $13$ | $2/33 > 0$ | $14/11 \to 10/33 \to 0$ |
| $114$ | $2, 3, 19$ | $3$ | $36$ | $78$ | $625/4617 > 0$ | $101/38 \to 29/19 \to 5/38 \to 0$ |

---

## 4. Exact-$\mathbb{Q}$ & Cyclotomic Shioda Prime Symmetry + Composite $m = 33$ Shells (`verify_shioda_prime_symmetry.py`)

Pure Python stdlib with exact $\Phi_n(x) \in \mathbb{Z}[x]$ construction and exact $\mathbb{Q}[x]/(\Phi_n(x))$ division, extended Euclidean GCD inverses, and algebraic norms / resultants $\mathrm{Res}(\Phi_n, \alpha) = \det(M_\alpha)$:

- **Odd primes $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (13 primes, 133 odd characters):**
  - Certifies $\mathrm{rank}_{\mathbb{Q}}(K_p) = \mathrm{rank}_{\mathbb{Q}}(M_p^{\mathrm{odd}}) = (p-1)/2$ and exact nonzero $\det(M_p^{\mathrm{odd}})$ (via both Bareiss and rational Gaussian elimination), forcing complementary-pair symmetry $m_a = m_{p-a}$ for every length-6 Shioda Hodge character.
  - Certifies exact multiplicative Fourier diagonalization in $\mathbb{Q}[x]/(\Phi_{p-1}(x))$ for every odd character $\chi_k$ ($k = 1, 3, \dots, p-2$):
    $$\lambda(\chi_k) = \sum_{a=1}^{p-1} (2a - p)\overline{\chi_k(a)} = 2 p B_{1, \overline{\chi_k}},$$
    together with explicit polynomial inverse $\mu_k(x)$ satisfying $\lambda(\chi_k)\mu_k \equiv 1 \pmod{\Phi_{p-1}(x)}$, nonzero algebraic norm, and exact match $|\prod_{k \text{ odd}} \frac{1}{2}\lambda(\chi_k)| = |\det(M_p^{\mathrm{odd}})|$.
  - Certifies exact additive cyclotomic symmetry in $\mathbb{Q}[x]/(\Phi_p(x))$: $K_p(x^{-1}) \equiv -K_p(x)$, $(x - 1) K_p(x) \equiv p(x + 1)$, explicit invertibility of $K_p(x) \bmod \Phi_p(x)$, and Galois-conjugate real/palindromic invariance of pair-symmetric length-6 characters.
  - Matches Burnside orbit counts `pairTripleOrbitCount((p-1)/2)` from `PrimeSymmetryTracks.lean` against direct orbit enumeration.
- **Composite $m = 33 = 3 \cdot 11$ ($\varphi(33) = 20$, $h = 10$ odd unit pairs):**
  - Unit-only odd matrix $M_{33}^{\mathrm{unit, odd}}$ ($10 \times 10$) has exact rank **$9 < 10$** and 1-dimensional kernel spanned by $v_{\mathrm{ker}}[a] = \left(\frac{a}{11}\right)$ (`[1, -1, 1, 1, -1, -1, -1, -1, 1, 1]` on $U_{33}^+ = [1, 2, 4, 5, 7, 8, 10, 13, 14, 16]$), caused by the vanishing Euler factor $1 - \left(\frac{3}{11}\right) = 1 - 1 = 0$ ($5^2 \equiv 3 \pmod{11}$).
  - Augmenting with the conductor-$11$ divisor shell $d = 3$ (residues $3u \bmod 33$, $u \in \{1, 2, 3, 4, 5\}$, where $B_{1, (\cdot/11)} = -1 \ne 0$ and $v_{\mathrm{ker}}^T \cdot \mathrm{col}_{3u} = -66 \left(\frac{u}{11}\right) \ne 0$) restores exact full rank **$10 = 10$** (both column-augmented $10 \times 15$ and row-augmented $15 \times 10$ with trivial kernel).

---

## 5. Reproducing Verification

```powershell
# Exact Python + Hygiene + Receipt + Live Lean 4 / leanchecker -v replay:
$env:REQUIRE_LEAN = "1"
python -B -m unittest discover -s tasks/07-prime-fourier-galois-projector/tests -p "test_*.py" -v

# Standalone exact Python CLI runs:
python -B tasks/07-prime-fourier-galois-projector/hodge_prime_fourier_residual.py --self-test
python -B tasks/07-prime-fourier-galois-projector/verify_shioda_prime_symmetry.py --summary-only
```
