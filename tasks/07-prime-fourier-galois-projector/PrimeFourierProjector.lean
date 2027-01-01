import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Exact Prime-Factor Fourier Projector, Spectral Sweep, and Galois-Orbit Correspondence

Formalizes the prime-factor averaging operators
`A_p = (1 / p) ∑_{j=0}^{p-1} T^{j (m / p)}`,
the primitive-order projector `E_m = ∏_{p ∣ m} (I - A_p)`,
character-kernel averaging `P_K = (1 / |K|) ∑_{g ∈ K} ρ(g)`,
the rational Galois-orbit projector `Π = E_m ∘ P_K`, the
positive-semidefinite evolution generator `L_m = ∑_{p ∣ m} A_p`,
the exact finite-step `ω(m)`-step spectral sweep identity
`∏_{k=1}^{ω(m)} (I - k⁻¹ L_m) = E_m` in universal commutative-ring,
commutative-subalgebra, polynomial-evaluation, and `Finset.noncommProd` forms,
and a concrete `m = 6` witness on `ℚ^8`.

Working through `Polynomial.aeval T` and its commutative range subalgebra
`TSubalgebra K T` gives commutativity, correspondence realization in `K[T]`,
exact finite-step spectral sweep, and algebraic-subspace preservation without
needing a global `CommMonoid` instance on `Module.End K V`.
-/

set_option autoImplicit false

namespace Hodge.PrimeFourier

open scoped BigOperators

section PolynomialOperators

variable (K : Type*) [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The order-`p` averaging polynomial `(1 / p) ∑_{j < p} X^{j * (m / p)}`. -/
noncomputable def avgPoly (m p : ℕ) : Polynomial K :=
  ((p : K)⁻¹) • ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial K) ^ (j * (m / p))

/-- The primitive-order projector polynomial `∏_{p ∈ m.primeFactors} (1 - avgPoly m p)`. -/
noncomputable def primPoly (m : ℕ) : Polynomial K :=
  ∏ p ∈ m.primeFactors, (1 - avgPoly K m p)

/-- The prime-factor Laplacian polynomial `∑_{p ∈ m.primeFactors} avgPoly m p`. -/
noncomputable def laplacianPoly (m : ℕ) : Polynomial K :=
  ∑ p ∈ m.primeFactors, avgPoly K m p

/-- Order-`p` averaging operator `A_p` on `V` for an endomorphism `T`. -/
noncomputable def avgOp (T : Module.End K V) (m p : ℕ) : Module.End K V :=
  Polynomial.aeval T (avgPoly K m p)

/-- Primitive-order projector `E_m = ∏_{p ∣ m} (I - A_p)` on `V`. -/
noncomputable def primProj (T : Module.End K V) (m : ℕ) : Module.End K V :=
  Polynomial.aeval T (primPoly K m)

/-- Evolution generator `L_m = ∑_{p ∣ m} A_p` on `V`. -/
noncomputable def primeLaplacian (T : Module.End K V) (m : ℕ) : Module.End K V :=
  Polynomial.aeval T (laplacianPoly K m)

theorem avgOp_eq_sum (T : Module.End K V) (m p : ℕ) :
    avgOp K T m p = ((p : K)⁻¹) • ∑ j ∈ Finset.range p, T ^ (j * (m / p)) := by
  simp only [avgOp, avgPoly, map_smul, map_sum, map_pow, Polynomial.aeval_X]

theorem primeLaplacian_eq_sum (T : Module.End K V) (m : ℕ) :
    primeLaplacian K T m = ∑ p ∈ m.primeFactors, avgOp K T m p := by
  simp only [primeLaplacian, laplacianPoly, avgOp, map_sum]

theorem avgOp_comm (T : Module.End K V) (m p q : ℕ) :
    avgOp K T m p * avgOp K T m q = avgOp K T m q * avgOp K T m p := by
  simp only [avgOp, ← map_mul, mul_comm]

theorem primProj_comm_T (T : Module.End K V) (m : ℕ) :
    primProj K T m * T = T * primProj K T m := by
  simpa only [primProj, Polynomial.aeval_X] using
    (show Polynomial.aeval T (primPoly K m) * Polynomial.aeval T Polynomial.X =
        Polynomial.aeval T Polynomial.X * Polynomial.aeval T (primPoly K m) by
      rw [← map_mul, mul_comm, map_mul])

theorem avgOp_idempotent [CharZero K] {T : Module.End K V} {m p : ℕ}
    (hTm : T ^ m = 1) (hp_dvd : p ∣ m) (hp_ne : p ≠ 0) :
    avgOp K T m p * avgOp K T m p = avgOp K T m p := by
  set S : Module.End K V := T ^ (m / p)
  have hSp : S ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hp_dvd, hTm]
  have hsum_eq : ∑ j ∈ Finset.range p, T ^ (j * (m / p)) = ∑ j ∈ Finset.range p, S ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm]
  have hmul_S : S * (∑ j ∈ Finset.range p, S ^ j) = ∑ j ∈ Finset.range p, S ^ j := by
    rw [Finset.mul_sum]
    have hshift : ∀ j, S * S ^ j = S ^ (j + 1) := fun j => (pow_succ' S j).symm
    simp_rw [hshift]
    have h1 : (∑ j ∈ Finset.range p, S ^ (j + 1)) + S ^ 0 =
        (∑ j ∈ Finset.range p, S ^ j) + S ^ p := by
      rw [← Finset.sum_range_succ' (fun j => S ^ j) p,
          ← Finset.sum_range_succ (fun j => S ^ j) p]
    rw [pow_zero, hSp] at h1
    exact add_right_cancel h1
  have hmul_Sk : ∀ k, S ^ k * (∑ j ∈ Finset.range p, S ^ j) = ∑ j ∈ Finset.range p, S ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hmul_S]
  have hsq : (∑ k ∈ Finset.range p, S ^ k) * (∑ j ∈ Finset.range p, S ^ j) =
      (p : K) • (∑ j ∈ Finset.range p, S ^ j) := by
    rw [Finset.sum_mul]
    simp_rw [hmul_Sk]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K]
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  rw [avgOp_eq_sum, hsum_eq, smul_mul_smul_comm, hsq, smul_smul, mul_assoc,
    inv_mul_cancel₀ hpK, mul_one]

private theorem aeval_prod_idempotent (T : Module.End K V) {s : Finset ℕ} {f : ℕ → Polynomial K}
    (hf : ∀ p ∈ s, Polynomial.aeval T (f p) * Polynomial.aeval T (f p) = Polynomial.aeval T (f p)) :
    Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (∏ p ∈ s, f p) =
      Polynomial.aeval T (∏ p ∈ s, f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul]
    have hcomm : Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (f a) =
        Polynomial.aeval T (f a) * Polynomial.aeval T (∏ p ∈ s, f p) := by
      rw [← map_mul, mul_comm, map_mul]
    have ha_idem := hf a (Finset.mem_insert_self a s)
    have hs_idem := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    calc
      (Polynomial.aeval T (f a) * Polynomial.aeval T (∏ p ∈ s, f p)) *
          (Polynomial.aeval T (f a) * Polynomial.aeval T (∏ p ∈ s, f p))
          = Polynomial.aeval T (f a) *
              ((Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (f a)) *
                Polynomial.aeval T (∏ p ∈ s, f p)) := by simp only [mul_assoc]
      _ = (Polynomial.aeval T (f a) * Polynomial.aeval T (f a)) *
            (Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (∏ p ∈ s, f p)) := by
            rw [hcomm]; simp only [mul_assoc]
      _ = Polynomial.aeval T (f a) * Polynomial.aeval T (∏ p ∈ s, f p) := by
            rw [ha_idem, hs_idem]

/-- `E_m` is idempotent whenever `T ^ m = 1`. -/
theorem primProj_idempotent [CharZero K] {T : Module.End K V} {m : ℕ} (hTm : T ^ m = 1) :
    primProj K T m * primProj K T m = primProj K T m := by
  refine aeval_prod_idempotent K T fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hA := avgOp_idempotent K hTm hp_dvd hp_prime.ne_zero
  rw [map_sub, map_one]
  change (1 - avgOp K T m p) * (1 - avgOp K T m p) = 1 - avgOp K T m p
  rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hA, sub_self, sub_zero]

/-- `A_p ∘ E_m = 0` for every prime factor `p` of `m`. -/
theorem avgOp_mul_primProj [CharZero K] {T : Module.End K V} {m p : ℕ}
    (hTm : T ^ m = 1) (hp : p ∈ m.primeFactors) :
    avgOp K T m p * primProj K T m = 0 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hA := avgOp_idempotent K hTm hp_dvd hp_prime.ne_zero
  have hfac : primPoly K m =
      (1 - avgPoly K m p) * ∏ q ∈ m.primeFactors.erase p, (1 - avgPoly K m q) :=
    (Finset.mul_prod_erase m.primeFactors (fun q => 1 - avgPoly K m q) hp).symm
  rw [primProj, hfac, map_mul, ← mul_assoc, map_sub, map_one]
  change (avgOp K T m p * (1 - avgOp K T m p)) * _ = 0
  rw [mul_sub, mul_one, hA, sub_self, zero_mul]

/-- Any `T`-invariant subspace (e.g. algebraic cycle classes) is preserved by `E_m`
    and every polynomial correspondence in `K[T]`. -/
theorem aeval_preserves_submodule (T : Module.End K V) (Alg : Submodule K V)
    (hT : ∀ v ∈ Alg, T v ∈ Alg) (P : Polynomial K) :
    ∀ v ∈ Alg, Polynomial.aeval T P v ∈ Alg := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro v hv
    rw [map_add, LinearMap.add_apply]
    exact Alg.add_mem (hp v hv) (hq v hv)
  | monomial n a =>
    intro v hv
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    apply Alg.smul_mem
    induction n generalizing v with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hT _ (ih v hv)

theorem primProj_preserves_submodule (T : Module.End K V) (m : ℕ) (Alg : Submodule K V)
    (hT : ∀ v ∈ Alg, T v ∈ Alg) :
    ∀ v ∈ Alg, primProj K T m v ∈ Alg :=
  aeval_preserves_submodule K T Alg hT (primPoly K m)

/-- Every lower-order mode (`T^(m/p) v = v` for some prime `p ∣ m`) is killed by `E_m`. -/
theorem primProj_kills_imprimitive [CharZero K] {T : Module.End K V} {m p : ℕ}
    (hp : p ∈ m.primeFactors) {v : V} (hv : (T ^ (m / p)) v = v) :
    primProj K T m v = 0 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hpow : ∀ j, (T ^ (j * (m / p))) v = v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.add_comm, pow_add, Module.End.mul_apply, ih, hv]
  have hAv : avgOp K T m p v = v := by
    rw [avgOp_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    simp_rw [hpow]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hpK, one_smul]
  have hfac : primPoly K m =
      (∏ q ∈ m.primeFactors.erase p, (1 - avgPoly K m q)) * (1 - avgPoly K m p) := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase m.primeFactors (fun q => 1 - avgPoly K m q) hp).symm
  rw [primProj, hfac, map_mul, Module.End.mul_apply, map_sub, map_one, LinearMap.sub_apply]
  change Polynomial.aeval T _ (v - avgOp K T m p v) = 0
  rw [hAv, sub_self, map_zero]

private theorem aeval_eigen (T : Module.End K V) {ζ : K} {v : V} (hv : T v = ζ • v)
    (P : Polynomial K) :
    Polynomial.aeval T P v = (Polynomial.aeval ζ P) • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, add_smul, hp, hq]
  | monomial n a =>
    have hpow : ∀ k, (T ^ k) v = (ζ ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      hpow, smul_smul, Algebra.algebraMap_self, RingHom.id_apply]

/-- Every primitive `m`-th root-of-unity eigenvector (`ζ^m = 1`, `ζ^(m/p) ≠ 1` for `p ∣ m`)
    is fixed identically by `E_m`. -/
theorem primProj_fixes_primitive_eigen {T : Module.End K V} {m : ℕ} {ζ : K} {v : V}
    (hv : T v = ζ • v) (hζm : ζ ^ m = 1)
    (hprim : ∀ p ∈ m.primeFactors, ζ ^ (m / p) ≠ 1) :
    primProj K T m v = v := by
  rw [primProj, aeval_eigen K T hv]
  have hval : Polynomial.aeval ζ (primPoly K m) = 1 := by
    rw [primPoly, map_prod]
    apply Finset.prod_eq_one
    intro p hp
    rw [map_sub, map_one, avgPoly, map_smul, map_sum]
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    set ω : K := ζ ^ (m / p)
    have hωp : ω ^ p = 1 := by rw [← pow_mul, Nat.div_mul_cancel hp_dvd, hζm]
    have hω_ne : ω - 1 ≠ 0 := sub_ne_zero.mpr (hprim p hp)
    have hgeom : ∑ j ∈ Finset.range p, ω ^ j = 0 := by
      have h := geom_sum_mul ω p
      rw [hωp, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right hω_ne
    have hsum_eq :
        ∑ j ∈ Finset.range p,
          Polynomial.aeval ζ ((Polynomial.X : Polynomial K) ^ (j * (m / p))) = 0 := by
      have hterm :
          ∀ j, Polynomial.aeval ζ ((Polynomial.X : Polynomial K) ^ (j * (m / p))) = ω ^ j :=
        fun j => by rw [map_pow, Polynomial.aeval_X, Nat.mul_comm, pow_mul]
      simp_rw [hterm]
      exact hgeom
    rw [hsum_eq, smul_zero, sub_zero]
  rw [hval, one_smul]

end PolynomialOperators

/-! ## Finite-Step Spectral Sweep Theorem -/

section SpectralSweep

variable (K : Type*) [Field K]

private lemma sum_mul_prod_one_sub_eq_zero {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι → R) (hidem : ∀ i ∈ s, e i * e i = e i) :
    (∑ i ∈ s, e i) * (∏ i ∈ s, (1 - e i)) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_prod_erase s (fun j => 1 - e j) hi, ← mul_assoc]
  have hzero : e i * (1 - e i) = 0 := by
    rw [mul_sub, mul_one, hidem i hi, sub_self]
  rw [hzero, zero_mul]

private lemma idem_mul_prod_congr {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (t : Finset α) {u : R} (hu : u * u = u) {f g : α → R}
    (hfg : ∀ x ∈ t, u * f x = u * g x) :
    u * (∏ x ∈ t, f x) = u * (∏ x ∈ t, g x) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have h1 := hfg x (Finset.mem_insert_self x t)
    have h2 := ih (fun y hy => hfg y (Finset.mem_insert_of_mem hy))
    calc
      u * (f x * ∏ y ∈ t, f y) = (u * u) * (f x * ∏ y ∈ t, f y) := by rw [hu]
      _ = (u * f x) * (u * ∏ y ∈ t, f y) := by ring
      _ = (u * g x) * (u * ∏ y ∈ t, g y) := by rw [h1, h2]
      _ = (u * u) * (g x * ∏ y ∈ t, g y) := by ring
      _ = u * (g x * ∏ y ∈ t, g y) := by rw [hu]

private lemma finset_Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma finset_Icc_one_eq_insert_two (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma finset_prod_Icc_two_succ {R : Type*} [CommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∏ k ∈ Finset.Icc 2 (n + 1), f k = ∏ j ∈ Finset.Icc 1 n, f (j + 1) := by
  refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

/-- **Universal Finite-Step Spectral Sweep Theorem** in any commutative `K`-algebra `R`
    over a characteristic-zero field `K`:
    if `{e_i : i ∈ s}` are pairwise commuting idempotents in `R` with sum `L = ∑_{i ∈ s} e_i`,
    then the `|s|`-step spectral sweep equals the primitive projector:
    `∏_{k=1}^{|s|} (1 - k⁻¹ • L) = ∏_{i ∈ s} (1 - e_i)`. -/
theorem commuting_idempotent_spectral_sweep [CharZero K] {R : Type*} [CommRing R] [Algebra K R]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → R)
    (hidem : ∀ i ∈ s, e i * e i = e i) :
    ∏ k ∈ Finset.Icc 1 s.card, (1 - ((k : K)⁻¹) • (∑ i ∈ s, e i)) = ∏ i ∈ s, (1 - e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_idem : e a * e a = e a := hidem a (Finset.mem_insert_self a s)
    have hs_idem : ∀ i ∈ s, e i * e i = e i := fun i hi => hidem i (Finset.mem_insert_of_mem hi)
    have hih : ∏ k ∈ Finset.Icc 1 s.card, (1 - ((k : K)⁻¹) • (∑ i ∈ s, e i)) =
        ∏ i ∈ s, (1 - e i) := ih hs_idem
    set n : ℕ := s.card
    set L_s : R := ∑ i ∈ s, e i
    set E_s : R := ∏ i ∈ s, (1 - e i)
    set P : R := ∏ k ∈ Finset.Icc 1 (n + 1), (1 - ((k : K)⁻¹) • (e a + L_s))
    have hLE : L_s * E_s = 0 := sum_mul_prod_one_sub_eq_zero s e hs_idem
    have h1a_idem : (1 - e a) * (1 - e a) = 1 - e a := by
      calc
        (1 - e a) * (1 - e a) = 1 - e a - e a + e a * e a := by ring
        _ = 1 - e a := by rw [ha_idem]; ring
    have h1a_ea : (1 - e a) * e a = 0 := by
      rw [sub_mul, one_mul, ha_idem, sub_self]
    have hpart1 : (1 - e a) * P = (1 - e a) * E_s := by
      have hcongr : (1 - e a) * P =
          (1 - e a) * ∏ k ∈ Finset.Icc 1 (n + 1), (1 - ((k : K)⁻¹) • L_s) := by
        refine idem_mul_prod_congr (Finset.Icc 1 (n + 1)) h1a_idem fun k _ => ?_
        rw [smul_add, mul_sub, mul_one, mul_add, mul_smul_comm, mul_smul_comm, h1a_ea,
          smul_zero, zero_add, mul_sub, mul_one, mul_smul_comm]
      have hpeel : ∏ k ∈ Finset.Icc 1 (n + 1), (1 - ((k : K)⁻¹) • L_s) = E_s := by
        have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
          simp only [Finset.mem_Icc]; omega
        rw [finset_Icc_one_succ, Finset.prod_insert hnotmem, hih, sub_mul, one_mul,
          smul_mul_assoc, hLE, smul_zero, sub_zero]
      rw [hcongr, hpeel]
    have hpart2 : e a * P = 0 := by
      have hnotmem1 : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by
        simp only [Finset.mem_Icc]; omega
      have hP_split : P =
          (1 - ((1 : ℕ) : K)⁻¹ • (e a + L_s)) *
            ∏ k ∈ Finset.Icc 2 (n + 1), (1 - ((k : K)⁻¹) • (e a + L_s)) := by
        dsimp only [P]
        rw [finset_Icc_one_eq_insert_two, Finset.prod_insert hnotmem1]
      have hhead : e a * (1 - ((1 : ℕ) : K)⁻¹ • (e a + L_s)) = -(e a * L_s) := by
        simp only [Nat.cast_one, inv_one, one_smul]
        rw [mul_sub, mul_one, mul_add, ha_idem]
        ring
      have htail :
          e a * ∏ k ∈ Finset.Icc 2 (n + 1), (1 - ((k : K)⁻¹) • (e a + L_s)) =
            (∏ j ∈ Finset.Icc 1 n, ((j : K) / ((j + 1 : ℕ) : K))) • (e a * E_s) := by
        rw [finset_prod_Icc_two_succ]
        have hstep :
            e a * ∏ j ∈ Finset.Icc 1 n, (1 - (((j + 1 : ℕ) : K)⁻¹) • (e a + L_s)) =
              e a * ∏ j ∈ Finset.Icc 1 n,
                (((j : K) / ((j + 1 : ℕ) : K)) • (1 - ((j : K)⁻¹) • L_s)) := by
          refine idem_mul_prod_congr (Finset.Icc 1 n) ha_idem fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hjK : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hj1K : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hc1 : (1 : K) - (((j + 1 : ℕ) : K)⁻¹) = (j : K) / ((j + 1 : ℕ) : K) := by
            push_cast
            field_simp [hj1K]
            ring
          have hc2 : ((j : K) / ((j + 1 : ℕ) : K)) * (j : K)⁻¹ = (((j + 1 : ℕ) : K)⁻¹) := by
            field_simp [hjK, hj1K]
          rw [smul_add, mul_sub, mul_one, mul_add, mul_smul_comm, mul_smul_comm, ha_idem]
          rw [mul_smul_comm, mul_sub, mul_one, mul_smul_comm, smul_sub, smul_smul, hc2, ← hc1]
          rw [sub_smul, one_smul]
          abel
        have hprod_smul :
            ∏ j ∈ Finset.Icc 1 n, (((j : K) / ((j + 1 : ℕ) : K)) • (1 - ((j : K)⁻¹) • L_s)) =
              (∏ j ∈ Finset.Icc 1 n, ((j : K) / ((j + 1 : ℕ) : K))) •
                ∏ j ∈ Finset.Icc 1 n, (1 - ((j : K)⁻¹) • L_s) := by
          simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
        rw [hstep, hprod_smul, hih, mul_smul_comm]
      calc
        e a * P = (e a * e a) *
            ((1 - ((1 : ℕ) : K)⁻¹ • (e a + L_s)) *
              ∏ k ∈ Finset.Icc 2 (n + 1), (1 - ((k : K)⁻¹) • (e a + L_s))) := by
              rw [ha_idem, hP_split]
        _ = (e a * (1 - ((1 : ℕ) : K)⁻¹ • (e a + L_s))) *
              (e a * ∏ k ∈ Finset.Icc 2 (n + 1), (1 - ((k : K)⁻¹) • (e a + L_s))) := by ring
        _ = (-(e a * L_s)) *
              ((∏ j ∈ Finset.Icc 1 n, ((j : K) / ((j + 1 : ℕ) : K))) • (e a * E_s)) := by
              rw [hhead, htail]
        _ = -((∏ j ∈ Finset.Icc 1 n, ((j : K) / ((j + 1 : ℕ) : K))) •
              ((e a * e a) * (L_s * E_s))) := by
              rw [neg_mul, mul_smul_comm]
              congr 1
              congr 1
              ring
        _ = 0 := by rw [hLE, mul_zero, smul_zero, neg_zero]
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.prod_insert ha]
    change P = (1 - e a) * E_s
    calc
      P = (1 - e a) * P + e a * P := by ring
      _ = (1 - e a) * E_s + 0 := by rw [hpart1, hpart2]
      _ = (1 - e a) * E_s := add_zero _

section OperatorSpectralSweep

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The commutative `K`-subalgebra `K[T] ⊆ Module.End K V` generated by `T`. -/
noncomputable def TSubalgebra (T : Module.End K V) : Subalgebra K (Module.End K V) :=
  (Polynomial.aeval (R := K) T).range

/-- Natural `CommRing` instance on `TSubalgebra K T` inherited from `Polynomial K`. -/
noncomputable instance instCommRingTSubalgebra (T : Module.End K V) :
    CommRing (TSubalgebra K T) :=
  { (inferInstance : Ring (TSubalgebra K T)) with
    mul_comm := fun x y => by
      rcases x with ⟨_, p, rfl⟩
      rcases y with ⟨_, q, rfl⟩
      apply Subtype.ext
      change Polynomial.aeval T p * Polynomial.aeval T q =
        Polynomial.aeval T q * Polynomial.aeval T p
      rw [← map_mul, mul_comm, map_mul] }

/-- Order-`p` averaging operator `A_p` inside the commutative subalgebra `TSubalgebra K T`. -/
noncomputable def avgOpSub (T : Module.End K V) (m p : ℕ) : TSubalgebra K T :=
  ⟨avgOp K T m p, avgPoly K m p, rfl⟩

/-- Evolution generator `L_m = ∑_{p ∣ m} A_p` inside `TSubalgebra K T`. -/
noncomputable def primeLaplacianSub (T : Module.End K V) (m : ℕ) : TSubalgebra K T :=
  ⟨primeLaplacian K T m, laplacianPoly K m, rfl⟩

/-- Primitive projector `E_m = ∏_{p ∣ m} (1 - A_p)` inside `TSubalgebra K T`. -/
noncomputable def primProjSub (T : Module.End K V) (m : ℕ) : TSubalgebra K T :=
  ⟨primProj K T m, primPoly K m, rfl⟩

theorem primeLaplacianSub_val (T : Module.End K V) (m : ℕ) :
    (primeLaplacianSub K T m).val = primeLaplacian K T m := rfl

theorem primProjSub_val (T : Module.End K V) (m : ℕ) :
    (primProjSub K T m).val = primProj K T m := rfl

private lemma sum_avgOpSub (T : Module.End K V) (m : ℕ) :
    ∑ p ∈ m.primeFactors, avgOpSub K T m p = primeLaplacianSub K T m := by
  apply Subtype.ext
  change (TSubalgebra K T).val (∑ p ∈ m.primeFactors, avgOpSub K T m p) = primeLaplacian K T m
  rw [map_sum]
  exact (primeLaplacian_eq_sum K T m).symm

private lemma prod_one_sub_avgOpSub (T : Module.End K V) (m : ℕ) :
    ∏ p ∈ m.primeFactors, (1 - avgOpSub K T m p) = primProjSub K T m := by
  let φ : Polynomial K →ₐ[K] TSubalgebra K T := (Polynomial.aeval (R := K) T).rangeRestrict
  have h1 : ∀ p, 1 - avgOpSub K T m p = φ (1 - avgPoly K m p) := fun p => by
    apply Subtype.ext
    change (1 - avgOp K T m p) = Polynomial.aeval T (1 - avgPoly K m p)
    rw [map_sub, map_one, avgOp]
  simp_rw [h1]
  rw [← map_prod]
  apply Subtype.ext
  rfl

/-- **(a) Subalgebra Spectral Sweep:**
    In `TSubalgebra K T`, `∏_{k=1}^{ω(m)} (1 - k⁻¹ • L_m) = E_m`. -/
theorem primeLaplacian_spectral_sweep_subalgebra [CharZero K] {T : Module.End K V} {m : ℕ}
    (hTm : T ^ m = 1) :
    ∏ k ∈ Finset.Icc 1 m.primeFactors.card,
        (1 - ((k : K)⁻¹) • primeLaplacianSub K T m) =
      primProjSub K T m := by
  have hidem : ∀ p ∈ m.primeFactors, avgOpSub K T m p * avgOpSub K T m p = avgOpSub K T m p := by
    intro p hp
    apply Subtype.ext
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact avgOp_idempotent K hTm hp_dvd hp_prime.ne_zero
  rw [← sum_avgOpSub K T m, ← prod_one_sub_avgOpSub K T m]
  exact commuting_idempotent_spectral_sweep K m.primeFactors (avgOpSub K T m) hidem

/-- **(b) Polynomial-Evaluation Spectral Sweep:**
    Evaluating the `ω(m)`-step sweep polynomial at `T` yields `primProj K T m`. -/
theorem aeval_spectralSweep_eq_primProj [CharZero K] {T : Module.End K V} {m : ℕ}
    (hTm : T ^ m = 1) :
    Polynomial.aeval T
        (∏ k ∈ Finset.Icc 1 m.primeFactors.card,
          (1 - ((k : K)⁻¹) • laplacianPoly K m)) =
      primProj K T m := by
  let φ : Polynomial K →ₐ[K] TSubalgebra K T := (Polynomial.aeval (R := K) T).rangeRestrict
  have hsub :
      φ (∏ k ∈ Finset.Icc 1 m.primeFactors.card, (1 - ((k : K)⁻¹) • laplacianPoly K m)) =
        primProjSub K T m := by
    rw [map_prod]
    have hterm :
        ∀ k : ℕ, φ (1 - ((k : K)⁻¹) • laplacianPoly K m) =
          1 - ((k : K)⁻¹) • primeLaplacianSub K T m := fun k => by
      apply Subtype.ext
      change Polynomial.aeval T (1 - ((k : K)⁻¹) • laplacianPoly K m) =
        1 - ((k : K)⁻¹) • primeLaplacian K T m
      rw [map_sub, map_one, map_smul, primeLaplacian]
    simp_rw [hterm]
    exact primeLaplacian_spectral_sweep_subalgebra K hTm
  exact congrArg Subtype.val hsub

theorem primeLaplacian_sweep_commute (T : Module.End K V) (m : ℕ) :
    Set.Pairwise (↑(Finset.Icc 1 m.primeFactors.card))
      (Function.onFun Commute fun k : ℕ => 1 - ((k : K)⁻¹) • primeLaplacian K T m) := by
  intro a _ b _ _
  show (1 - ((a : K)⁻¹) • primeLaplacian K T m) * (1 - ((b : K)⁻¹) • primeLaplacian K T m) =
    (1 - ((b : K)⁻¹) • primeLaplacian K T m) * (1 - ((a : K)⁻¹) • primeLaplacian K T m)
  change ((1 - ((a : K)⁻¹) • primeLaplacianSub K T m) *
      (1 - ((b : K)⁻¹) • primeLaplacianSub K T m)).val =
    ((1 - ((b : K)⁻¹) • primeLaplacianSub K T m) *
      (1 - ((a : K)⁻¹) • primeLaplacianSub K T m)).val
  rw [mul_comm]

private lemma subalgebra_val_prod_eq_noncommProd {T : Module.End K V} {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → TSubalgebra K T)
    (hcomm : Set.Pairwise (↑s) (Function.onFun Commute fun a => (f a).val)) :
    (∏ a ∈ s, f a).val = s.noncommProd (fun a => (f a).val) hcomm := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcomm_s : Set.Pairwise (↑s) (Function.onFun Commute fun x => (f x).val) :=
      hcomm.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.noncommProd_insert_of_notMem s a (fun x => (f x).val)
      hcomm ha]
    change (f a).val * (∏ x ∈ s, f x).val = (f a).val * s.noncommProd (fun x => (f x).val) hcomm_s
    rw [ih hcomm_s]

/-- **(c) Direct `Module.End K V` Spectral Sweep (`Finset.noncommProd`):**
    The `ω(m)`-step noncommutative product of `1 - k⁻¹ • primeLaplacian K T m`
    in `Module.End K V` equals `primProj K T m`. -/
theorem primeLaplacian_spectral_sweep_noncommProd [CharZero K] {T : Module.End K V} {m : ℕ}
    (hTm : T ^ m = 1) :
    (Finset.Icc 1 m.primeFactors.card).noncommProd
        (fun k => 1 - ((k : K)⁻¹) • primeLaplacian K T m)
        (primeLaplacian_sweep_commute K T m) =
      primProj K T m := by
  let fSub : ℕ → TSubalgebra K T := fun k => 1 - ((k : K)⁻¹) • primeLaplacianSub K T m
  have hval :
      (∏ k ∈ Finset.Icc 1 m.primeFactors.card, fSub k).val = primProj K T m :=
    congrArg Subtype.val (primeLaplacian_spectral_sweep_subalgebra K hTm)
  have hnc :=
    subalgebra_val_prod_eq_noncommProd K (Finset.Icc 1 m.primeFactors.card) fSub
      (primeLaplacian_sweep_commute K T m)
  exact hnc.symm.trans hval

end OperatorSpectralSweep

end SpectralSweep

/-! ## Character-Kernel Averaging and Rational Galois-Orbit Projector -/

section CharacterKernel

variable (K : Type*) [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Group-averaging correspondence `P_G = (1 / |G|) ∑_{g ∈ G} ρ(g)` for a finite group `G`. -/
noncomputable def kernelAvgOp {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K V) : Module.End K V :=
  ((Fintype.card G : K)⁻¹) • ∑ g : G, ρ g

theorem kernelAvgOp_idempotent [CharZero K] {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K V) :
    kernelAvgOp K ρ * kernelAvgOp K ρ = kernelAvgOp K ρ := by
  have hGne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : ∀ g : G, ρ g * (∑ h : G, ρ h) = ∑ h : G, ρ h := by
    intro g
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h)
  rw [kernelAvgOp, smul_mul_smul_comm, Finset.sum_mul]
  simp_rw [hmul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    mul_assoc, inv_mul_cancel₀ hGne, mul_one]

theorem kernelAvgOp_preserves_submodule {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K V) (Alg : Submodule K V)
    (hρ : ∀ g : G, ∀ v ∈ Alg, ρ g v ∈ Alg) :
    ∀ v ∈ Alg, kernelAvgOp K ρ v ∈ Alg := by
  intro v hv
  rw [kernelAvgOp, LinearMap.smul_apply, LinearMap.sum_apply]
  exact Alg.smul_mem _ (Alg.sum_mem fun g _ => hρ g v hv)

/-- Combined rational Galois-orbit projector `Π = E_m ∘ P_K`. -/
noncomputable def galoisOrbitProj {G : Type*} [Group G] [Fintype G]
    (T : Module.End K V) (m : ℕ) (ρ : G →* Module.End K V) : Module.End K V :=
  primProj K T m * kernelAvgOp K ρ

private theorem aeval_comm_of_comm {T R : Module.End K V} (h : T * R = R * T)
    (P : Polynomial K) :
    Polynomial.aeval T P * R = R * Polynomial.aeval T P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    have hpow : ∀ k, T ^ k * R = R * T ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, mul_smul_comm, hpow]

theorem galoisOrbitProj_idempotent [CharZero K] {G : Type*} [Group G] [Fintype G]
    {T : Module.End K V} {m : ℕ} {ρ : G →* Module.End K V}
    (hTm : T ^ m = 1) (hcomm : ∀ g : G, T * ρ g = ρ g * T) :
    galoisOrbitProj K T m ρ * galoisOrbitProj K T m ρ = galoisOrbitProj K T m ρ := by
  have hTK : T * kernelAvgOp K ρ = kernelAvgOp K ρ * T := by
    rw [kernelAvgOp, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun g _ => hcomm g
  have hEK : primProj K T m * kernelAvgOp K ρ = kernelAvgOp K ρ * primProj K T m :=
    aeval_comm_of_comm K hTK (primPoly K m)
  rw [galoisOrbitProj]
  calc
    (primProj K T m * kernelAvgOp K ρ) * (primProj K T m * kernelAvgOp K ρ)
        = primProj K T m * ((kernelAvgOp K ρ * primProj K T m) * kernelAvgOp K ρ) := by
          simp only [mul_assoc]
    _ = (primProj K T m * primProj K T m) * (kernelAvgOp K ρ * kernelAvgOp K ρ) := by
          rw [← hEK]; simp only [mul_assoc]
    _ = primProj K T m * kernelAvgOp K ρ := by
          rw [primProj_idempotent K hTm, kernelAvgOp_idempotent K ρ]

theorem galoisOrbitProj_preserves_submodule {G : Type*} [Group G] [Fintype G]
    (T : Module.End K V) (m : ℕ) (ρ : G →* Module.End K V) (Alg : Submodule K V)
    (hT : ∀ v ∈ Alg, T v ∈ Alg) (hρ : ∀ g : G, ∀ v ∈ Alg, ρ g v ∈ Alg) :
    ∀ v ∈ Alg, galoisOrbitProj K T m ρ v ∈ Alg := by
  intro v hv
  exact primProj_preserves_submodule K T m Alg hT _ (kernelAvgOp_preserves_submodule K ρ Alg hρ v hv)

end CharacterKernel

/-! ## Rational Hodge–Riemann Pairing `B`, Residual Detection, and Evolution Laplacian -/

section PairingAndEvolution

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem pow_isometry {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y) (k : ℕ) (x y : V) :
    B ((T ^ k) x) ((T ^ k) y) = B x y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hT_inv, ih]

theorem avgOp_selfAdjoint {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m p : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hTm : T ^ m = 1) (hp_dvd : p ∣ m) (hp_pos : 0 < p) (x y : V) :
    B (avgOp ℚ T m p x) y = B x (avgOp ℚ T m p y) := by
  set S : Module.End ℚ V := T ^ (m / p)
  have hSp : S ^ p = 1 := by rw [← pow_mul, Nat.div_mul_cancel hp_dvd, hTm]
  have hS_inv : ∀ k u w, B ((S ^ k) u) ((S ^ k) w) = B u w := fun k u w => by
    have : S ^ k = T ^ ((m / p) * k) := (pow_mul T (m / p) k).symm
    rw [this]; exact pow_isometry hT_inv _ u w
  have hsum_eq : ∑ j ∈ Finset.range p, T ^ (j * (m / p)) = ∑ j ∈ Finset.range p, S ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm]
  rw [avgOp_eq_sum, hsum_eq, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_bij (fun j _ => (p - j) % p) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
    · omega
    · subst h1
      have hm2 : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.sub_zero, Nat.mod_self, hm2] at heq
      omega
    · subst h2
      have hm1 : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.sub_zero, Nat.mod_self, hm1] at heq
      omega
    · have hm1 : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
      have hm2 : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2] at heq
      omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨(p - k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp_pos), ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have h1 : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
      rw [h1, show p - (p - k) = k by omega, Nat.mod_eq_of_lt hk]
  · intro j hj
    rw [Finset.mem_range] at hj
    have hinv : S ^ ((p - j) % p) * S ^ j = 1 := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [Nat.mod_eq_of_lt (by omega), ← pow_add, show p - j + j = p by omega, hSp]
    calc
      B ((S ^ j) x) y = B ((S ^ ((p - j) % p)) ((S ^ j) x)) ((S ^ ((p - j) % p)) y) :=
        (hS_inv _ _ _).symm
      _ = B ((S ^ ((p - j) % p) * S ^ j) x) ((S ^ ((p - j) % p)) y) := rfl
      _ = B x ((S ^ ((p - j) % p)) y) := by rw [hinv]; rfl

private theorem aeval_prod_selfAdjoint {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V}
    {s : Finset ℕ} {f : ℕ → Polynomial ℚ}
    (hf : ∀ p ∈ s, ∀ x y, B (Polynomial.aeval T (f p) x) y = B x (Polynomial.aeval T (f p) y)) :
    ∀ x y, B (Polynomial.aeval T (∏ p ∈ s, f p) x) y =
      B x (Polynomial.aeval T (∏ p ∈ s, f p) y) := by
  induction s using Finset.induction_on with
  | empty => intro x y; simp
  | @insert a s ha ih =>
    intro x y
    rw [Finset.prod_insert ha, map_mul, Module.End.mul_apply]
    have hcomm : Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (f a) =
        Polynomial.aeval T (f a) * Polynomial.aeval T (∏ p ∈ s, f p) := by
      rw [← map_mul, mul_comm, map_mul]
    rw [hf a (Finset.mem_insert_self a s), ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]
    change B x ((Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (f a)) y) = _
    rw [hcomm]

theorem primProj_selfAdjoint {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y) (hTm : T ^ m = 1) (x y : V) :
    B (primProj ℚ T m x) y = B x (primProj ℚ T m y) := by
  refine aeval_prod_selfAdjoint (fun p hp u w => ?_) x y
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  rw [map_sub, map_one, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    map_sub]
  change B u w - B (avgOp ℚ T m p u) w = B u w - B u (avgOp ℚ T m p w)
  rw [avgOp_selfAdjoint hT_inv hTm hp_dvd hp_prime.pos]

theorem kernelAvgOp_selfAdjoint {G : Type*} [Group G] [Fintype G]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ρ : G →* Module.End ℚ V}
    (hρ_inv : ∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y) (x y : V) :
    B (kernelAvgOp ℚ ρ x) y = B x (kernelAvgOp ℚ ρ y) := by
  rw [kernelAvgOp, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  have hterm : ∀ g : G, B (ρ g x) y = B x (ρ g⁻¹ y) := fun g => by
    calc
      B (ρ g x) y = B (ρ g⁻¹ (ρ g x)) (ρ g⁻¹ y) := (hρ_inv g⁻¹ _ _).symm
      _ = B ((ρ g⁻¹ * ρ g) x) (ρ g⁻¹ y) := rfl
      _ = B x (ρ g⁻¹ y) := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => B x (ρ g y))

theorem galoisOrbitProj_selfAdjoint {G : Type*} [Group G] [Fintype G]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ} {ρ : G →* Module.End ℚ V}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hρ_inv : ∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y)
    (hTm : T ^ m = 1) (hcomm : ∀ g : G, T * ρ g = ρ g * T) (x y : V) :
    B (galoisOrbitProj ℚ T m ρ x) y = B x (galoisOrbitProj ℚ T m ρ y) := by
  have hTK : T * kernelAvgOp ℚ ρ = kernelAvgOp ℚ ρ * T := by
    rw [kernelAvgOp, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun g _ => hcomm g
  have hEK : primProj ℚ T m * kernelAvgOp ℚ ρ = kernelAvgOp ℚ ρ * primProj ℚ T m :=
    aeval_comm_of_comm ℚ hTK (primPoly ℚ m)
  rw [galoisOrbitProj, Module.End.mul_apply, primProj_selfAdjoint hT_inv hTm,
    kernelAvgOp_selfAdjoint hρ_inv]
  change B x ((kernelAvgOp ℚ ρ * primProj ℚ T m) y) = _
  rw [← hEK]

/-- **Exact residual-detection bridge:**
    For a target residual `r` in the primitive Galois orbit (`Π r = r`) and any
    algebraic seed `z₀ ∈ Alg`, the projected cycle `z := Π z₀` lies in `Alg`
    and satisfies `B r z = B r z₀` (so `B r z ≠ 0 ↔ B r z₀ ≠ 0`). -/
theorem galoisOrbitProj_residual_detect {G : Type*} [Group G] [Fintype G]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ} {ρ : G →* Module.End ℚ V}
    (Alg : Submodule ℚ V)
    (hT_alg : ∀ v ∈ Alg, T v ∈ Alg) (hρ_alg : ∀ g : G, ∀ v ∈ Alg, ρ g v ∈ Alg)
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hρ_inv : ∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y)
    (hTm : T ^ m = 1) (hcomm : ∀ g : G, T * ρ g = ρ g * T)
    {r z₀ : V} (hr : galoisOrbitProj ℚ T m ρ r = r) (hz₀ : z₀ ∈ Alg) :
    galoisOrbitProj ℚ T m ρ z₀ ∈ Alg ∧
      B r (galoisOrbitProj ℚ T m ρ z₀) = B r z₀ := by
  refine ⟨galoisOrbitProj_preserves_submodule ℚ T m ρ Alg hT_alg hρ_alg z₀ hz₀, ?_⟩
  rw [← galoisOrbitProj_selfAdjoint hT_inv hρ_inv hTm hcomm, hr]

/-- **Positive semidefiniteness of the evolution Laplacian `L_m = ∑_{p ∣ m} A_p`:**
    `B (L_m v) v = ∑_{p ∣ m} B (A_p v) (A_p v) ≥ 0`. -/
theorem primeLaplacian_energy {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y) (hTm : T ^ m = 1) (v : V) :
    B (primeLaplacian ℚ T m v) v =
      ∑ p ∈ m.primeFactors, B (avgOp ℚ T m p v) (avgOp ℚ T m p v) := by
  rw [primeLaplacian_eq_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hA := avgOp_idempotent ℚ hTm hp_dvd hp_prime.ne_zero
  calc
    B (avgOp ℚ T m p v) v = B ((avgOp ℚ T m p * avgOp ℚ T m p) v) v := by rw [hA]
    _ = B (avgOp ℚ T m p v) (avgOp ℚ T m p v) :=
      avgOp_selfAdjoint hT_inv hTm hp_dvd hp_prime.pos _ _

theorem primeLaplacian_psd {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hB_nonneg : ∀ x, 0 ≤ B x x) (hTm : T ^ m = 1) (v : V) :
    0 ≤ B (primeLaplacian ℚ T m v) v := by
  rw [primeLaplacian_energy hT_inv hTm]
  exact Finset.sum_nonneg fun p _ => hB_nonneg _

/-- **Equilibrium characterization of `du/dt = -L_m u`:**
    When `B` is positive definite, `ker L_m = range E_m`. -/
theorem primeLaplacian_ker_eq_primProj_range {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    {T : Module.End ℚ V} {m : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hB_pos : ∀ x, x ≠ 0 → 0 < B x x) (hTm : T ^ m = 1) :
    LinearMap.ker (primeLaplacian ℚ T m) = LinearMap.range (primProj ℚ T m) := by
  have hB_nonneg : ∀ x, 0 ≤ B x x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    · exact le_of_lt (hB_pos x hx)
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hv
    have hE0 : ∑ p ∈ m.primeFactors, B (avgOp ℚ T m p v) (avgOp ℚ T m p v) = 0 := by
      rw [← primeLaplacian_energy hT_inv hTm, hv, map_zero, LinearMap.zero_apply]
    have hall : ∀ p ∈ m.primeFactors, avgOp ℚ T m p v = 0 := by
      intro p hp
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hB_nonneg _)).mp hE0 p hp
      by_contra hne
      linarith [hB_pos _ hne]
    refine ⟨v, ?_⟩
    have hfix : ∀ s : Finset ℕ, (∀ p ∈ s, avgOp ℚ T m p v = 0) →
        Polynomial.aeval T (∏ p ∈ s, (1 - avgPoly ℚ m p)) v = v := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, map_mul, Module.End.mul_apply,
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)),
          map_sub, map_one, LinearMap.sub_apply]
        change v - avgOp ℚ T m a v = v
        rw [hs a (Finset.mem_insert_self a s), sub_zero]
    exact hfix m.primeFactors hall
  · rintro ⟨w, rfl⟩
    rw [primeLaplacian_eq_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    change (avgOp ℚ T m p * primProj ℚ T m) w = 0
    rw [avgOp_mul_primProj ℚ hTm hp, LinearMap.zero_apply]

end PairingAndEvolution

/-! ## Concrete `m = 6` Witness on `ℚ^8` -/

section ConcreteWitnessM6

/-- Block-diagonal permutation operator on `ℚ^8`:
    a `6`-cycle on coordinates `0..5` and a `2`-cycle swap on coordinates `6..7`. -/
def T6 : Module.End ℚ (Fin 8 → ℚ) where
  toFun v := ![v 5, v 0, v 1, v 2, v 3, v 4, v 7, v 6]
  map_add' u v := by
    funext i
    fin_cases i <;> simp
  map_smul' c v := by
    funext i
    fin_cases i <;> simp

private lemma T6_apply (v : Fin 8 → ℚ) :
    T6 v = ![v 5, v 0, v 1, v 2, v 3, v 4, v 7, v 6] := rfl

private lemma T6_vec (a0 a1 a2 a3 a4 a5 a6 a7 : ℚ) :
    T6 ![a0, a1, a2, a3, a4, a5, a6, a7] = ![a5, a0, a1, a2, a3, a4, a7, a6] := by
  funext i
  fin_cases i <;> rfl

private lemma T6_pow_apply (k : ℕ) (v : Fin 8 → ℚ) :
    (T6 ^ (k + 1)) v = T6 ((T6 ^ k) v) := by
  rw [pow_succ', Module.End.mul_apply]

theorem T6_pow_six : T6 ^ 6 = 1 := by
  ext v i
  have h6 : (T6 ^ 6) v = T6 (T6 (T6 (T6 (T6 (T6 v))))) := by
    simp only [T6_pow_apply, pow_zero, Module.End.one_apply]
  rw [h6, Module.End.one_apply]
  fin_cases i <;> simp [T6_apply]

theorem six_primeFactors : (6 : ℕ).primeFactors = {2, 3} := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hdvd (by norm_num)
    · exact absurd hdvd (by norm_num)
    · exact absurd hp (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, by norm_num⟩
    · exact ⟨Nat.prime_three, by norm_num⟩

theorem six_primeFactors_card : (6 : ℕ).primeFactors.card = 2 := by
  rw [six_primeFactors, Finset.card_pair (by norm_num)]

theorem T6_spectral_sweep :
    (1 - primeLaplacian ℚ T6 6) * (1 - (2⁻¹ : ℚ) • primeLaplacian ℚ T6 6) =
      primProj ℚ T6 6 := by
  have h := aeval_spectralSweep_eq_primProj ℚ T6_pow_six
  rw [six_primeFactors_card] at h
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc, Finset.prod_pair (by norm_num), map_mul, map_sub, map_sub, map_one,
    map_smul, map_smul] at h
  simpa [primeLaplacian] using h

theorem T6_primProj_fixes_u1 :
    primProj ℚ T6 6 ![1, 0, -1, -1, 0, 1, 0, 0] = ![1, 0, -1, -1, 0, 1, 0, 0] := by
  let u1 : Fin 8 → ℚ := ![1, 0, -1, -1, 0, 1, 0, 0]
  have hT1 : T6 u1 = ![1, 1, 0, -1, -1, 0, 0, 0] := T6_vec 1 0 (-1) (-1) 0 1 0 0
  have hT2 : T6 (T6 u1) = ![0, 1, 1, 0, -1, -1, 0, 0] := by
    rw [hT1]; exact T6_vec 1 1 0 (-1) (-1) 0 0 0
  have hT3 : T6 (T6 (T6 u1)) = ![-1, 0, 1, 1, 0, -1, 0, 0] := by
    rw [hT2]; exact T6_vec 0 1 1 0 (-1) (-1) 0 0
  have hT4 : T6 (T6 (T6 (T6 u1))) = ![-1, -1, 0, 1, 1, 0, 0, 0] := by
    rw [hT3]; exact T6_vec (-1) 0 1 1 0 (-1) 0 0
  have hA2 : avgOp ℚ T6 6 2 u1 = 0 := by
    rw [avgOp_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : (T6 ^ (0 * (6 / 2))) u1 = u1 := by simp
    have h3 : (T6 ^ (1 * (6 / 2))) u1 = T6 (T6 (T6 u1)) := by
      change (T6 ^ 3) u1 = T6 (T6 (T6 u1))
      simp only [T6_pow_apply, pow_zero, Module.End.one_apply]
    rw [h0, h3, hT3]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, u1]
    fin_cases i <;> norm_num
  have hA3 : avgOp ℚ T6 6 3 u1 = 0 := by
    rw [avgOp_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (T6 ^ (0 * (6 / 3))) u1 = u1 := by simp
    have h2 : (T6 ^ (1 * (6 / 3))) u1 = T6 (T6 u1) := by
      change (T6 ^ 2) u1 = T6 (T6 u1)
      simp only [T6_pow_apply, pow_zero, Module.End.one_apply]
    have h4 : (T6 ^ (2 * (6 / 3))) u1 = T6 (T6 (T6 (T6 u1))) := by
      change (T6 ^ 4) u1 = T6 (T6 (T6 (T6 u1)))
      simp only [T6_pow_apply, pow_zero, Module.End.one_apply]
    rw [h0, h2, h4, hT4, hT2]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, u1]
    fin_cases i <;> norm_num
  change primProj ℚ T6 6 u1 = u1
  rw [primProj, primPoly, six_primeFactors, Finset.prod_pair (by norm_num), map_mul,
    Module.End.mul_apply, map_sub, map_sub, map_one, LinearMap.sub_apply, LinearMap.sub_apply]
  change (u1 - avgOp ℚ T6 6 3 u1) - avgOp ℚ T6 6 2 (u1 - avgOp ℚ T6 6 3 u1) = u1
  rw [hA3, sub_zero, hA2, sub_zero]

theorem T6_primProj_kills_ones :
    primProj ℚ T6 6 ![1, 1, 1, 1, 1, 1, 0, 0] = 0 := by
  have h2 : (2 : ℕ) ∈ (6 : ℕ).primeFactors := by
    rw [six_primeFactors]
    simp
  refine primProj_kills_imprimitive ℚ h2 ?_
  have hstep : T6 ![1, 1, 1, 1, 1, 1, 0, 0] = ![1, 1, 1, 1, 1, 1, 0, 0] :=
    T6_vec 1 1 1 1 1 1 0 0
  have h3 : (T6 ^ (6 / 2)) ![1, 1, 1, 1, 1, 1, 0, 0] =
      T6 (T6 (T6 ![1, 1, 1, 1, 1, 1, 0, 0])) := by
    change (T6 ^ 3) _ = _
    simp only [T6_pow_apply, pow_zero, Module.End.one_apply]
  rw [h3, hstep, hstep, hstep]

end ConcreteWitnessM6

end Hodge.PrimeFourier
