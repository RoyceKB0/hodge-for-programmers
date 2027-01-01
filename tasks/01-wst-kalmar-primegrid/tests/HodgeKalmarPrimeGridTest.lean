import Mathlib
import HodgeKalmarTwistedRecurrence
import HodgeKalmarPrimeGridCandidate
import HodgeKalmarPrimeGridTarget
import HodgeKalmarBoundaryConvolution

namespace WST.Hodge.KalmarPrimeGridTest

open scoped BigOperators
open WST.Hodge.KalmarTwist
open WST.Hodge.KalmarPrimeGrid
open WST.Hodge.KalmarBoundary

/-- Definitional compatibility check for `signedEvalPrimeGridTarget`. -/
theorem checkTargetDef
    (K : ℕ → ℤ) (p q i j : ℕ) :
    signedEvalPrimeGridTarget K p q i j ↔
      K (p ^ i * q ^ j) =
        (if i = 0 then (1 : ℤ) else 1 - (p : ℤ)) *
        (if j = 0 then (1 : ℤ) else 1 - (q : ℤ)) :=
  Iff.rfl

/-- Exact eta-expanded signature requested in the upstream closing comment of
`HodgeKalmarPrimeGridTarget.lean`. -/
theorem checkUpstreamEtaTarget
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime p q) (i j : ℕ) :
    WST.Hodge.KalmarPrimeGrid.signedEvalPrimeGridTarget
      (fun n => WST.Hodge.KalmarTwist.eval (-1) n) p q i j :=
  signedEvalPrimeGridTarget_eval p q hp hq hcop i j

/-- Bridge to `HodgeKalmarPrimeGridCandidate.primeGridTarget` and
`boundaryCandidate`. -/
theorem primeGridTarget_eval
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime p q) (i j : ℕ) :
    primeGridTarget (eval (-1)) p q i j :=
  (primeGridTarget_iff_explicit (eval (-1)) p q i j).mpr
    (signedEvalPrimeGridTarget_eval p q hp hq hcop i j)

/-- Explicit bidegree `(0, 0)` boundary value. -/
theorem eval_grid_zero_zero
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hcop : Nat.Coprime p q) :
    eval (-1) (p ^ 0 * q ^ 0) = 1 := by
  have h := primeGridTarget_eval p q hp hq hcop 0 0
  unfold primeGridTarget at h
  rw [h, boundaryCandidate_zero_zero]

/-- Explicit bidegree `(i > 0, 0)` boundary value. -/
theorem eval_grid_pos_zero
    (p q i : ℕ) (hp : p.Prime) (hq : q.Prime) (hcop : Nat.Coprime p q) (hi : 0 < i) :
    eval (-1) (p ^ i * q ^ 0) = 1 - (p : ℤ) := by
  have h := primeGridTarget_eval p q hp hq hcop i 0
  unfold primeGridTarget at h
  rw [h, boundaryCandidate_pos_zero p q i hi]

/-- Explicit bidegree `(0, j > 0)` boundary value. -/
theorem eval_grid_zero_pos
    (p q j : ℕ) (hp : p.Prime) (hq : q.Prime) (hcop : Nat.Coprime p q) (hj : 0 < j) :
    eval (-1) (p ^ 0 * q ^ j) = 1 - (q : ℤ) := by
  have h := primeGridTarget_eval p q hp hq hcop 0 j
  unfold primeGridTarget at h
  rw [h, boundaryCandidate_zero_pos p q j hj]

/-- Explicit bidegree `(i > 0, j > 0)` interior prime-grid value. -/
theorem eval_grid_pos_pos
    (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime) (hcop : Nat.Coprime p q)
    (hi : 0 < i) (hj : 0 < j) :
    eval (-1) (p ^ i * q ^ j) = (1 - (p : ℤ)) * (1 - (q : ℤ)) := by
  have h := primeGridTarget_eval p q hp hq hcop i j
  unfold primeGridTarget at h
  rw [h, boundaryCandidate_pos_pos p q i j hi hj]

/-- Symmetry of `signedEvalPrimeGridTarget` under swapping `(p, i)` and `(q, j)`. -/
theorem target_symm
    (K : ℕ → ℤ) (p q i j : ℕ) :
    signedEvalPrimeGridTarget K p q i j ↔
      signedEvalPrimeGridTarget K q p j i := by
  unfold signedEvalPrimeGridTarget
  rw [mul_comm (p ^ i) (q ^ j),
    mul_comm (if i = 0 then (1 : ℤ) else 1 - (p : ℤ))
      (if j = 0 then (1 : ℤ) else 1 - (q : ℤ))]

/-- End-to-end bridge from `eval (-1)` to `HodgeKalmarBoundaryConvolution`
using direct rewriting via `eval_neg_one_prime_grid`. -/
theorem kalmar_grid_conv_eq_delta
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime p q) (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1),
      ∑ b ∈ Finset.range (j + 1),
        (Nat.totient (p ^ a * q ^ b) : ℤ) *
          eval (-1) (p ^ (i - a) * q ^ (j - b))) =
      (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) := by
  rw [← kalmar_boundary_convolution p q hp hq hcop i j]
  unfold kalmarBoundaryConvolution
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [eval_neg_one_prime_grid p q hp hq hcop (i - a) (j - b)]
  unfold inverseGeometricCoeff
  ring

/-- Concrete check across all nine Kalmár conductor prime pairs
`(2,3), (2,5), (2,7), (2,11), (2,19), (3,7), (3,19), (5,7), (5,11)`
and multiplicity invariance. -/
theorem conductor_nine_pairs_check :
    eval (-1) (2 ^ 10 * 3 ^ 7) = 2 ∧
    eval (-1) (2 ^ 1 * 3 ^ 1) = 2 ∧
    eval (-1) (2 ^ 3 * 5 ^ 2) = 4 ∧
    eval (-1) (2 ^ 4 * 7 ^ 1) = 6 ∧
    eval (-1) (2 ^ 2 * 11 ^ 5) = 10 ∧
    eval (-1) (2 ^ 6 * 19 ^ 2) = 18 ∧
    eval (-1) (3 ^ 2 * 7 ^ 3) = 12 ∧
    eval (-1) (3 ^ 5 * 19 ^ 2) = 36 ∧
    eval (-1) (5 ^ 3 * 7 ^ 2) = 24 ∧
    eval (-1) (5 ^ 1 * 11 ^ 4) = 40 := by
  have h1 := eval_neg_one_prime_grid 2 3 Nat.prime_two Nat.prime_three (by decide) 10 7
  have h2 := eval_neg_one_prime_grid 2 3 Nat.prime_two Nat.prime_three (by decide) 1 1
  have h25 := eval_neg_one_prime_grid 2 5 Nat.prime_two (by decide) (by decide) 3 2
  have h27 := eval_neg_one_prime_grid 2 7 Nat.prime_two (by decide) (by decide) 4 1
  have h211 := eval_neg_one_prime_grid 2 11 Nat.prime_two (by decide) (by decide) 2 5
  have h219 := eval_neg_one_prime_grid 2 19 Nat.prime_two (by decide) (by decide) 6 2
  have h37 := eval_neg_one_prime_grid 3 7 Nat.prime_three (by decide) (by decide) 2 3
  have h319 := eval_neg_one_prime_grid 3 19 Nat.prime_three (by decide) (by decide) 5 2
  have h57 := eval_neg_one_prime_grid 5 7 (by decide) (by decide) (by decide) 3 2
  have h511 := eval_neg_one_prime_grid 5 11 (by decide) (by decide) (by decide) 1 4
  norm_num at h1 h2 h25 h27 h211 h219 h37 h319 h57 h511
  exact ⟨h1, h2, h25, h27, h211, h219, h37, h319, h57, h511⟩

/-- Concrete check on conductor pair `(3, 19)` across zero and positive powers. -/
theorem conductor_3_19_quadrants :
    eval (-1) (3 ^ 0 * 19 ^ 0) = 1 ∧
    eval (-1) (3 ^ 4 * 19 ^ 0) = -2 ∧
    eval (-1) (3 ^ 0 * 19 ^ 3) = -18 ∧
    eval (-1) (3 ^ 4 * 19 ^ 3) = 36 := by
  have h19 : Nat.Prime 19 := by decide
  have h00 := signedEvalPrimeGridTarget_ne 3 19 Nat.prime_three h19 (by decide) 0 0
  have h40 := signedEvalPrimeGridTarget_ne 3 19 Nat.prime_three h19 (by decide) 4 0
  have h03 := signedEvalPrimeGridTarget_ne 3 19 Nat.prime_three h19 (by decide) 0 3
  have h43 := signedEvalPrimeGridTarget_ne 3 19 Nat.prime_three h19 (by decide) 4 3
  unfold signedEvalPrimeGridTarget at h00 h40 h03 h43
  norm_num at h00 h40 h03 h43
  exact ⟨h00, h40, h03, h43⟩

/-- Sharpness of `Nat.Coprime p q`: fails when `p = q = 2` (non-coprime equal primes)
at `i = 1, j = 1` (`eval (-1) 4 = -1 ≠ 1`). -/
theorem not_target_equal_primes :
    ¬ signedEvalPrimeGridTarget (eval (-1)) 2 2 1 1 := by
  unfold signedEvalPrimeGridTarget
  have h4 : eval (-1) 4 = -1 := by
    have h := eval_neg_one_prime_pow 2 Nat.prime_two 2
    norm_num at h
    exact h
  norm_num [h4]

/-- Sharpness of `p.Prime` (unit base `p = 1`): `Nat.Coprime 1 2` and `2.Prime` hold,
but `1` is not prime and `eval (-1) (1 * 2) = -1 ≠ 0`. -/
theorem not_target_unit_base :
    Nat.Coprime 1 2 ∧ Nat.Prime 2 ∧ ¬ signedEvalPrimeGridTarget (eval (-1)) 1 2 1 1 := by
  refine ⟨by decide, Nat.prime_two, ?_⟩
  unfold signedEvalPrimeGridTarget
  have h2 : eval (-1) 2 = -1 := by
    have h := eval_neg_one_prime_pow 2 Nat.prime_two 1
    norm_num at h
    exact h
  norm_num [h2]

/-- Sharpness of `p.Prime` (composite base `p = 6`): `Nat.Coprime 6 5` and `5.Prime` hold,
but `6` is composite (`eval (-1) 6 = 2 ≠ -5`). -/
theorem not_target_composite_base :
    Nat.Coprime 6 5 ∧ Nat.Prime 5 ∧ ¬ signedEvalPrimeGridTarget (eval (-1)) 6 5 1 0 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold signedEvalPrimeGridTarget
  have h6 : eval (-1) 6 = 2 := by
    have h := conductor_nine_pairs_check.2.1
    norm_num at h
    exact h
  norm_num [h6]

/-- Sharpness of the signed twist `z = -1`: at `z = 1` on coprime primes `(2, 3)`
and `(i, j) = (1, 1)`, `eval 1 6 = 6 ≠ 2`. -/
theorem not_target_unsigned_eval :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Coprime 2 3 ∧
      ¬ signedEvalPrimeGridTarget (eval 1) 2 3 1 1 := by
  refine ⟨Nat.prime_two, Nat.prime_three, by decide, ?_⟩
  unfold signedEvalPrimeGridTarget
  have h2 : eval 1 2 = 1 := by
    rw [eval_recurrence 1 2 (by decide)]
    have hf : (Finset.range 3).filter (fun d => 1 < d ∧ d ∣ 2) = {2} := by decide
    rw [hf, Finset.sum_singleton]
    have ht : Nat.totient 2 = 1 := by decide
    rw [ht]
    norm_num [eval_one]
  have h3 : eval 1 3 = 2 := by
    rw [eval_recurrence 1 3 (by decide)]
    have hf : (Finset.range 4).filter (fun d => 1 < d ∧ d ∣ 3) = {3} := by decide
    rw [hf, Finset.sum_singleton]
    have ht : Nat.totient 3 = 2 := by decide
    rw [ht]
    norm_num [eval_one]
  have h6 : eval 1 6 = 6 := by
    rw [eval_recurrence 1 6 (by decide)]
    have hf : (Finset.range 7).filter (fun d => 1 < d ∧ d ∣ 6) = {2, 3, 6} := by decide
    rw [hf,
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton]
    have ht2 : Nat.totient 2 = 1 := by decide
    have ht3 : Nat.totient 3 = 2 := by decide
    have ht6 : Nat.totient 6 = 2 := by decide
    rw [ht2, ht3, ht6]
    norm_num [h2, h3, eval_one]
  norm_num [h6]

#print axioms checkTargetDef
#print axioms checkUpstreamEtaTarget
#print axioms primeGridTarget_eval
#print axioms eval_grid_zero_zero
#print axioms eval_grid_pos_zero
#print axioms eval_grid_zero_pos
#print axioms eval_grid_pos_pos
#print axioms target_symm
#print axioms kalmar_grid_conv_eq_delta
#print axioms conductor_nine_pairs_check
#print axioms conductor_3_19_quadrants
#print axioms not_target_equal_primes
#print axioms not_target_unit_base
#print axioms not_target_composite_base
#print axioms not_target_unsigned_eval

end WST.Hodge.KalmarPrimeGridTest
