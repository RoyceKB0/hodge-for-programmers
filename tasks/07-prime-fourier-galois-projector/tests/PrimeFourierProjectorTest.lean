import PrimeFourierProjector

/-!
# Verification Suite for `PrimeFourierProjector`

Independently checks all exported definitions and theorems of `Hodge.PrimeFourier`,
exercises the `ω(m)`-step finite spectral sweep and concrete `m = 6` witness on `ℚ^8`,
and prints single-line `#print axioms` records for every exported theorem.
-/

set_option autoImplicit false

namespace Hodge.PrimeFourier.Tests

open Hodge.PrimeFourier

/-- `E_6` is idempotent on `ℚ^8` via `primProj_idempotent` and `T6_pow_six`. -/
theorem test_T6_primProj_idempotent :
    primProj ℚ T6 6 * primProj ℚ T6 6 = primProj ℚ T6 6 :=
  primProj_idempotent ℚ T6_pow_six

/-- `A_2 ∘ E_6 = 0` on `ℚ^8`. -/
theorem test_T6_avgOp2_mul_primProj :
    avgOp ℚ T6 6 2 * primProj ℚ T6 6 = 0 :=
  avgOp_mul_primProj ℚ T6_pow_six (by rw [six_primeFactors]; simp)

/-- `A_3 ∘ E_6 = 0` on `ℚ^8`. -/
theorem test_T6_avgOp3_mul_primProj :
    avgOp ℚ T6 6 3 * primProj ℚ T6 6 = 0 :=
  avgOp_mul_primProj ℚ T6_pow_six (by rw [six_primeFactors]; simp)

/-- Direct `Finset.noncommProd` spectral sweep instantiation at `m = 6`. -/
theorem test_T6_noncommProd_sweep :
    (Finset.Icc 1 (6 : ℕ).primeFactors.card).noncommProd
        (fun k => 1 - ((k : ℚ)⁻¹) • primeLaplacian ℚ T6 6)
        (primeLaplacian_sweep_commute ℚ T6 6) =
      primProj ℚ T6 6 :=
  primeLaplacian_spectral_sweep_noncommProd ℚ T6_pow_six

/-- The second primitive order-6 basis vector `u₂ = ![0, 1, 1, 0, -1, -1, 0, 0]` is also fixed
    (since `u₂ = T6^2 u₁` and `E_6` commutes with `T6`). -/
theorem test_T6_primProj_fixes_u2 :
    primProj ℚ T6 6 ![0, 1, 1, 0, -1, -1, 0, 0] = ![0, 1, 1, 0, -1, -1, 0, 0] := by
  have hu2 : (![0, 1, 1, 0, -1, -1, 0, 0] : Fin 8 → ℚ) =
      T6 (T6 ![1, 0, -1, -1, 0, 1, 0, 0]) := by
    funext i
    fin_cases i <;> rfl
  rw [hu2]
  have hcomm : ∀ v : Fin 8 → ℚ, primProj ℚ T6 6 (T6 v) = T6 (primProj ℚ T6 6 v) := fun v => by
    have h := congrArg (fun f : Module.End ℚ (Fin 8 → ℚ) => f v) (primProj_comm_T ℚ T6 6)
    simpa [Module.End.mul_apply] using h
  rw [hcomm, hcomm, T6_primProj_fixes_u1]

#print axioms Hodge.PrimeFourier.avgOp_eq_sum
#print axioms Hodge.PrimeFourier.primeLaplacian_eq_sum
#print axioms Hodge.PrimeFourier.avgOp_comm
#print axioms Hodge.PrimeFourier.primProj_comm_T
#print axioms Hodge.PrimeFourier.avgOp_idempotent
#print axioms Hodge.PrimeFourier.primProj_idempotent
#print axioms Hodge.PrimeFourier.avgOp_mul_primProj
#print axioms Hodge.PrimeFourier.aeval_preserves_submodule
#print axioms Hodge.PrimeFourier.primProj_preserves_submodule
#print axioms Hodge.PrimeFourier.primProj_kills_imprimitive
#print axioms Hodge.PrimeFourier.primProj_fixes_primitive_eigen
#print axioms Hodge.PrimeFourier.commuting_idempotent_spectral_sweep
#print axioms Hodge.PrimeFourier.primeLaplacianSub_val
#print axioms Hodge.PrimeFourier.primProjSub_val
#print axioms Hodge.PrimeFourier.primeLaplacian_spectral_sweep_subalgebra
#print axioms Hodge.PrimeFourier.aeval_spectralSweep_eq_primProj
#print axioms Hodge.PrimeFourier.primeLaplacian_sweep_commute
#print axioms Hodge.PrimeFourier.primeLaplacian_spectral_sweep_noncommProd
#print axioms Hodge.PrimeFourier.kernelAvgOp_idempotent
#print axioms Hodge.PrimeFourier.kernelAvgOp_preserves_submodule
#print axioms Hodge.PrimeFourier.galoisOrbitProj_idempotent
#print axioms Hodge.PrimeFourier.galoisOrbitProj_preserves_submodule
#print axioms Hodge.PrimeFourier.avgOp_selfAdjoint
#print axioms Hodge.PrimeFourier.primProj_selfAdjoint
#print axioms Hodge.PrimeFourier.kernelAvgOp_selfAdjoint
#print axioms Hodge.PrimeFourier.galoisOrbitProj_selfAdjoint
#print axioms Hodge.PrimeFourier.galoisOrbitProj_residual_detect
#print axioms Hodge.PrimeFourier.primeLaplacian_energy
#print axioms Hodge.PrimeFourier.primeLaplacian_psd
#print axioms Hodge.PrimeFourier.primeLaplacian_ker_eq_primProj_range
#print axioms Hodge.PrimeFourier.T6_pow_six
#print axioms Hodge.PrimeFourier.six_primeFactors
#print axioms Hodge.PrimeFourier.six_primeFactors_card
#print axioms Hodge.PrimeFourier.T6_spectral_sweep
#print axioms Hodge.PrimeFourier.T6_primProj_fixes_u1
#print axioms Hodge.PrimeFourier.T6_primProj_kills_ones
#print axioms Hodge.PrimeFourier.Tests.test_T6_primProj_idempotent
#print axioms Hodge.PrimeFourier.Tests.test_T6_avgOp2_mul_primProj
#print axioms Hodge.PrimeFourier.Tests.test_T6_avgOp3_mul_primProj
#print axioms Hodge.PrimeFourier.Tests.test_T6_noncommProd_sweep
#print axioms Hodge.PrimeFourier.Tests.test_T6_primProj_fixes_u2

end Hodge.PrimeFourier.Tests
