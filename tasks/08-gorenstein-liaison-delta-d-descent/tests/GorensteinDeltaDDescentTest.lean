/-
GorensteinDeltaDDescentTest.lean
================================
Independent type-signature, instantiation, and single-line `#print axioms`
audit suite for every exported theorem in `Hodge.GorensteinDeltaD`.
-/
import GorensteinDeltaDDescent

namespace Hodge.GorensteinDeltaDTest

open Hodge.GorensteinDeltaD

/-- Check definitional compatibility of all core definitions. -/
theorem check_core_defs (d selfInt deg degS degG iota hDotK kSq eulerE : ℤ) (D_cap delta n : ℕ) :
    hodgeDiscriminant d selfInt deg = d * selfInt - deg ^ 2 ∧
    primPairingD d degS degG iota = d * iota - degS * degG ∧
    surfaceSelfIntXd d degS hDotK kSq eulerE =
      (d ^ 2 - 6 * d + 15) * degS + (6 - d) * hDotK + kSq - eulerE ∧
    lexPotential D_cap delta n = (D_cap + 1) * delta + n :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Instantiate `lexicographic_2d_termination` on a concrete mixed CI + non-CI step function
mirroring the `d = 114` trajectory (`Δ_114 = 7139225 -> ... -> 0`). -/
def d114Step : ℕ × ℕ → Option (ℕ × ℕ)
  | (7139225, 109) => some (7139225, 5)
  | (7139225, 5)   => some (5695424, 4)
  | (5695424, 4)   => some (4277841, 3)
  | (4277841, 3)   => some (2860256, 112)
  | (2860256, 112) => some (2860256, 2)
  | (2860256, 2)   => some (1442897, 1)
  | (1442897, 1)   => some (0, 114)
  | _              => none

theorem check_d114Step_terminates :
    iterStep d114Step (7139225, 109) (lexPotential 200 7139225 109 + 1) = none ∧
    iterStep d114Step (7139225, 109) 7 = some (0, 114) ∧
    d114Step (0, 114) = none := by
  have hterm := lexicographic_2d_termination 200 d114Step (7139225, 109) (by omega) (by
    intro p p' _ hst
    unfold d114Step at hst
    split at hst
    · injection hst with h; subst h; omega
    · injection hst with h; subst h; omega
    · injection hst with h; subst h; omega
    · injection hst with h; subst h; omega
    · injection hst with h; subst h; omega
    · injection hst with h; subst h; omega
    · injection hst with h; subst h; omega
    · contradiction)
  exact ⟨hterm.1, rfl, rfl⟩

/-- Instantiate `gl2_unimodular_preserves_gram_det` directly on `det U = -1` and `det U = +1`. -/
theorem check_gl2_both_signs (a b c : ℤ) :
    let a1 := (-7 : ℤ) * (a * (-7) + b * 2) + 2 * (b * (-7) + c * 2)
    let b1 := (-7 : ℤ) * (a * 11 + b * (-3)) + 2 * (b * 11 + c * (-3))
    let c1 := (11 : ℤ) * (a * 11 + b * (-3)) + (-3) * (b * 11 + c * (-3))
    let a2 := (11 : ℤ) * (a * 11 + b * (-3)) + (-3) * (b * 11 + c * (-3))
    let b2 := (11 : ℤ) * (a * (-18) + b * 5) + (-3) * (b * (-18) + c * 5)
    let c2 := (-18 : ℤ) * (a * (-18) + b * 5) + 5 * (b * (-18) + c * 5)
    a1 * c1 - b1 ^ 2 = a * c - b ^ 2 ∧ a2 * c2 - b2 ^ 2 = a * c - b ^ 2 := by
  exact ⟨gl2_unimodular_preserves_gram_det a b c (-7) 11 2 (-3) (Or.inr (by norm_num)),
         gl2_unimodular_preserves_gram_det a b c 11 (-18) (-3) 5 (Or.inl (by norm_num))⟩

/-- Instantiate `gauss_lll_shear_strict_norm_drop` on the `d = 4` 15-shear witness. -/
theorem check_gauss_shear_d4 :
    (6499 : ℤ) - 2 * 15 * (12 + 15 * 27) + 15 ^ 2 * 27 < 6499 :=
  gauss_lll_shear_strict_norm_drop 27 (12 + 15 * 27) 6499 15 (by norm_num)

end Hodge.GorensteinDeltaDTest

#print axioms Hodge.GorensteinDeltaD.ciHyperplane_hodgeDiscriminant_zero
#print axioms Hodge.GorensteinDeltaD.plane_hodgeDiscriminant_eq_cube
#print axioms Hodge.GorensteinDeltaD.quadric_hodgeDiscriminant_eq
#print axioms Hodge.GorensteinDeltaD.cubicScroll_hodgeDiscriminant_eq
#print axioms Hodge.GorensteinDeltaD.quarticScroll_hodgeDiscriminant_eq
#print axioms Hodge.GorensteinDeltaD.rationalScroll_hodgeDiscriminant_general
#print axioms Hodge.GorensteinDeltaD.canonical_anchor_ordering
#print axioms Hodge.GorensteinDeltaD.canonical_discriminants_d4_d6_d33_d50_d114
#print axioms Hodge.GorensteinDeltaD.gorenstein_liaison_shift_law
#print axioms Hodge.GorensteinDeltaD.gorenstein_liaison_shift_law_prim
#print axioms Hodge.GorensteinDeltaD.ci_link_discriminant_zero_and_level_set_trapped
#print axioms Hodge.GorensteinDeltaD.non_ci_gorenstein_strict_descent
#print axioms Hodge.GorensteinDeltaD.non_ci_strict_descent_nonneg
#print axioms Hodge.GorensteinDeltaD.union_disc_non_overlap_cutoff
#print axioms Hodge.GorensteinDeltaD.lexPotential_strict_drop_non_ci
#print axioms Hodge.GorensteinDeltaD.lexPotential_strict_drop_ci
#print axioms Hodge.GorensteinDeltaD.lexicographic_2d_termination
#print axioms Hodge.GorensteinDeltaD.gl2_unimodular_preserves_gram_det
#print axioms Hodge.GorensteinDeltaD.gauss_lll_shear_strict_norm_drop
#print axioms Hodge.GorensteinDeltaD.gauss_lll_reduced_hermite_bound
#print axioms Hodge.GorensteinDeltaD.descent_and_gl2_cert_d4
#print axioms Hodge.GorensteinDeltaD.descent_and_gl2_cert_d6
#print axioms Hodge.GorensteinDeltaD.descent_and_gl2_cert_d33
#print axioms Hodge.GorensteinDeltaD.descent_and_gl2_cert_d50
#print axioms Hodge.GorensteinDeltaD.descent_and_gl2_cert_d114
#print axioms Hodge.GorensteinDeltaDTest.check_core_defs
#print axioms Hodge.GorensteinDeltaDTest.check_d114Step_terminates
#print axioms Hodge.GorensteinDeltaDTest.check_gl2_both_signs
#print axioms Hodge.GorensteinDeltaDTest.check_gauss_shear_d4
