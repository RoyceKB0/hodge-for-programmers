import HodgeSpanningDescentAssembly
import HodgeGramBlockDet

namespace WST.Hodge.SpanningTest

open WST.Hodge

/-!
# Verification and Non-Vacuity Suite for `HodgeSpanningDescentAssembly`
-/

abbrev ModelRes : Type := GaloisOrbitSlot → ℚ
abbrev ModelBetti : Type := Fin 1751 → ℚ

/-- Fixed-point index `875` of the `1750 - i` involution on `Fin 1751`. -/
def fixedIdx : Fin 1751 := ⟨875, by decide⟩

/-- Concrete involution on `Fin 1751` having `875` two-element orbits
    and `1` fixed point (`875`), matching the census Galois involution. -/
def modelNeg (i : Fin 1751) : Fin 1751 :=
  ⟨1750 - i.val, by omega⟩

theorem modelNeg_invol : Function.Involutive modelNeg := by
  intro i
  ext
  change 1750 - (1750 - i.val) = i.val
  omega

theorem modelNeg_fixed_iff (i : Fin 1751) :
    modelNeg i = i ↔ i = fixedIdx := by
  constructor
  · intro h
    have hv : 1750 - i.val = i.val := congrArg Fin.val h
    ext
    change i.val = 875
    omega
  · intro h
    subst h
    rfl

/-- Concrete diagonal integer matrix of size `1751 × 1751` with entry
    `74` at the negation-fixed index `875` and `1` elsewhere (`det = 74`). -/
def modelMatrix : Matrix (Fin 1751) (Fin 1751) ℤ :=
  Matrix.diagonal fun i => if i = fixedIdx then 74 else 1

theorem modelMatrix_det : modelMatrix.det = 74 := by
  unfold modelMatrix
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single fixedIdx]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

theorem modelMatrix_mod109 :
    ((modelMatrix.det : ℤ) : ZMod 109) = ((blockDets.prod : ℕ) : ZMod 109) := by
  rw [modelMatrix_det, blockDet_mod109_eq]
  rfl

theorem modelMatrix_neg (i j : Fin 1751) :
    modelMatrix (modelNeg i) (modelNeg j) = modelMatrix i j := by
  unfold modelMatrix
  have hbij : modelNeg i = modelNeg j ↔ i = j := modelNeg_invol.injective.eq_iff
  have hfix : modelNeg i = fixedIdx ↔ i = fixedIdx := by
    have hf : fixedIdx = modelNeg fixedIdx := rfl
    conv_lhs => rw [hf]
    exact modelNeg_invol.injective.eq_iff
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    by_cases hf : i = fixedIdx
    · subst hf
      rfl
    · have hnf : modelNeg i ≠ fixedIdx := fun h => hf (hfix.mp h)
      simp [hnf, hf]
  · have hnij : modelNeg i ≠ modelNeg j := fun h => hij (hbij.mp h)
    simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hnij]

/-- Realistic Fermat sextic residue scale `-1 / 6^7`. -/
def sexticScale : ℚ := -((6 : ℚ) ^ 7)⁻¹

theorem sexticScale_ne_zero : sexticScale ≠ 0 := by
  unfold sexticScale
  norm_num

def modelResFam (i : Fin 1751) : ModelRes :=
  fun s => sexticScale * (modelMatrix i (galoisOrbitSlotEquiv s) : ℚ)

def modelCycFam (i : Fin 1751) : ModelBetti :=
  fun j => sexticScale * (modelMatrix i j : ℚ)

def modelConj (v : ModelBetti) : ModelBetti :=
  fun j => v (modelNeg j)

theorem modelConj_add (x y : ModelBetti) :
    modelConj (x + y) = modelConj x + modelConj y := rfl

theorem modelConj_smul (c : ℚ) (x : ModelBetti) :
    modelConj (c • x) = c • modelConj x := rfl

theorem modelConj_invol (x : ModelBetti) :
    modelConj (modelConj x) = x := by
  funext j
  exact congrArg x (modelNeg_invol j)

theorem modelConj_family (i : Fin 1751) :
    modelConj (modelCycFam i) = modelCycFam (modelNeg i) := by
  funext j
  simp only [modelConj, modelCycFam]
  have h := modelMatrix_neg i (modelNeg j)
  rw [modelNeg_invol j] at h
  rw [h]

/-- Concrete witness proving `SpanningDescentInput` is non-vacuous. -/
def modelInput : SpanningDescentInput ModelRes ModelBetti Unit where
  IsCycleClass := fun _ => True
  cycleFamily := modelCycFam
  cycle_algebraic := fun _ => True.intro
  residueFamily := modelResFam
  residueEquiv := LinearEquiv.refl ℚ ModelRes
  residueScale := sexticScale
  residueScale_ne_zero := sexticScale_ne_zero
  residueCoordMatrix := modelMatrix
  residueFamily_coords := fun _ _ => rfl
  residueCoordMatrix_det_mod109 := modelMatrix_mod109
  periodMap := fun f j => f (galoisOrbitSlotEquiv.symm j)
  periodMap_add := fun _ _ => rfl
  periodMap_smul := fun _ _ => rfl
  periodInv := fun g s => g (galoisOrbitSlotEquiv s)
  period_left_inv := fun x => by
    funext s
    simp
  period_right_inv := fun y => by
    funext j
    simp
  periodMap_family := fun i => by
    funext j
    simp [modelResFam, modelCycFam]
  conj := modelConj
  conj_add := modelConj_add
  conj_smul := modelConj_smul
  conj_involutive := modelConj_invol
  negIndex := modelNeg
  negIndex_involutive := modelNeg_invol
  conj_family := modelConj_family
  quot_card_dvd_disc := by
    rw [Fintype.card_unit]
    exact one_dvd _
  quot_pow_two_surjective := fun () => ⟨(), rfl⟩
  quot_pow_three_surjective := fun () => ⟨(), rfl⟩

theorem model_assembly_ok :
    (Submodule.span ℚ (Set.range modelInput.cycleFamily) = ⊤ ∧
      ∀ i, modelInput.IsCycleClass (modelInput.cycleFamily i)) ∧
    Subsingleton Unit ∧
    (∀ i, modelInput.conj
      (s10OrbitAverage modelInput.cycleFamily modelInput.negIndex i)
      = s10OrbitAverage modelInput.cycleFamily modelInput.negIndex i) :=
  spanningDescent_assembly modelInput

theorem model_finranks_ok :
    Module.finrank ℚ ModelRes = 1751 ∧ Module.finrank ℚ ModelBetti = 1751 :=
  ⟨modelInput.residue_finrank, modelInput.betti_finrank⟩

def upperTri2 : Matrix (Fin 2) (Fin 2) ℤ := ![![74, 19], ![0, 110]]

theorem upperTri2_indep :
    LinearIndependent ℚ
      (fun i (j : Fin 2) => sexticScale * (upperTri2 i j : ℚ)) := by
  have hmod : ((upperTri2.det : ℤ) : ZMod 109) = ((blockDets.prod : ℕ) : ZMod 109) := by
    rw [blockDet_mod109_eq]
    decide
  exact linearIndependent_of_int_coords (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    sexticScale sexticScale_ne_zero upperTri2
    (int_det_ne_zero_of_mod109 upperTri2 hmod)
    (fun i j => sexticScale * (upperTri2 i j : ℚ))
    (fun _ _ => rfl)

theorem gram_det_consistent :
    ((blockDets.prod % 109) ^ 2 * ((59 * 7 ^ 875) % 109)) % 109 =
      gramSchurDets.prod % 109 := by
  rw [blockDet_product, galoisBlockDet_product, gramBlockDet_product, gramAssembly]

theorem no_mod109_of_dvd (M : Matrix (Fin 2) (Fin 2) ℤ)
    (h109 : (109 : ℤ) ∣ M.det) :
    ((M.det : ℤ) : ZMod 109) ≠ ((blockDets.prod : ℕ) : ZMod 109) := by
  rcases h109 with ⟨k, hk⟩
  rw [hk, Int.cast_mul]
  have h0 : ((109 : ℤ) : ZMod 109) = 0 := by decide
  rw [h0, zero_mul]
  exact blockDet_mod109_ne_zero.symm

theorem not_indep_zero_scale :
    ¬ LinearIndependent ℚ (fun _ : Fin 1 => (0 : ℚ)) := by
  intro hli
  exact hli.ne_zero 0 rfl

theorem five_not_dvd_disc :
    ¬ (5 ∣ 6 * ((2 ^ 21 * 3 ^ 606) ^ 2 * (2 ^ 1698 * 3 ^ 1281))) := by
  intro hdvd
  have h23 := prime_two_or_three_of_dvd_disc 5 hdvd 5 (by decide) (dvd_refl 5)
  omega

#print axioms modelNeg_invol
#print axioms modelNeg_fixed_iff
#print axioms modelMatrix_det
#print axioms modelMatrix_mod109
#print axioms modelMatrix_neg
#print axioms sexticScale_ne_zero
#print axioms modelConj_add
#print axioms modelConj_smul
#print axioms modelConj_invol
#print axioms modelConj_family
#print axioms model_assembly_ok
#print axioms model_finranks_ok
#print axioms upperTri2_indep
#print axioms gram_det_consistent
#print axioms no_mod109_of_dvd
#print axioms not_indep_zero_scale
#print axioms five_not_dvd_disc

end WST.Hodge.SpanningTest
