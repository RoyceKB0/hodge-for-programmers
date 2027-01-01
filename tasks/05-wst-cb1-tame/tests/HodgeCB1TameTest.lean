import HodgeChowBettiSexticSkeleton
import HodgeTameSourceDescriptorRegistry
import TameP2Block000
import TameP3Block000

namespace WST.Hodge.CB1TameTest

open WST.Hodge.ChowBettiSexticSkeleton
open WST.Hodge.TameSourceDescriptorRegistry
open WST.Hodge.TameManifestSelectors

/-!
# Verification & Registry-Binding Suite for `CB1-finite` (`Fin 2293 →₀ ℤ`)

1. Binds every stratum of `NamedCycleIndex = Fin 2293` in
   `HodgeChowBettiSexticSkeleton` directly to `HodgeTameSourceDescriptorRegistry`
   (`basisRows`, `ambient`, `extraRows`, `coneWords`, and tame selectors
   `row2`/`row3`).
2. Instantiates `NamedSexticInput` with a nontrivial Betti lattice `ℤ × ℤ`,
   nontrivial principal-divisor relation subgroup `R ≠ ⊥`, negative formal
   cycle coefficients, and index-`6` (`2^1 * 3^1`) saturation + mod-`2` /
   mod-`3` lifting, proving `named_chow_surjection` end-to-end with zero
   `sorryAx`.
3. Cross-checks compiled tame DFT block certificates (`TameP2Block000`,
   `TameP3Block000`).
-/

/-- Exact index agreement between `ambientRowIdx` and the registry's unique
    `.ambient` hyperplane descriptor at row `1751`. -/
theorem ambientRowIdx_is_registry_ambient :
    rawRow ambientRowIdx = .ambient := by
  rw [rawRow_ambient_iff]
  rfl

/-- Exact constructor-level binding of `translateRowIdx i` (`0..1750`) to
    `basisRows` inside `HodgeTameSourceDescriptorRegistry`. -/
theorem translateRowIdx_is_registry_basis (i : Fin 1751) :
    rawRow (translateRowIdx i) =
      .seed (basisRows.get ⟨i.val, by rw [basisRows_len]; exact i.isLt⟩) := by
  simp [rawRow, translateRowIdx]

/-- Exact constructor-level binding of `enlargedRowIdx i` (`1752..2247`) to
    `extraRows` inside `HodgeTameSourceDescriptorRegistry`. -/
theorem enlargedRowIdx_is_registry_extra (i : Fin 496) :
    rawRow (enlargedRowIdx i) =
      .seed (extraRows.get ⟨i.val, by rw [extraRows_len]; exact i.isLt⟩) := by
  have hnot1 : ¬ (1752 + i.val < 1751) := by omega
  have hnot2 : ¬ (1752 + i.val = 1751) := by omega
  have hlt : 1752 + i.val < 2248 := by omega
  simp [rawRow, enlargedRowIdx, hnot1, hnot2, hlt]

/-- Exact constructor-level binding of `coneRowIdx i` (`2248..2292`) to
    `.cone (coneWords.get i)` inside `HodgeTameSourceDescriptorRegistry`. -/
theorem coneRowIdx_is_registry_cone (i : Fin 45) :
    rawRow (coneRowIdx i) =
      .cone (coneWords.get ⟨i.val, by rw [coneWords_len]; exact i.isLt⟩) := by
  have hnot1 : ¬ (2248 + i.val < 1751) := by omega
  have hnot2 : ¬ (2248 + i.val = 1751) := by omega
  have hnot3 : ¬ (2248 + i.val < 2248) := by omega
  simp [rawRow, coneRowIdx, hnot1, hnot2, hnot3]

noncomputable section ConcreteBridgeTests

/-- Selected tame-block cycle generators inside `NamedCycleCarrier` at `p = 2`
    and `p = 3`. -/
def tameCycle2 (b : Fin 122) (i : Fin (block2 b).rank) : NamedCycleCarrier :=
  namedGen (row2 b i)

def tameCycle3 (b : Fin 32) (i : Fin (block3 b).rank) : NamedCycleCarrier :=
  namedGen (row3 b i)

theorem tameCycle2_ne_ambient (b : Fin 122) (i : Fin (block2 b).rank) :
    tameCycle2 b i ≠ ambientGen := by
  intro h
  have hidx : row2 b i = ambientRowIdx := namedGen_injective h
  have hamb : rawRow (row2 b i) = .ambient := by
    rw [hidx]
    exact ambientRowIdx_is_registry_ambient
  exact rowSelector_avoids_ambient (block2 b) (block2_valid b) i
    ((rawRow_ambient_iff (row2 b i)).mp hamb)

theorem tameCycle3_ne_ambient (b : Fin 32) (i : Fin (block3 b).rank) :
    tameCycle3 b i ≠ ambientGen := by
  intro h
  have hidx : row3 b i = ambientRowIdx := namedGen_injective h
  have hamb : rawRow (row3 b i) = .ambient := by
    rw [hidx]
    exact ambientRowIdx_is_registry_ambient
  exact rowSelector_avoids_ambient (block3 b) (block3_valid b) i
    ((rawRow_ambient_iff (row3 b i)).mp hamb)

/-- Nontrivial `ℤ × ℤ` Betti target model testing index-`6` (`2^1 * 3^1`)
    closure, nontrivial relation subgroup `R = ker cl`, and negative cycle
    coefficients on `Fin 2293 →₀ ℤ`:
    * row `0` (`translateGen 0`) maps to `(2, 0)` (index 2 in first coord),
    * row `1` (`translateGen 1`) maps to `(3, 0)` (coprime mod-2 lift!),
    * row `1751` (`ambientGen`) maps to `(0, 1)`,
    * row `2248` (`coneGen 0`) maps to `(2, 0)` (so `translateGen 0 - coneGen 0`
      is a nonzero rational-equivalence relation killed by `cl`!),
    * all other rows map to `(0, 0)`. -/
def modelRowClass (i : NamedCycleIndex) : ℤ × ℤ :=
  if i.val = 0 then (2, 0)
  else if i.val = 1 then (3, 0)
  else if i.val = 1751 then (0, 1)
  else if i.val = 2248 then (2, 0)
  else (0, 0)

def modelPeriod : (ℤ × ℤ) →+ (Fin 2 → ℤ) where
  toFun p k := if k = 0 then p.1 else p.2
  map_zero' := by funext k; simp
  map_add' p q := by
    funext k
    by_cases hk : k = 0 <;> simp [hk]

def modelRowEval (i : NamedCycleIndex) : Fin 2 → ℤ :=
  modelPeriod (modelRowClass i)

def modelNamedInput : NamedSexticInput (ℤ × ℤ) (Fin 2) where
  rowClass := modelRowClass
  relations := (liftNamedRows modelRowClass).ker
  relations_die := le_refl _
  hodgeSubgroup := ⊤
  row_hodge_type := fun _ => AddSubgroup.mem_top _
  rowEval := modelRowEval
  period := modelPeriod
  row_eval_agrees := fun _ => rfl

/-- Nonzero relation witness: `translateGen 0 - coneGen 0 ≠ 0` lies in
    `modelNamedInput.relations` and vanishes in `NamedChowGroup`. -/
theorem nonzero_relation_killed :
    let rel := translateGen ⟨0, by decide⟩ - coneGen ⟨0, by decide⟩
    rel ≠ 0 ∧ rel ∈ modelNamedInput.relations ∧
      descend modelNamedInput.relations
        (liftNamedRows modelNamedInput.rowClass) modelNamedInput.relations_die
        (QuotientAddGroup.mk rel) = (0, 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have hsub := sub_eq_zero.mp hzero
    have hinj := namedGen_injective hsub
    exact (namedRow_strata_disjoint.2.2.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩) hinj
  · change liftNamedRows modelRowClass (translateGen ⟨0, by decide⟩ - coneGen ⟨0, by decide⟩) = 0
    rw [map_sub]
    unfold translateGen coneGen
    rw [liftNamedRows_gen, liftNamedRows_gen]
    decide
  · rw [descend_mk]
    change liftNamedRows modelRowClass (translateGen ⟨0, by decide⟩ - coneGen ⟨0, by decide⟩) = 0
    rw [map_sub]
    unfold translateGen coneGen
    rw [liftNamedRows_gen, liftNamedRows_gen]
    decide

/-- Negative-coefficient combination `(-1) • translateGen 0 + 1 • translateGen 1`
    evaluates to `(-2, 0) + (3, 0) = (1, 0)`. -/
theorem unit_first_coord_from_signed_cycles :
    liftNamedRows modelRowClass
      (Finsupp.single (translateRowIdx ⟨0, by decide⟩) (-1 : ℤ) +
        Finsupp.single (translateRowIdx ⟨1, by decide⟩) (1 : ℤ)) = (1, 0) := by
  rw [map_add, liftNamedRows_single, liftNamedRows_single]
  decide

/-- Full surjectivity of `descend` on `(Fin 2293 →₀ ℤ) ⧸ R →+ ℤ × ℤ` via
    `named_chow_surjection` at `(a, b) = (1, 1)` (`2^1 * 3^1 = 6`). -/
theorem model_named_chow_surjective :
    Function.Surjective
      (descend modelNamedInput.relations
        (liftNamedRows modelNamedInput.rowClass)
        modelNamedInput.relations_die) := by
  refine named_chow_surjection modelNamedInput 1 1 ?_ ?_ ?_
  · intro ⟨x, y⟩
    refine ⟨Finsupp.single (translateRowIdx ⟨0, by decide⟩) (3 * x) +
      Finsupp.single ambientRowIdx (6 * y), ?_⟩
    change liftNamedRows modelRowClass _ = (6 : ℕ) • (x, y)
    rw [map_add, liftNamedRows_single, liftNamedRows_single]
    have h0 : modelRowClass (translateRowIdx ⟨0, by decide⟩) = (2, 0) := rfl
    have ha : modelRowClass ambientRowIdx = (0, 1) := rfl
    rw [h0, ha]
    ext
    · simp; ring
    · simp
  · intro ⟨x, y⟩
    refine ⟨Finsupp.single (translateRowIdx ⟨1, by decide⟩) x +
      Finsupp.single ambientRowIdx y, (-x, 0), ?_⟩
    change (x, y) = liftNamedRows modelRowClass _ + (2 : ℕ) • (-x, (0 : ℤ))
    rw [map_add, liftNamedRows_single, liftNamedRows_single]
    have h1 : modelRowClass (translateRowIdx ⟨1, by decide⟩) = (3, 0) := rfl
    have ha : modelRowClass ambientRowIdx = (0, 1) := rfl
    rw [h1, ha]
    ext
    · simp; ring
    · simp
  · intro ⟨x, y⟩
    refine ⟨Finsupp.single (translateRowIdx ⟨0, by decide⟩) (-x) +
      Finsupp.single ambientRowIdx y, (x, 0), ?_⟩
    change (x, y) = liftNamedRows modelRowClass _ + (3 : ℕ) • (x, (0 : ℤ))
    rw [map_add, liftNamedRows_single, liftNamedRows_single]
    have h0 : modelRowClass (translateRowIdx ⟨0, by decide⟩) = (2, 0) := rfl
    have ha : modelRowClass ambientRowIdx = (0, 1) := rfl
    rw [h0, ha]
    ext
    · simp; ring
    · simp

/-- Compiled tame DFT block sanity checks (`p = 2` block 0 and `p = 3` block 0). -/
theorem tame_pilot_blocks_checked :
    TameP2Block000.rows.all (fun ir => WST.Hodge.PackedRowTrace.rowCheck 2 TameP2Block000.trace ir.1 ir.2) = true ∧
    TameP3Block000.rows.all (fun ir => WST.Hodge.PackedRowTrace.rowCheck 3 TameP3Block000.trace ir.1 ir.2) = true :=
  ⟨TameP2Block000.checked, TameP3Block000.checked⟩

end ConcreteBridgeTests

#print axioms ambientRowIdx_is_registry_ambient
#print axioms translateRowIdx_is_registry_basis
#print axioms enlargedRowIdx_is_registry_extra
#print axioms coneRowIdx_is_registry_cone
#print axioms tameCycle2_ne_ambient
#print axioms tameCycle3_ne_ambient
#print axioms nonzero_relation_killed
#print axioms unit_first_coord_from_signed_cycles
#print axioms model_named_chow_surjective
#print axioms tame_pilot_blocks_checked

end WST.Hodge.CB1TameTest
