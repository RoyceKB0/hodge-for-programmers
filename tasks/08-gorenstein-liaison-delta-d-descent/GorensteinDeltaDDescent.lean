/-
GorensteinDeltaDDescent.lean
============================
Formal Lean 4 theorems generalizing primitive Hodge discriminant descent,
non-CI Gorenstein liaison, 2D lexicographic termination, and unimodular
`GL_2(ℤ)` Gauss/LLL lattice reduction to arbitrary smooth hypersurface
fourfolds `X_d ⊂ ℙ^5` (instantiated across `d ∈ {4, 6, 33, 50, 114}`).

Targeted lightweight Mathlib tactic imports only (no monolithic `import Mathlib`).
Kernel-verified strictly within standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Hodge.GorensteinDeltaD

/-- Primitive Hodge discriminant `Δ_d(S) := d · ⟨S, S⟩ - deg(S)^2` on a smooth
degree-`d` hypersurface fourfold `X_d ⊂ ℙ^5`. -/
def hodgeDiscriminant (d selfInt deg : ℤ) : ℤ :=
  d * selfInt - deg ^ 2

/-- Scaled primitive intersection pairing `d · ⟨S_prim, G_prim⟩ = d · ι - deg(S) · deg(G)`
on `X_d ⊂ ℙ^5`. -/
def primPairingD (d degS degG iota : ℤ) : ℤ :=
  d * iota - degS * degG

/-- Self-intersection formula `⟨S, S⟩_{X_d} = ∫_S c_2(N_{S/X_d})` for a smooth surface
`S ⊂ X_d ⊂ ℙ^5` with degree `degS = H_S^2`, canonical degree `hDotK = H_S · K_S`,
`kSq = K_S^2`, and topological Euler characteristic `eulerE = e(S)`. -/
def surfaceSelfIntXd (d degS hDotK kSq eulerE : ℤ) : ℤ :=
  (d ^ 2 - 6 * d + 15) * degS + (6 - d) * hDotK + kSq - eulerE

/-- Lexicographic 2D potential `Φ(Δ_d, deg) = (D_cap + 1) * Δ_d + deg` on the
bounded degree window `0 ≤ deg ≤ D_cap`. -/
def lexPotential (D_cap delta deg : ℕ) : ℕ :=
  (D_cap + 1) * delta + deg

/-- Iterate a deterministic partial transition function `step : S → Option S`. -/
def iterStep {S : Type*} (step : S → Option S) (s₀ : S) : ℕ → Option S
  | 0 => some s₀
  | n + 1 => (iterStep step s₀ n).bind step

/-! ### Canonical Surface Self-Intersections and Discriminants on `X_d ⊂ ℙ^5` -/

/-- Complete-intersection hyperplane section `H^2 = X_d ∩ H_1 ∩ H_2`:
`deg = d`, `H·K = d(d-4)`, `K^2 = d(d-4)^2`, `e = d(d^2 - 4d + 6)` gives
`⟨H^2, H^2⟩_{X_d} = d` and `Δ_d(H^2) = 0` for all `d : ℤ`. -/
theorem ciHyperplane_hodgeDiscriminant_zero (d : ℤ) :
    surfaceSelfIntXd d d (d * (d - 4)) (d * (d - 4) ^ 2) (d * (d ^ 2 - 4 * d + 6)) = d ∧
    hodgeDiscriminant d
      (surfaceSelfIntXd d d (d * (d - 4)) (d * (d - 4) ^ 2) (d * (d ^ 2 - 4 * d + 6))) d = 0 := by
  unfold surfaceSelfIntXd hodgeDiscriminant
  constructor <;> ring

/-- Plane `ℙ^2 ⊂ X_d`: `(deg, H·K, K^2, e) = (1, -3, 9, 3)` has
`Δ_d(ℙ^2) = (d - 1)^3` identically for all `d : ℤ`. -/
theorem plane_hodgeDiscriminant_eq_cube (d : ℤ) :
    hodgeDiscriminant d (surfaceSelfIntXd d 1 (-3) 9 3) 1 = (d - 1) ^ 3 := by
  unfold surfaceSelfIntXd hodgeDiscriminant
  ring

/-- Smooth quadric surface `Q_2 ⊂ X_d`: `(deg, H·K, K^2, e) = (2, -4, 8, 4)` has
`Δ_d(Q_2) = 2 (d - 1)^2 (d - 2)` identically for all `d : ℤ`. -/
theorem quadric_hodgeDiscriminant_eq (d : ℤ) :
    hodgeDiscriminant d (surfaceSelfIntXd d 2 (-4) 8 4) 2 = 2 * (d - 1) ^ 2 * (d - 2) := by
  unfold surfaceSelfIntXd hodgeDiscriminant
  ring

/-- Rational normal cubic scroll `S(1,2) ⊂ X_d`: `(deg, H·K, K^2, e) = (3, -5, 8, 4)` has
`Δ_d(S(1,2)) = (d - 1)(3 d^2 - 10 d + 9)` identically for all `d : ℤ`. -/
theorem cubicScroll_hodgeDiscriminant_eq (d : ℤ) :
    hodgeDiscriminant d (surfaceSelfIntXd d 3 (-5) 8 4) 3 =
      (d - 1) * (3 * d ^ 2 - 10 * d + 9) := by
  unfold surfaceSelfIntXd hodgeDiscriminant
  ring

/-- Rational normal quartic scroll `S(2,2) ⊂ X_d`: `(deg, H·K, K^2, e) = (4, -6, 8, 4)` has
`Δ_d(S(2,2)) = 2 (d - 2)(2 d^2 - 5 d + 4)` identically for all `d : ℤ`. -/
theorem quarticScroll_hodgeDiscriminant_eq (d : ℤ) :
    hodgeDiscriminant d (surfaceSelfIntXd d 4 (-6) 8 4) 4 =
      2 * (d - 2) * (2 * d ^ 2 - 5 * d + 4) := by
  unfold surfaceSelfIntXd hodgeDiscriminant
  ring

/-- General degree-`n` rational normal scroll `S_n ⊂ X_d` (`H·K = -(n + 2)`, `K^2 = 8`, `e = 4`). -/
theorem rationalScroll_hodgeDiscriminant_general (d n : ℤ) :
    surfaceSelfIntXd d n (-(n + 2)) 8 4 = n * d ^ 2 - (5 * n - 2) * d + (9 * n - 8) ∧
    hodgeDiscriminant d (surfaceSelfIntXd d n (-(n + 2)) 8 4) n =
      n * d ^ 3 - (5 * n - 2) * d ^ 2 + (9 * n - 8) * d - n ^ 2 := by
  unfold surfaceSelfIntXd hodgeDiscriminant
  constructor <;> ring

/-- Strict canonical anchor ladder `0 < Δ_d(ℙ^2) < Δ_d(Q_2) < Δ_d(S(1,2)) < Δ_d(S(2,2))`
holds for every hypersurface degree `d ≥ 4`. -/
theorem canonical_anchor_ordering (d : ℤ) (hd : 4 ≤ d) :
    0 < hodgeDiscriminant d (surfaceSelfIntXd d 1 (-3) 9 3) 1 ∧
    hodgeDiscriminant d (surfaceSelfIntXd d 1 (-3) 9 3) 1 <
      hodgeDiscriminant d (surfaceSelfIntXd d 2 (-4) 8 4) 2 ∧
    hodgeDiscriminant d (surfaceSelfIntXd d 2 (-4) 8 4) 2 <
      hodgeDiscriminant d (surfaceSelfIntXd d 3 (-5) 8 4) 3 ∧
    hodgeDiscriminant d (surfaceSelfIntXd d 3 (-5) 8 4) 3 <
      hodgeDiscriminant d (surfaceSelfIntXd d 4 (-6) 8 4) 4 := by
  rw [plane_hodgeDiscriminant_eq_cube, quadric_hodgeDiscriminant_eq,
      cubicScroll_hodgeDiscriminant_eq, quarticScroll_hodgeDiscriminant_eq]
  have ht : 0 ≤ d - 4 := by linarith
  have h1 : (d - 1) ^ 3 = (d - 4) ^ 3 + 9 * (d - 4) ^ 2 + 27 * (d - 4) + 27 := by ring
  have h2 : 2 * (d - 1) ^ 2 * (d - 2) - (d - 1) ^ 3 =
      (d - 4) ^ 3 + 7 * (d - 4) ^ 2 + 15 * (d - 4) + 9 := by ring
  have h3 : (d - 1) * (3 * d ^ 2 - 10 * d + 9) - 2 * (d - 1) ^ 2 * (d - 2) =
      (d - 4) ^ 3 + 7 * (d - 4) ^ 2 + 17 * (d - 4) + 15 := by ring
  have h4 : 2 * (d - 2) * (2 * d ^ 2 - 5 * d + 4) - (d - 1) * (3 * d ^ 2 - 10 * d + 9) =
      (d - 4) ^ 3 + 7 * (d - 4) ^ 2 + 17 * (d - 4) + 13 := by ring
  have hsq : 0 ≤ (d - 4) ^ 2 := sq_nonneg (d - 4)
  have hcu : 0 ≤ (d - 4) ^ 3 := by
    have hpow : (d - 4) ^ 3 = (d - 4) * (d - 4) ^ 2 := by ring
    rw [hpow]
    exact mul_nonneg ht hsq
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact canonical discriminant table for `ℙ^2`, `Q_2`, `S(1,2)`, `S(2,2)` across
`d ∈ {4, 6, 33, 50, 114}`. -/
theorem canonical_discriminants_d4_d6_d33_d50_d114 :
    -- d = 4
    hodgeDiscriminant 4 (surfaceSelfIntXd 4 1 (-3) 9 3) 1 = 27 ∧
    hodgeDiscriminant 4 (surfaceSelfIntXd 4 2 (-4) 8 4) 2 = 36 ∧
    hodgeDiscriminant 4 (surfaceSelfIntXd 4 3 (-5) 8 4) 3 = 51 ∧
    hodgeDiscriminant 4 (surfaceSelfIntXd 4 4 (-6) 8 4) 4 = 64 ∧
    -- d = 6
    hodgeDiscriminant 6 (surfaceSelfIntXd 6 1 (-3) 9 3) 1 = 125 ∧
    hodgeDiscriminant 6 (surfaceSelfIntXd 6 2 (-4) 8 4) 2 = 200 ∧
    hodgeDiscriminant 6 (surfaceSelfIntXd 6 3 (-5) 8 4) 3 = 285 ∧
    hodgeDiscriminant 6 (surfaceSelfIntXd 6 4 (-6) 8 4) 4 = 368 ∧
    -- d = 33
    hodgeDiscriminant 33 (surfaceSelfIntXd 33 1 (-3) 9 3) 1 = 32768 ∧
    hodgeDiscriminant 33 (surfaceSelfIntXd 33 2 (-4) 8 4) 2 = 63488 ∧
    hodgeDiscriminant 33 (surfaceSelfIntXd 33 3 (-5) 8 4) 3 = 94272 ∧
    hodgeDiscriminant 33 (surfaceSelfIntXd 33 4 (-6) 8 4) 4 = 125054 ∧
    -- d = 50
    hodgeDiscriminant 50 (surfaceSelfIntXd 50 1 (-3) 9 3) 1 = 117649 ∧
    hodgeDiscriminant 50 (surfaceSelfIntXd 50 2 (-4) 8 4) 2 = 230496 ∧
    hodgeDiscriminant 50 (surfaceSelfIntXd 50 3 (-5) 8 4) 3 = 343441 ∧
    hodgeDiscriminant 50 (surfaceSelfIntXd 50 4 (-6) 8 4) 4 = 456384 ∧
    -- d = 114
    hodgeDiscriminant 114 (surfaceSelfIntXd 114 1 (-3) 9 3) 1 = 1442897 ∧
    hodgeDiscriminant 114 (surfaceSelfIntXd 114 2 (-4) 8 4) 2 = 2860256 ∧
    hodgeDiscriminant 114 (surfaceSelfIntXd 114 3 (-5) 8 4) 3 = 4277841 ∧
    hodgeDiscriminant 114 (surfaceSelfIntXd 114 4 (-6) 8 4) 4 = 5695424 := by
  unfold hodgeDiscriminant surfaceSelfIntXd
  norm_num

/-! ### Theorem 1 — Exact Gorenstein Liaison Shift Law -/

/-- **Theorem 1 — Exact Gorenstein Liaison Shift Law:**
For any hypersurface degree `d : ℤ`, linking `[S'] = [G] - [S]` with
`deg' = degG - degS` and `selfInt' = selfIntG - 2 * iota + selfIntS` shifts `Δ_d`
by `Δ_d(G) - 2 * (d * iota - degS * degG)`. -/
theorem gorenstein_liaison_shift_law
    (d degS selfIntS degG selfIntG iota : ℤ) :
    hodgeDiscriminant d (selfIntG - 2 * iota + selfIntS) (degG - degS) -
        hodgeDiscriminant d selfIntS degS =
      hodgeDiscriminant d selfIntG degG - 2 * (d * iota - degS * degG) := by
  unfold hodgeDiscriminant
  ring

/-- Equivalent form of Theorem 1 expressed via `primPairingD`. -/
theorem gorenstein_liaison_shift_law_prim
    (d degS selfIntS degG selfIntG iota : ℤ) :
    hodgeDiscriminant d (selfIntG - 2 * iota + selfIntS) (degG - degS) -
        hodgeDiscriminant d selfIntS degS =
      hodgeDiscriminant d selfIntG degG - 2 * primPairingD d degS degG iota := by
  unfold primPairingD
  exact gorenstein_liaison_shift_law d degS selfIntS degG selfIntG iota

/-! ### Theorem 2 — Complete-Intersection Level-Set Trapping -/

/-- **Theorem 2 — Complete-Intersection Level-Set Trapping:**
For every hypersurface degree `d` and every CI link `G = k • H^2`
(`degG = k * d`, `selfIntG = k^2 * d`, `iota = k * degS`), both `Δ_d(G) = 0` and
`Δ_d(G - S) = Δ_d(S)` hold identically for all `d k degS selfIntS : ℤ`. -/
theorem ci_link_discriminant_zero_and_level_set_trapped
    (d k degS selfIntS : ℤ) :
    hodgeDiscriminant d (k ^ 2 * d) (k * d) = 0 ∧
    hodgeDiscriminant d (k ^ 2 * d - 2 * (k * degS) + selfIntS) (k * d - degS) =
      hodgeDiscriminant d selfIntS degS := by
  unfold hodgeDiscriminant
  constructor <;> ring

/-! ### Theorem 3 — Strict Non-CI Gorenstein Descent -/

/-- **Theorem 3 — Strict Non-CI Gorenstein Descent:**
Whenever `Δ_d(G) < 2 * (d * iota - degS * degG)`, linking inside `G` strictly lowers
the primitive Hodge discriminant `Δ_d(G - S) < Δ_d(S)`. -/
theorem non_ci_gorenstein_strict_descent
    (d degS selfIntS degG selfIntG iota : ℤ)
    (h_gain : hodgeDiscriminant d selfIntG degG < 2 * (d * iota - degS * degG)) :
    hodgeDiscriminant d (selfIntG - 2 * iota + selfIntS) (degG - degS) <
      hodgeDiscriminant d selfIntS degS := by
  have hshift := gorenstein_liaison_shift_law d degS selfIntS degG selfIntG iota
  linarith

/-- Nonnegative-discriminant refinement of Theorem 3: `0 ≤ Δ_d(S') < Δ_d(S)`. -/
theorem non_ci_strict_descent_nonneg
    (d degS selfIntS degG selfIntG iota : ℤ)
    (h_nonneg : 0 ≤ hodgeDiscriminant d (selfIntG - 2 * iota + selfIntS) (degG - degS))
    (h_gain : hodgeDiscriminant d selfIntG degG < 2 * primPairingD d degS degG iota) :
    0 ≤ hodgeDiscriminant d (selfIntG - 2 * iota + selfIntS) (degG - degS) ∧
    hodgeDiscriminant d (selfIntG - 2 * iota + selfIntS) (degG - degS) <
      hodgeDiscriminant d selfIntS degS := by
  exact ⟨h_nonneg, non_ci_gorenstein_strict_descent d degS selfIntS degG selfIntG iota h_gain⟩

/-- General-degree union discriminant law and non-overlap (`nu = 0`) peeling dichotomy:
for `[G] = [S] + [R]` with overlap `nu = ⟨S, R⟩`,
`Δ_d(G) = Δ_d(S) + Δ_d(R) + 2(d·nu - degS·degR)`, and at `nu = 0`,
peeling `S` strictly drops `Δ_d` iff `2 · degS · degR < Δ_d(S)`. -/
theorem union_disc_non_overlap_cutoff
    (d degS selfIntS degR selfIntR nu : ℤ) :
    hodgeDiscriminant d (selfIntS + 2 * nu + selfIntR) (degS + degR) =
      hodgeDiscriminant d selfIntS degS + hodgeDiscriminant d selfIntR degR +
        2 * (d * nu - degS * degR) ∧
    (hodgeDiscriminant d selfIntR degR <
        hodgeDiscriminant d (selfIntS + selfIntR) (degS + degR) ↔
      2 * degS * degR < hodgeDiscriminant d selfIntS degS) := by
  have hunion :
      hodgeDiscriminant d (selfIntS + 2 * nu + selfIntR) (degS + degR) =
        hodgeDiscriminant d selfIntS degS + hodgeDiscriminant d selfIntR degR +
          2 * (d * nu - degS * degR) := by
    unfold hodgeDiscriminant
    ring
  have hzero :
      hodgeDiscriminant d (selfIntS + selfIntR) (degS + degR) -
          hodgeDiscriminant d selfIntR degR =
        hodgeDiscriminant d selfIntS degS - 2 * degS * degR := by
    unfold hodgeDiscriminant
    ring
  exact ⟨hunion, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ### Theorem 4 — 2D Lexicographic Potential Drop & Unconditional Termination -/

/-- Vertical (non-CI `Δ_d`-descent) strict drop of `lexPotential`:
whenever `delta' < delta` and `deg' ≤ D_cap`, `Φ(delta', deg') < Φ(delta, deg)`
even if `deg' > deg`. -/
theorem lexPotential_strict_drop_non_ci
    (D_cap delta delta' deg deg' : ℕ)
    (h_delta : delta' < delta)
    (h_cap : deg' ≤ D_cap) :
    lexPotential D_cap delta' deg' < lexPotential D_cap delta deg := by
  unfold lexPotential
  have h1 : delta' + 1 ≤ delta := h_delta
  have h2 : (D_cap + 1) * (delta' + 1) ≤ (D_cap + 1) * delta :=
    Nat.mul_le_mul_left (D_cap + 1) h1
  have h3 : deg' < D_cap + 1 := Nat.lt_succ_of_le h_cap
  linarith

/-- Horizontal (fixed-`Δ_d` CI degree-reduction) strict drop of `lexPotential`:
whenever `delta' = delta`, `deg' < deg`, and `deg ≤ D_cap`,
`Φ(delta', deg') < Φ(delta, deg)`. -/
theorem lexPotential_strict_drop_ci
    (D_cap delta delta' deg deg' : ℕ)
    (h_eq : delta' = delta)
    (h_deg : deg' < deg)
    (h_cap : deg ≤ D_cap) :
    lexPotential D_cap delta' deg' < lexPotential D_cap delta deg := by
  unfold lexPotential
  have _ : deg' < D_cap := lt_of_lt_of_le h_deg h_cap
  rw [h_eq]
  omega

/-- **Theorem 4 — Unconditional 2D Lexicographic `(Δ_d, deg)` Descent Termination:**
Inside the bounded degree window `0 ≤ deg ≤ D_cap` with nonnegative `Δ_d`, any deterministic
transition combining horizontal fixed-`Δ_d` CI degree-reduction steps and vertical non-CI
`Δ_d`-descent steps terminates unconditionally within `lexPotential D_cap s₀.1 s₀.2 + 1` steps. -/
theorem lexicographic_2d_termination
    (D_cap : ℕ) (step : ℕ × ℕ → Option (ℕ × ℕ)) (s₀ : ℕ × ℕ)
    (h₀_cap : s₀.2 ≤ D_cap)
    (h_step : ∀ p p' : ℕ × ℕ, p.2 ≤ D_cap → step p = some p' →
      p'.2 ≤ D_cap ∧ ((p'.1 = p.1 ∧ p'.2 < p.2) ∨ p'.1 < p.1)) :
    iterStep step s₀ (lexPotential D_cap s₀.1 s₀.2 + 1) = none ∧
    ∃ k ≤ lexPotential D_cap s₀.1 s₀.2, ∃ p : ℕ × ℕ,
      iterStep step s₀ k = some p ∧ step p = none ∧ p.2 ≤ D_cap := by
  have h_inv : ∀ k p, iterStep step s₀ k = some p →
      p.2 ≤ D_cap ∧ lexPotential D_cap p.1 p.2 + k ≤ lexPotential D_cap s₀.1 s₀.2 := by
    intro k
    induction k with
    | zero =>
      intro p hp
      simp only [iterStep, Option.some.injEq] at hp
      subst hp
      exact ⟨h₀_cap, by omega⟩
    | succ k ih =>
      intro p' hp'
      simp only [iterStep, Option.bind_eq_some_iff] at hp'
      rcases hp' with ⟨p, hprev, hst⟩
      obtain ⟨hp_cap, hp_pot⟩ := ih p hprev
      obtain ⟨hp'_cap, hmove⟩ := h_step p p' hp_cap hst
      have hdrop : lexPotential D_cap p'.1 p'.2 < lexPotential D_cap p.1 p.2 := by
        rcases hmove with ⟨heq, hlt⟩ | hlt
        · exact lexPotential_strict_drop_ci D_cap p.1 p'.1 p.2 p'.2 heq hlt hp_cap
        · exact lexPotential_strict_drop_non_ci D_cap p.1 p'.1 p.2 p'.2 hlt hp'_cap
      exact ⟨hp'_cap, by omega⟩
  have h_none : iterStep step s₀ (lexPotential D_cap s₀.1 s₀.2 + 1) = none := by
    cases h : iterStep step s₀ (lexPotential D_cap s₀.1 s₀.2 + 1) with
    | none => rfl
    | some p =>
      have hb := (h_inv (lexPotential D_cap s₀.1 s₀.2 + 1) p h).2
      omega
  refine ⟨h_none, ?_⟩
  have h_exists : ∀ N, iterStep step s₀ (N + 1) = none →
      ∃ k ≤ N, ∃ p, iterStep step s₀ k = some p ∧ step p = none := by
    intro N
    induction N with
    | zero =>
      intro h0
      refine ⟨0, le_refl 0, s₀, rfl, ?_⟩
      simpa [iterStep] using h0
    | succ N ih =>
      intro hsucc
      cases hN : iterStep step s₀ (N + 1) with
      | none =>
        obtain ⟨k, hk, p, hp, hst⟩ := ih hN
        exact ⟨k, Nat.le_succ_of_le hk, p, hp, hst⟩
      | some p =>
        refine ⟨N + 1, le_refl _, p, hN, ?_⟩
        change (iterStep step s₀ (N + 1)).bind step = none at hsucc
        rw [hN] at hsucc
        exact hsucc
  obtain ⟨k, hk, p, hp, hst⟩ := h_exists (lexPotential D_cap s₀.1 s₀.2) h_none
  exact ⟨k, hk, p, hp, hst, (h_inv k p hp).1⟩

/-! ### Theorem 5 — `GL_2(ℤ)` Unimodular Congruence & Gauss/LLL Shear Norm Drop -/

/-- **Theorem 5a — `GL_2(ℤ)` Unimodular Congruence Preserves Gram Determinant:**
If `U = [[u00, u01], [u10, u11]] ∈ GL_2(ℤ)` (`det(U) = 1 ∨ det(U) = -1`), then the
congruent symmetric Gram matrix `U^T G U` of `G = [[a, b], [b, c]]` has determinant
identical to `a * c - b^2`. -/
theorem gl2_unimodular_preserves_gram_det
    (a b c u00 u01 u10 u11 : ℤ)
    (h_det : u00 * u11 - u01 * u10 = 1 ∨ u00 * u11 - u01 * u10 = -1) :
    let a' := u00 * (a * u00 + b * u10) + u10 * (b * u00 + c * u10)
    let b' := u00 * (a * u01 + b * u11) + u10 * (b * u01 + c * u11)
    let c' := u01 * (a * u01 + b * u11) + u11 * (b * u01 + c * u11)
    a' * c' - b' ^ 2 = a * c - b ^ 2 := by
  have hsq : (u00 * u11 - u01 * u10) ^ 2 = 1 := by
    rcases h_det with h | h <;> rw [h] <;> norm_num
  have hid :
      (u00 * (a * u00 + b * u10) + u10 * (b * u00 + c * u10)) *
      (u01 * (a * u01 + b * u11) + u11 * (b * u01 + c * u11)) -
      (u00 * (a * u01 + b * u11) + u10 * (b * u01 + c * u11)) ^ 2 =
      (u00 * u11 - u01 * u10) ^ 2 * (a * c - b ^ 2) := by
    ring
  dsimp only
  rw [hid, hsq, one_mul]

/-- **Theorem 5b — Gauss / LLL Shear Strict Norm Drop:**
Under the unimodular shear `v₂' = v₂ - q v₁`, `c' = c - 2 q b + q^2 a < c`
whenever `q * (q * a - 2 * b) < 0`. -/
theorem gauss_lll_shear_strict_norm_drop
    (a b c q : ℤ) (h_drop : q * (q * a - 2 * b) < 0) :
    c - 2 * q * b + q ^ 2 * a < c := by
  have hid : c - 2 * q * b + q ^ 2 * a - c = q * (q * a - 2 * b) := by ring
  linarith

/-- Gauss/LLL-reduced 2-lattice Hermite bound:
`0 ≤ a ≤ c` and `2 |b| ≤ a` imply `3 a^2 ≤ 4 (a c - b^2)`. -/
theorem gauss_lll_reduced_hermite_bound
    (a b c : ℤ) (ha : 0 ≤ a) (hle : a ≤ c) (hred : -a ≤ 2 * b ∧ 2 * b ≤ a) :
    3 * a ^ 2 ≤ 4 * (a * c - b ^ 2) := by
  have hid : 4 * (a * c - b ^ 2) - 3 * a ^ 2 =
      4 * a * (c - a) + (a - 2 * b) * (a + 2 * b) := by ring
  have h1 : 0 ≤ 4 * a * (c - a) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (a - 2 * b) * (a + 2 * b) := mul_nonneg (by linarith) (by linarith)
  linarith

/-! ### Concrete Multi-Step 2D Descent & `GL_2(ℤ)` Certificates across `d ∈ {4, 6, 33, 50, 114}` -/

/-- Concrete 7-step mixed CI + non-CI Gorenstein 2D `(Δ_4, deg)` descent (`D_cap = 200`)
from `(deg=7, Δ_4=115)` to `CI(H^2)` `(deg=4, Δ_4=0)` and `GL_2(ℤ)` unimodular LLL
reduction (`det U = -1`) from `[[643, 2303], [2303, 8251]]` to `[[27, 12], [12, 64]]`. -/
theorem descent_and_gl2_cert_d4 :
    -- Step 1 (CI k=3): (deg=7, s=41, Δ=115) -> (deg=5, s=35, Δ=115)
    hodgeDiscriminant 4 41 7 = 115 ∧
    hodgeDiscriminant 4 (3 ^ 2 * 4 - 2 * (3 * 7) + 41) (3 * 4 - 7) = 115 ∧
    -- Step 2 (Non-CI -> S(2,2)): (5,35,115) -> (4,20,64)
    hodgeDiscriminant 4 (57 - 2 * 36 + 35) (9 - 5) = 64 ∧
    -- Step 3 (Non-CI -> S(1,2)): (4,20,64) -> (3,15,51)
    hodgeDiscriminant 4 (37 - 2 * 21 + 20) (7 - 4) = 51 ∧
    -- Step 4 (Non-CI -> 2H^2-Q_2): (3,15,51) -> (6,18,36), deg rises 3 -> 6 <= 200
    hodgeDiscriminant 4 (35 - 2 * 16 + 15) (9 - 3) = 36 ∧
    -- Step 5 (CI k=2 -> Q_2): (6,18,36) -> (2,10,36)
    hodgeDiscriminant 4 (2 ^ 2 * 4 - 2 * (2 * 6) + 18) (2 * 4 - 6) = 36 ∧
    -- Step 6 (Non-CI -> ℙ^2): (2,10,36) -> (1,7,27)
    hodgeDiscriminant 4 (17 - 2 * 10 + 10) (3 - 2) = 27 ∧
    -- Step 7 (Non-CI -> CI H^2): (1,7,27) -> (4,4,0)
    hodgeDiscriminant 4 (11 - 2 * 7 + 7) (5 - 1) = 0 ∧
    -- Strict 2D lexPotential drop across all 7 steps (D_cap = 200)
    lexPotential 200 0 4 < lexPotential 200 27 1 ∧
    lexPotential 200 27 1 < lexPotential 200 36 2 ∧
    lexPotential 200 36 2 < lexPotential 200 36 6 ∧
    lexPotential 200 36 6 < lexPotential 200 51 3 ∧
    lexPotential 200 51 3 < lexPotential 200 64 4 ∧
    lexPotential 200 64 4 < lexPotential 200 115 5 ∧
    lexPotential 200 115 5 < lexPotential 200 115 7 ∧
    -- GL_2(ℤ) unimodular congruence U = [[-7, 11], [2, -3]] (det = -1)
    ((-7 : ℤ) * (-3) - 11 * 2 = -1) ∧
    ((-7 : ℤ) * (643 * (-7) + 2303 * 2) + 2 * (2303 * (-7) + 8251 * 2) = 27) ∧
    ((-7 : ℤ) * (643 * 11 + 2303 * (-3)) + 2 * (2303 * 11 + 8251 * (-3)) = 12) ∧
    ((11 : ℤ) * (643 * 11 + 2303 * (-3)) + (-3) * (2303 * 11 + 8251 * (-3)) = 64) ∧
    ((643 : ℤ) * 8251 - 2303 ^ 2 = 27 * 64 - 12 ^ 2) := by
  unfold hodgeDiscriminant lexPotential
  norm_num

/-- Concrete 7-step mixed CI + non-CI Gorenstein 2D `(Δ_6, deg)` descent (`D_cap = 200`)
from `(deg=7, Δ_6=533)` to `CI(H^2)` `(deg=6, Δ_6=0)` and `GL_2(ℤ)` unimodular LLL
reduction (`det U = +1`) from `[[7397, 26882], [26882, 97700]]` to `[[125, 32], [32, 368]]`. -/
theorem descent_and_gl2_cert_d6 :
    hodgeDiscriminant 6 97 7 = 533 ∧
    hodgeDiscriminant 6 (2 ^ 2 * 6 - 2 * (2 * 7) + 97) (2 * 6 - 7) = 533 ∧
    hodgeDiscriminant 6 (159 - 2 * 94 + 93) (9 - 5) = 368 ∧
    hodgeDiscriminant 6 (115 - 2 * 65 + 64) (7 - 4) = 285 ∧
    hodgeDiscriminant 6 (87 - 2 * 50 + 49) (7 - 3) = 200 ∧
    hodgeDiscriminant 6 (1 ^ 2 * 6 - 2 * (1 * 4) + 36) (1 * 6 - 4) = 200 ∧
    hodgeDiscriminant 6 (55 - 2 * 34 + 34) (3 - 2) = 125 ∧
    hodgeDiscriminant 6 (27 - 2 * 21 + 21) (7 - 1) = 0 ∧
    lexPotential 200 0 6 < lexPotential 200 125 1 ∧
    lexPotential 200 125 1 < lexPotential 200 200 2 ∧
    lexPotential 200 200 2 < lexPotential 200 200 4 ∧
    lexPotential 200 200 4 < lexPotential 200 285 3 ∧
    lexPotential 200 285 3 < lexPotential 200 368 4 ∧
    lexPotential 200 368 4 < lexPotential 200 533 5 ∧
    lexPotential 200 533 5 < lexPotential 200 533 7 ∧
    ((11 : ℤ) * 5 - (-18) * (-3) = 1) ∧
    ((11 : ℤ) * (7397 * 11 + 26882 * (-3)) + (-3) * (26882 * 11 + 97700 * (-3)) = 125) ∧
    ((11 : ℤ) * (7397 * (-18) + 26882 * 5) + (-3) * (26882 * (-18) + 97700 * 5) = 32) ∧
    ((-18 : ℤ) * (7397 * (-18) + 26882 * 5) + 5 * (26882 * (-18) + 97700 * 5) = 368) ∧
    ((7397 : ℤ) * 97700 - 26882 ^ 2 = 125 * 368 - 32 ^ 2) := by
  unfold hodgeDiscriminant lexPotential
  norm_num

/-- Concrete 7-step mixed CI + non-CI Gorenstein 2D `(Δ_33, deg)` descent (`D_cap = 200`)
from `(deg=28, Δ_33=158078)` to `CI(H^2)` `(deg=33, Δ_33=0)` and `GL_2(ℤ)` unimodular LLL
reduction (`det U = -1`) from `[[808148, 2878755], [2878755, 10259664]]` to
`[[32768, 1085], [1085, 125054]]`. -/
theorem descent_and_gl2_cert_d33 :
    hodgeDiscriminant 33 4814 28 = 158078 ∧
    hodgeDiscriminant 33 (1 ^ 2 * 33 - 2 * (1 * 28) + 4814) (1 * 33 - 28) = 158078 ∧
    hodgeDiscriminant 33 (8583 - 2 * 4792 + 4791) (9 - 5) = 125054 ∧
    hodgeDiscriminant 33 (6649 - 2 * 3791 + 3790) (7 - 4) = 94272 ∧
    hodgeDiscriminant 33 (4812 - 2 * 2858 + 2857) (34 - 3) = 63488 ∧
    hodgeDiscriminant 33 (1 ^ 2 * 33 - 2 * (1 * 31) + 1953) (1 * 33 - 31) = 63488 ∧
    hodgeDiscriminant 33 (2917 - 2 * 1924 + 1924) (3 - 2) = 32768 ∧
    hodgeDiscriminant 33 (1026 - 2 * 993 + 993) (34 - 1) = 0 ∧
    lexPotential 200 0 33 < lexPotential 200 32768 1 ∧
    lexPotential 200 32768 1 < lexPotential 200 63488 2 ∧
    lexPotential 200 63488 2 < lexPotential 200 63488 31 ∧
    lexPotential 200 63488 31 < lexPotential 200 94272 3 ∧
    lexPotential 200 94272 3 < lexPotential 200 125054 4 ∧
    lexPotential 200 125054 4 < lexPotential 200 158078 5 ∧
    lexPotential 200 158078 5 < lexPotential 200 158078 28 ∧
    ((-7 : ℤ) * (-3) - 11 * 2 = -1) ∧
    ((-7 : ℤ) * (808148 * (-7) + 2878755 * 2) + 2 * (2878755 * (-7) + 10259664 * 2) = 32768) ∧
    ((-7 : ℤ) * (808148 * 11 + 2878755 * (-3)) + 2 * (2878755 * 11 + 10259664 * (-3)) = 1085) ∧
    ((11 : ℤ) * (808148 * 11 + 2878755 * (-3)) + (-3) * (2878755 * 11 + 10259664 * (-3)) = 125054) ∧
    ((808148 : ℤ) * 10259664 - 2878755 ^ 2 = 32768 * 125054 - 1085 ^ 2) := by
  unfold hodgeDiscriminant lexPotential
  norm_num

/-- Concrete 7-step mixed CI + non-CI Gorenstein 2D `(Δ_50, deg)` descent (`D_cap = 200`)
from `(deg=45, Δ_50=574425)` to `CI(H^2)` `(deg=50, Δ_50=0)` and `GL_2(ℤ)` unimodular LLL
reduction (`det U = +1`) from `[[7123561, 25921146], [25921146, 94329156]]` to
`[[117649, 2496], [2496, 456384]]`. -/
theorem descent_and_gl2_cert_d50 :
    hodgeDiscriminant 50 11529 45 = 574425 ∧
    hodgeDiscriminant 50 (1 ^ 2 * 50 - 2 * (1 * 45) + 11529) (1 * 50 - 45) = 574425 ∧
    hodgeDiscriminant 50 (20619 - 2 * 11490 + 11489) (9 - 5) = 456384 ∧
    hodgeDiscriminant 50 (15999 - 2 * 9129 + 9128) (7 - 4) = 343441 ∧
    hodgeDiscriminant 50 (11527 - 2 * 6870 + 6869) (51 - 3) = 230496 ∧
    hodgeDiscriminant 50 (1 ^ 2 * 50 - 2 * (1 * 48) + 4656) (1 * 50 - 48) = 230496 ∧
    hodgeDiscriminant 50 (6963 - 2 * 4610 + 4610) (3 - 2) = 117649 ∧
    hodgeDiscriminant 50 (2403 - 2 * 2353 + 2353) (51 - 1) = 0 ∧
    lexPotential 200 0 50 < lexPotential 200 117649 1 ∧
    lexPotential 200 117649 1 < lexPotential 200 230496 2 ∧
    lexPotential 200 230496 2 < lexPotential 200 230496 48 ∧
    lexPotential 200 230496 48 < lexPotential 200 343441 3 ∧
    lexPotential 200 343441 3 < lexPotential 200 456384 4 ∧
    lexPotential 200 456384 4 < lexPotential 200 574425 5 ∧
    lexPotential 200 574425 5 < lexPotential 200 574425 45 ∧
    ((11 : ℤ) * 5 - (-18) * (-3) = 1) ∧
    ((11 : ℤ) * (7123561 * 11 + 25921146 * (-3)) + (-3) * (25921146 * 11 + 94329156 * (-3)) = 117649) ∧
    ((11 : ℤ) * (7123561 * (-18) + 25921146 * 5) + (-3) * (25921146 * (-18) + 94329156 * 5) = 2496) ∧
    ((-18 : ℤ) * (7123561 * (-18) + 25921146 * 5) + 5 * (25921146 * (-18) + 94329156 * 5) = 456384) ∧
    ((7123561 : ℤ) * 94329156 - 25921146 ^ 2 = 117649 * 456384 - 2496 ^ 2) := by
  unfold hodgeDiscriminant lexPotential
  norm_num

/-- Concrete 7-step mixed CI + non-CI Gorenstein 2D `(Δ_114, deg)` descent (`D_cap = 200`)
from `(deg=109, Δ_114=7139225)` to `CI(H^2)` `(deg=114, Δ_114=0)` and `GL_2(ℤ)` unimodular
LLL reduction (`det U = -1`) from `[[35923673, 127910193], [127910193, 455667081]]` to
`[[1442897, 12992], [12992, 5695424]]`. -/
theorem descent_and_gl2_cert_d114 :
    hodgeDiscriminant 114 62729 109 = 7139225 ∧
    hodgeDiscriminant 114 (1 ^ 2 * 114 - 2 * (1 * 109) + 62729) (1 * 114 - 109) = 7139225 ∧
    hodgeDiscriminant 114 (112587 - 2 * 62626 + 62625) (9 - 5) = 5695424 ∧
    hodgeDiscriminant 114 (87487 - 2 * 49961 + 49960) (7 - 4) = 4277841 ∧
    hodgeDiscriminant 114 (62727 - 2 * 37526 + 37525) (115 - 3) = 2860256 ∧
    hodgeDiscriminant 114 (1 ^ 2 * 114 - 2 * (1 * 112) + 25200) (1 * 114 - 112) = 2860256 ∧
    hodgeDiscriminant 114 (37747 - 2 * 25090 + 25090) (3 - 2) = 1442897 ∧
    hodgeDiscriminant 114 (12771 - 2 * 12657 + 12657) (115 - 1) = 0 ∧
    lexPotential 200 0 114 < lexPotential 200 1442897 1 ∧
    lexPotential 200 1442897 1 < lexPotential 200 2860256 2 ∧
    lexPotential 200 2860256 2 < lexPotential 200 2860256 112 ∧
    lexPotential 200 2860256 112 < lexPotential 200 4277841 3 ∧
    lexPotential 200 4277841 3 < lexPotential 200 5695424 4 ∧
    lexPotential 200 5695424 4 < lexPotential 200 7139225 5 ∧
    lexPotential 200 7139225 5 < lexPotential 200 7139225 109 ∧
    ((-7 : ℤ) * (-3) - 11 * 2 = -1) ∧
    ((-7 : ℤ) * (35923673 * (-7) + 127910193 * 2) + 2 * (127910193 * (-7) + 455667081 * 2) = 1442897) ∧
    ((-7 : ℤ) * (35923673 * 11 + 127910193 * (-3)) + 2 * (127910193 * 11 + 455667081 * (-3)) = 12992) ∧
    ((11 : ℤ) * (35923673 * 11 + 127910193 * (-3)) + (-3) * (127910193 * 11 + 455667081 * (-3)) = 5695424) ∧
    ((35923673 : ℤ) * 455667081 - 127910193 ^ 2 = 1442897 * 5695424 - 12992 ^ 2) := by
  unfold hodgeDiscriminant lexPotential
  norm_num

end Hodge.GorensteinDeltaD
