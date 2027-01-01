import OMAInfiniteToFiniteSetReduction

/-!
# Stream Prefix Stabilization for Homogeneous Projective Equations

This module upgrades the finite-subset form of the Hilbert-basis result in
`OMAInfiniteToFiniteSetReduction` to an explicit *finite prefix* of any
countable stream of homogeneous equations.

For `f : Nat -> MvPolynomial ...`, there exists `N` such that the ideal and
projective zero locus defined by all `f i` are already defined by `f 0, ..., f N`.

Important: the theorem is existential. It does not compute `N` from an
arbitrary stream, nor give a uniform bound on `N`.

Compilation repairs applied relative to the untested candidate in
`upstream_orig/OMAStreamPrefixReduction.lean`:
- Added `set_option autoImplicit false` and `open OMAProjectiveLiaisonAdapter`
  so `projZeroLocus` resolves to `OMAProjectiveLiaisonAdapter.projZeroLocus`.
- Replaced the illegal in-tactic doc comment `/-- ... -/` before `let firstIndex`
  with a standard line comment `-- ...`.
- Reduced the dependent `if` in `hfirstIndex_spec` explicitly via `dsimp only [firstIndex]; rw [dif_pos hp]`.
-/

set_option autoImplicit false

namespace OMAStreamPrefixReduction

open OMA.S_wp_hodge_conjecture OMAProjectiveLiaisonAdapter Set
open scoped Classical

/--
An arbitrary countable stream of homogeneous projective equations stabilizes
at a finite prefix: the full ideal and the full projective zero locus are
already cut out by the first `N + 1` equations, for some `N`.

This is a genuine infinite-to-finite statement. The proof first uses the
repository's Hilbert-basis collapse to choose a finite subset of the stream,
then takes the maximum of the indices at which those finitely many equations
occur.
-/
theorem homogeneous_stream_stabilizes_at_finite_prefix
    {n : ℕ}
    (f : ℕ → MvPolynomial (Fin (n + 1)) ℂ)
    (hhom : ∀ i, ∃ d : ℕ, (f i).IsHomogeneous d) :
    ∃ N : ℕ,
      Ideal.span (Set.range f) =
        Ideal.span (Set.range (fun i : Fin (N + 1) => f i.val)) ∧
      projZeroLocus n (Set.range f) =
        projZeroLocus n (Set.range (fun i : Fin (N + 1) => f i.val)) := by
  have hhom_range :
      ∀ p ∈ Set.range f, ∃ d : ℕ, p.IsHomogeneous d := by
    intro p hp
    rcases hp with ⟨i, rfl⟩
    exact hhom i

  obtain ⟨F_fin, hF_sub, _hF_hom, hspan_eq, _hzero_eq, _hlinearized⟩ :=
    OMAInfiniteToFiniteSetReduction.hilbert_basis_infinite_equations_collapse_to_finset
      (n := n) (eqs := Set.range f) hhom_range

  -- Pick one stream index for each element of the finite generating subset.
  let firstIndex : MvPolynomial (Fin (n + 1)) ℂ → ℕ := fun p =>
    if hp : p ∈ (↑F_fin : Set (MvPolynomial (Fin (n + 1)) ℂ)) then
      Classical.choose (hF_sub hp)
    else 0

  have hfirstIndex_spec :
      ∀ p, p ∈ (↑F_fin : Set (MvPolynomial (Fin (n + 1)) ℂ)) →
        f (firstIndex p) = p := by
    intro p hp
    dsimp only [firstIndex]
    rw [dif_pos hp]
    exact Classical.choose_spec (hF_sub hp)

  let N : ℕ := F_fin.sup firstIndex

  have hF_prefix :
      (↑F_fin : Set (MvPolynomial (Fin (n + 1)) ℂ)) ⊆
        Set.range (fun i : Fin (N + 1) => f i.val) := by
    intro p hp
    have hidx_le : firstIndex p ≤ N := by
      exact Finset.le_sup hp
    refine ⟨⟨firstIndex p, Nat.lt_succ_of_le ?_⟩, ?_⟩
    · exact hidx_le
    · exact hfirstIndex_spec p hp

  have hprefix_sub_range :
      Set.range (fun i : Fin (N + 1) => f i.val) ⊆ Set.range f := by
    rintro p ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩

  have hspan_prefix :
      Ideal.span (Set.range f) =
        Ideal.span (Set.range (fun i : Fin (N + 1) => f i.val)) := by
    apply le_antisymm
    · calc
        Ideal.span (Set.range f) =
            Ideal.span (↑F_fin : Set (MvPolynomial (Fin (n + 1)) ℂ)) :=
          hspan_eq.symm
        _ ≤ Ideal.span (Set.range (fun i : Fin (N + 1) => f i.val)) :=
          Ideal.span_mono hF_prefix
    · exact Ideal.span_mono hprefix_sub_range

  have hlocus_prefix :
      projZeroLocus n (Set.range f) =
        projZeroLocus n (Set.range (fun i : Fin (N + 1) => f i.val)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl, hall⟩
      exact ⟨z, hz, rfl, fun g hg => hall g (hprefix_sub_range hg)⟩
    · rintro ⟨z, hz, rfl, hall⟩
      have hker :
          Ideal.span (Set.range (fun i : Fin (N + 1) => f i.val)) ≤
            RingHom.ker (MvPolynomial.eval z) := by
        rw [Ideal.span_le]
        intro g hg
        exact RingHom.mem_ker.mpr (hall g hg)
      refine ⟨z, hz, rfl, ?_⟩
      intro g hg
      have hmem :
          g ∈ Ideal.span (Set.range (fun i : Fin (N + 1) => f i.val)) := by
        rw [← hspan_prefix]
        exact Ideal.subset_span hg
      exact RingHom.mem_ker.mp (hker hmem)

  exact ⟨N, hspan_prefix, hlocus_prefix⟩

#print axioms homogeneous_stream_stabilizes_at_finite_prefix

end OMAStreamPrefixReduction
