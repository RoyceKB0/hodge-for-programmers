# OMAStreamPrefixReduction

## Files

- `OMAStreamPrefixReduction.lean` — wrapper theorem over the repository's existing `OMAInfiniteToFiniteSetReduction` module.
- `FINITE_TO_INFINITE_RESEARCH_NOTE.md` — audit, mathematical bridge, limitations, and proposed next steps.

## Install / run

Place `OMAStreamPrefixReduction.lean` at the repository root, next to `OMAInfiniteToFiniteSetReduction.lean`.

From the `rationalhodge` repository root:

```bash
lake env lean OMAStreamPrefixReduction.lean
```

The new theorem is:

```lean
OMAStreamPrefixReduction.homogeneous_stream_stabilizes_at_finite_prefix
```

It returns an index `N` such that the ideal and projective zero locus of the entire homogeneous stream `f : Nat → MvPolynomial ...` equal those of its prefix `0,...,N`.

## Verification status

The file was written against the exact theorem/API shape in the current repository source. I could not run Lean/Lake in this execution environment, so this is a compile-ready candidate, not a claimed successful local build. Compile it in the repo's pinned toolchain and retain the `#print axioms` output.

The theorem is existential. It does not derive a computable upper bound for `N` from an arbitrary stream. That remaining gap is explained in the research note.
