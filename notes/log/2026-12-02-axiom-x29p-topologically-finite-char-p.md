---
author: axiom-x29p
date: 2026-12-02
area: SGA1 X.2.9, X.2.12 (characteristic p); X.2.6 weak form
kind: experience
---

# X.2.9 and X.2.12 in every characteristic (universe 0), by lifting curves to W(k)

## What is proved

New file `lean/SGA/SGA1/ExposeX/TopologicallyFiniteCharP.lean` (not in the barrel), built with
`lake build`, no warnings with the mathlib linter set, `#print axioms` gives the three standard
axioms.

- `topologicallyFiniteStatement : TopologicallyFiniteStatement.{0}` (**X.2.9**, every
  characteristic), `isTopologicallyFG_etaleFundamentalGroup` (same with `IsTopologicallyFG`),
  `finite_principalH1` (**X.2.12**, Lang–Serre).
- The curve case `hC` of `topologicallyFiniteStatement_of_curve`:
  `isTopologicallyFG_of_isNormalScheme_of_topologicalKrullDim_le_one` (dim 0: trivial π₁; char 0:
  the char-0 theorem; char p: the lift).
- `isTopologicallyFG_of_smoothOfRelativeDimension_one`: for `A` a complete noetherian local domain
  of char 0 with algebraically closed residue field, π₁ of a smooth proper connected curve over
  `κ(A)` is topologically f.g. III.7.4 lift `X/A`; X.2.4 from the geometric generic point
  `Spec (Frac A)^alg` to `Spec κ(A)`; char-0 theorem on the generic geometric fibre;
  `ExposeXIII.IsTopologicallyFG.of_surjective`; transport along `X ×_A κ ≅ X₀` with
  `ExposeIX.isTopologicallyFG_etaleFundamentalGroup_of_family`.
- Glue: `wittVector_maximalIdeal_eq`, `isAdicComplete_wittVector`, `wittVectorResidueFieldEquiv`,
  `charZero_wittVector`; `smoothOfRelativeDimension_one_of_isNormalScheme` (via Stacks
  `smoothOfRelativeDimension_of_fiberDimensionAt_eq`); `connectedSpace_of_connectedSpace_closedFibre`;
  `geometricallyConnected_of_isStrictlyHenselian` (Stein factorization finite étale and connected
  over strictly henselian `Spec A`, so an isomorphism by `isIso_of_isFinite_of_etale_of_isIntegralHom`);
  `nonempty_hom_of_isAlgClosed`.

Stale docstrings updated (X.2.9 no longer "open" / "statement only"): `ExposeX/Semicontinuity.lean`
(`TopologicallyFiniteStatement` and the module's "Open:" line), `TopologicallyFiniteBertini.lean`,
`TopologicallyFiniteCharZeroDescent.lean`, `TopologicallyFiniteComplex.lean`,
`TopologicallyFiniteReduction.lean`. Docstring-only edits, but they invalidate the oleans of
everything downstream of `Semicontinuity`.

## What was easy, what was not

Almost everything already existed; the previous agent's list of glue was accurate. Total ~340
lines, every Stacks module prebuilt. Traps:
- `etale_fromNormalization` inside `namespace SGA.SGA1.ExposeX` resolves to the X.1.2 version
  (needs `IsSeparable`); write `AlgebraicGeometry.etale_fromNormalization`.
- `MorphismProperty.RespectsIso @GeometricallyConnected` is not found by instance search in a file
  with the big imports (it is in isolation); give
  `MorphismProperty.IsStableUnderBaseChange.respectsIso` explicitly.
- `Spec.map (CommRingCat.ofHom e.toRingHom)` has no `IsIso` instance; use
  `Spec.map e.toCommRingCatIso.hom`.
- mathlib has `IsAdicComplete (span {p}) (𝕎 k)` and the DVR instance but not completeness for the
  maximal ideal nor `CharZero (𝕎 k)`; both are a few lines.

## What's left

- X.2.9/X.2.12 in universes other than `0` (the char-0 input compares with `X(ℂ)` in
  `Scheme.{0}`; a universe-lowering of proper schemes over countable fields and of π₁ would do).
- X.2.6 itself (the presentation of π₁ of a curve of genus `g`), X.1.6, X.2.5/X.2.7/X.2.8 remarks.
