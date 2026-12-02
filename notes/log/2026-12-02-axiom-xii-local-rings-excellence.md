---
author: axiom-xii
date: 2026-12-02
area: SGA1 XII.2.1, XII.2.2, XII.3.1 (v), (vi)
kind: experience
---

# XII.2.1 (ii)–(viii) and XII.2.2 closed with the Stacks library; XII.3.1 (v), (vi) at closed points

## What is proved

All in `lean/SGA/SGA1/ExposeXII/`, namespace `SGA.SGA1.ExposeXII`; `lake build` of each module
passes without warnings, `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

- `LocalRingsExcellent.lean`. For a comparison homomorphism `a : A → A'` of noetherian local rings
  (`IsComparisonHom`: flat, `𝔪_A A' = 𝔪_{A'}`, same residue field) with `A` excellent:
  `IsComparisonHom.isReduced_iff`, `.isDomain_and_isIntegrallyClosed_iff`; without excellence
  `.isMaximalCohenMacaulay_iff`; `.completionEquiv : Â ≃+* Â'`.
  `AffineAnalytification.isExcellent_algStalk` and the local forms of XII.2.1 (vii), (vi), (ii)
  for `Spec 𝕜[x]/(g)`: `isReduced_stalk_analytification_iff`,
  `isDomain_and_isIntegrallyClosed_stalk_analytification_iff`,
  `isMaximalCohenMacaulay_stalk_analytification_iff`.
- `LocalRingsSerre.lean`. `(Rₖ)` and `(Sₖ)` (Stacks' `HasPropertyRk`, `HasSerreCondition`)
  ascend along regular ring maps (`hasPropertyRk_of_isRegularRingHom`,
  `hasSerreCondition_of_isRegularRingHom`); `IsComparisonHom.hasPropertyRk_iff`,
  `.hasSerreCondition_iff`; XII.2.1 (v), (iii) at a point
  (`AffineAnalytification.hasPropertyRk_stalk_analytification_iff`,
  `AnalyticGluing.hasPropertyRk_stalk_analyticSpace_iff`, and the `hasSerreCondition` twins).
- `LocalRingsScheme.lean`. For an abstract comparison morphism `φ : X' → X` and for
  `X^an → X` (`X` separated): XII.2.1 (vii) `AnalyticGluing.isReduced_iff_forall_isReduced_stalk_analyticSpace`,
  (vi) `AnalyticGluing.isNormal_iff_forall_stalk_analyticSpace` (Stacks' `IsNormal`),
  (iv) `AnalyticGluing.forall_isRegularLocalRing_stalk_iff_forall_stalk_analyticSpace`,
  (viii) `AnalyticGluing.topologicalKrullDim_eq_iSup_ringKrullDim_stalk_analyticSpace`, the
  pointwise forms (`isReduced_stalk_analyticSpace_iff`, …), and the affine forms
  `AffineAnalytification.isReduced_iff_forall_isReduced_stalk`, `.isNormal_iff_forall_stalk`.
- `ClosureComparisonUniverse.lean`. `Points.closureComparisonStatement :
  Points.ClosureComparisonStatement.{u}` (XII.2.2, affine form, every universe), and the affine
  XII.2.3, XII.3.2 (ii) without hypothesis (`Points.isClosed_preimage_toPrimeSpectrum_iff`,
  `isOpen_…`, `dense_…`, `Points.denseRange_proj_iff`).
- `MorphismComparisonFibres.lean`. `IsComparisonHom.quotientMap`, `isComparisonHom_closedFibreMap`;
  XII.3.1 (v), (vi), comparison of the fibre local rings at a point:
  `AnalyticGluing.isReduced_fibre_analyticMap_iff`,
  `AnalyticGluing.isDomain_and_isIntegrallyClosed_fibre_analyticMap_iff`; and "flat with reduced
  (normal) fibre local rings at the closed points of `X`" iff the same for `f^an` at all points
  (`flat_and_forall_isReduced_fibre_iff_forall_analyticMap`,
  `flat_and_forall_isIntegrallyClosed_fibre_iff_forall_analyticMap`).

Docstrings updated in `ExposeXII/{LocalRings,Comparison,StatementCorollaries,MorphismComparisonGlobal}.lean`.

## What was easy, and why

- `IsComparisonHom` already carried `bijective_completionHom`, so every "read `P` on the
  completion" argument is three lines once the Stacks lemma is found: 07NZ
  (`reducedness_and_adicCompletion`, pass the second universe explicitly: `.{u, 0}`), 07QV, 07QW,
  0FIZ, 07NX, `isNormalRing_adicCompletion_of_isExcellent_of_isNormalRing`
  (`…/ResolutionOfSurfaces/Lipman/ExcellentStalks.lean`, which also has
  `isExcellent_stalk_of_locallyOfFiniteType` and `isExcellent_of_essFiniteType`).
- For `(Rₖ)`, `(Sₖ)` there is no "excellent ⇒ completion has `P`" lemma, but
  `isRegularRingHom_algebraMap_adicCompletion` (0AH2) plus 033A / 0339 give it; the proofs of
  `isRegularRing_of_isRegularRingHom` and `isCohenMacaulayRing_of_isRegularRingHom` in
  `StacksFrontier/RingTheory/Regular/AscentAlongRegularRingHom.lean` are the template. To descend
  from `Â ≅ Â'` to `A'` without transporting `(Rₖ)` along a ring isomorphism, make `Â` an
  `A'`-algebra through `A' → Â' ≅ Â` (`IsComparisonHom.toCompletion`, faithfully flat) and apply
  0352 / 0353.
- The global statements need no openness of the `P`-locus (SGA uses it): in a Jacobson scheme
  every point specializes to a closed point, whose local ring localizes onto it
  (`forall_stalk_of_forall_mem_closedPoints`, generic in `P`).
- The universe transfer for XII.2.2 is 40 lines: a presentation `A ≅ ℂ[x]/I` lives in `Type`,
  and `toPrimeSpectrum (homeomorph e ψ) = (homeomorphOfRingEquiv e).symm (toPrimeSpectrum ψ)` is
  `rfl`.

## Traps

- `IsLocalization.AtPrime S p` hides `p.IsPrime`; `rw [h] at this` with `h : q.comap _ = p`
  fails ("motive is not type correct"); `convert this; exact h.symm` works.
- `List.TFAE.out` is 1-indexed in this mathlib.
- `Scheme.Hom.stalkMap f x` and `f.toLRSHom.stalkMap x` are defeq but instances found for one
  spelling of a quotient ring are not found for the other: give the `RingEquiv` its type
  explicitly.
- With Stacks imported, `Localization.AtPrime q` of a localization already has an `R`-algebra
  structure and scalar tower (mathlib's `LocalizationLocalization`); do not add another.

## What is left, and what I would try

- XII.3.1 (v), (vi) in SGA's form: needs EGA IV 12.1.6 for non-proper `f` (or 0579 +
  Jacobson for (vi), quasi-compact `f`; module
  `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus`, not built) and the
  identification of `𝒪_{X,x}/𝔪_{f(x)}𝒪_{X,x}` with the local ring of the fibre
  (`StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FibreLocalRing.lean` has the affine
  case). See `notes/topics/hard-parts.md` §8.
- XII.3.1 (iii) with "étale" as local isomorphism: the stalk map of `f^an` at a point where `f`
  is étale is a comparison homomorphism (`etale_iff_forall_analyticMap`), hence injective with
  bijective completion; surjectivity is missing (see hard-parts §8 for two routes). Not cheap.
- Global forms of XII.2.1 (ii), (iii), (v) (Cohen–Macaulay, `(Sₙ)`, `(Rₙ)` for `X` versus
  `X^an`): the generic lemma applies once "`P` local ring ⇒ `P` for its localizations at primes"
  is available in the spelling used (`Module.IsMaximalCohenMacaulay R R`; for `HasPropertyRk`,
  `HasSerreCondition` it is `IsNormalRing.isLocalization`-style bookkeeping).
- Coordinator: `docs/formalization.md` (XII "Partial", "Not formalized", the Statements table row
  for `Points.ClosureComparisonStatement`) and `lean/SGA/Foundations/README.md` (XII.3.1 entry)
  need the new results; the barrel `SGA/SGA1/ExposeXII.lean` needs the five new modules.
