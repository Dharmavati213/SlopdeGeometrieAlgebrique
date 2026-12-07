/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.Unramified
import SGA.SGA1.ExposeIX.EtaleMorphismDescent
import SGA.SGA1.ExposeIX.NilImmersion
import SGA.SGA1.ExposeIX.CompleteLocal
import SGA.SGA1.ExposeIX.Submersive
import SGA.SGA1.ExposeIX.SubmersiveCompleteLocal
import SGA.SGA1.ExposeIX.FlatBaseChange
import SGA.SGA1.ExposeIX.EffectiveGluing
import SGA.SGA1.ExposeIX.EffectiveNearPoint
import SGA.SGA1.ExposeIX.CompletedLocalRings
import SGA.SGA1.ExposeIX.EtaleEffectiveDescent
import SGA.SGA1.ExposeIX.QuasiAffineDescent
import SGA.SGA1.ExposeIX.FiniteEffectiveDescent
import SGA.SGA1.ExposeIX.StrictlyLocalDescent
import SGA.SGA1.ExposeIX.HenselianFiniteDescent
import SGA.SGA1.ExposeIX.QuasiFiniteDescent
import SGA.SGA1.ExposeIX.UniversallyOpenDescent
import SGA.SGA1.ExposeIX.TopologicalInvariance
import SGA.SGA1.ExposeIX.ConnectedFibres
import SGA.SGA1.ExposeIX.FiniteEtaleDescentDiagram
import SGA.SGA1.ExposeIX.GaloisFunctors
import SGA.SGA1.ExposeIX.FundamentalGroupDescent
import SGA.SGA1.ExposeIX.ExactSequence
import SGA.SGA1.ExposeIX.FiniteEtaleLimit
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibre
import SGA.SGA1.ExposeIX.ProperEffectiveDescent
import SGA.SGA1.ExposeIX.ExactSequenceCompleteLocal
import SGA.SGA1.ExposeIX.FiniteEtaleEffectiveDescent
import SGA.SGA1.ExposeIX.ProperDescentRigidity
import SGA.SGA1.ExposeIX.ProperDescentLocal
import SGA.SGA1.ExposeIX.ProperDescentGeometricFibres
import SGA.SGA1.ExposeIX.ProperDescentLimit
import SGA.SGA1.ExposeIX.DescentFiniteGeneration
import SGA.SGA1.ExposeIX.Pinching
import SGA.SGA1.ExposeIX.PinchingCurve
import SGA.SGA1.ExposeIX.PinchingCurveNormalization

import SGA.SGA1.ExposeIX.EffectiveDescentGeneral
import SGA.SGA1.ExposeIX.ProperDescentGeneral
import SGA.SGA1.ExposeIX.ProperDescentGeneralAct
import SGA.SGA1.ExposeIX.ProperDescentGeneralModel
import SGA.SGA1.ExposeIX.QuasiSection
import SGA.SGA1.ExposeIX.StrictlyLocalDescentGeneral
import SGA.SGA1.ExposeIX.SubmersiveValuative
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibreProper
import SGA.SGA1.ExposeIX.AffineLineBaseField
import SGA.SGA1.ExposeIX.SteinFactorizationCompleteLocal
import SGA.SGA1.ExposeIX.SteinFactorizationLocalIso
import SGA.SGA1.ExposeIX.GeometricallyTrivialLocus
import SGA.SGA1.ExposeIX.LocalProperDescentNecessity
import SGA.SGA1.ExposeIX.SteinFactorizationCompletion
import SGA.SGA1.ExposeIX.SteinFactorizationLocalIsoProof
import SGA.SGA1.ExposeIX.LocalProperDescentNoetherian
import SGA.SGA1.ExposeIX.LocalProperDescentModel
import SGA.SGA1.ExposeIX.LocalProperDescentLimit
import SGA.SGA1.ExposeIX.LocalProperDescentGeneral
import SGA.SGA1.ExposeIX.GaloisTypeGroup
import SGA.SGA1.ExposeIX.DescentGroup
import SGA.SGA1.ExposeIX.DescentPresentation
import SGA.SGA1.ExposeIX.ComponentPoints
import SGA.SGA1.ExposeIX.DescentPresentationScheme
import SGA.SGA1.ExposeIX.DescentFinitePresentation
import SGA.SGA1.ExposeIX.DescentFinitePresentationScheme
import SGA.SGA1.ExposeIX.ConnectedFibresDescent
import SGA.SGA1.ExposeIX.GeometricallyTrivialConstructible
import SGA.SGA1.ExposeIX.NonProperDescentCounterexample
import SGA.SGA1.ExposeIX.FundamentalGroupMap
import SGA.SGA1.ExposeIX.PinchingGroup
import SGA.SGA1.ExposeIX.PinchingAbstract
import SGA.SGA1.ExposeIX.PinchingPoints
import SGA.SGA1.ExposeIX.PinchingData
import SGA.SGA1.ExposeIX.PinchingPaths
import SGA.SGA1.ExposeIX.PinchingPresentation
import SGA.SGA1.ExposeIX.PinchingRationalCurve
import SGA.SGA1.ExposeIX.PinchingStatement
import SGA.SGA1.ExposeIX.PinchingClosedCounterexample
import SGA.SGA1.ExposeIX.PinchingRationalCurvePoints
import SGA.SGA1.ExposeIX.PinchingRationalCurveBranches
import SGA.SGA1.ExposeIX.QuotientCoverings
import SGA.SGA1.ExposeIX.EquivariantCoveringLimits
import SGA.SGA1.ExposeIX.EquivariantCoveringGalois
import SGA.SGA1.ExposeIX.EquivariantFundamentalGroup
import SGA.SGA1.ExposeIX.EquivariantExactSequence
import SGA.SGA1.ExposeIX.QuotientFundamentalGroup
import SGA.SGA1.ExposeIX.InertiaSection
import SGA.SGA1.ExposeIX.FinitePresentationCharZero
import SGA.SGA1.ExposeIX.FinitePresentationUniverse
import SGA.SGA1.ExposeIX.TwistedDoubleCover
import SGA.SGA1.ExposeIX.TwistedCoverDomination
import SGA.SGA1.ExposeIX.NonQuasiSeparatedRing
import SGA.SGA1.ExposeIX.NonQuasiSeparatedCounterexample
import SGA.SGA1.ExposeIX.QuotientFewerRelations
import SGA.SGA1.ExposeIX.QuotientFixedPoint
import SGA.SGA1.ExposeIX.UniversallyOpenCounterexample
import SGA.SGA1.ExposeIX.SeparableDescent
import SGA.SGA1.ExposeIX.EtaleDefinition
import SGA.SGA1.ExposeIX.RadicialSection
import SGA.SGA1.ExposeIX.ExactSequenceQuasiCompact
import SGA.SGA1.ExposeIX.GenericSpecialization
import SGA.SGA1.ExposeIX.GeometricallyTrivialNonSeparated
import SGA.SGA1.ExposeIX.IntegralEffectiveDescent
/-!
# SGA 1, Exposé IX — Descent of étale morphisms. Application to the fundamental group

English translation: `translation/SGA1/ExposeIX/` (repo root).
This module is the barrel for the Lean formalization of the exposé.

* §1, étale morphisms and sections, nilpotent thickenings, complete local bases: `Unramified`,
  `EtaleMorphismDescent`, `NilImmersion`, `CompleteLocal`;
* §2, submersive and universally submersive morphisms: `Submersive`, `SubmersiveCompleteLocal`;
* §3, descent of morphisms of étale schemes: `EtaleMorphismDescent`;
* §4, effective descent of étale schemes: `FlatBaseChange`, `EffectiveGluing`,
  `EffectiveNearPoint`, `CompletedLocalRings`, `EtaleEffectiveDescent`, `QuasiAffineDescent`,
  `FiniteEffectiveDescent`, `QuasiFiniteDescent`, `TopologicalInvariance`; IX.4.6 in SGA's form:
  `StrictlyLocalDescentGeneral` (`isEffectiveIffStrictlyLocal`); IX.4.7 over an arbitrary base:
  `HenselianFiniteDescent`; IX.4.9 (`quasiSectionStatement`):
  `UniversallyOpenDescent`, `QuasiSection`;
* §5, translation into the language of the fundamental group: `ConnectedFibres`,
  `FiniteEtaleDescentDiagram`, `GaloisFunctors`, `FundamentalGroupDescent` (IX.5.6, which is
  IX.5.1 when `S'` and `S''` are connected, and IX.5.2 in that case in the abstract
  Galois-category form, `DescentDiagram.DiagonalPoint.exists_finite_topologicalClosure_eq_top`);
* IX.5.2 with `S'` and `S''` not necessarily connected, when `S` is noetherian and connected
  and `g` is proper and surjective, by a direct argument without the presentation
  IX.5.1 (`isTopologicallyFG_etaleFundamentalGroup_of_isProper_of_surjective`, and a form for a
  finite family of proper morphisms used in the reduction of X.2.9 to curves):
  `DescentFiniteGeneration`;
* a consequence of IX.5.4 (pinching), "`π₁(S')` is topologically finitely generated if `π₁(S)`
  is", under hypotheses that replace SGA's (`isTopologicallyFG_etaleFundamentalGroup_of_pinching`):
  `Pinching`; the replacement hypotheses are checked for a finite surjective morphism over an
  algebraically closed field which is an isomorphism off finitely many closed points
  (`PinchingCurve`) and for the normalization of a curve (`PinchingCurveNormalization`);
* §6, a fundamental exact sequence: `ExactSequence`, `FiniteEtaleLimit`,
  `ExactSequenceCompleteLocal` (IX.6.1, 6.7, 6.8, 6.11 over a complete local base);
* IX.4 in the form of IX.5 (IX.4.12, IX.5.6 for proper coverings, IX.6.8 (a)–(c), IX.6.9 over a
  locally noetherian base): `FiniteEtaleEffectiveDescent`;
* IX.6.7, IX.6.8 and IX.6.11 over a locally noetherian base: `ProperDescentRigidity`,
  `ProperDescentLocal`, `ProperDescentGeometricFibres`; IX.6.9 over an arbitrary base:
  `ProperDescentLimit`;
* IX.1.10 for every proper `X`, and more generally over any henselian local ring
  (`etaleCoveringsOfClosedFibreStatement`,
  `isEquivalence_pullback_closedFibre_of_henselianLocalRing`): `EtaleCoveringsClosedFibreProper`,
  from Stacks 0A48 in Axiom's Stacks library. The earlier proofs, with
  `SGA.Foundations.Cohomology` (the Grothendieck existence theorem): `EtaleCoveringsClosedFibre`,
  for `X` projective, and full faithfulness for `X` proper (for `X` integral and normal it is
  proved as X.2.1 in `SGA.SGA1.ExposeX.NormalCompleteLocalBase`);
* IX.4.12 over a locally noetherian base: `ProperEffectiveDescent`;
* the remark IX.6.3 (`π₁` of the affine line changes under an extension of algebraically closed
  fields of characteristic `p`): `AffineLineBaseField`, from Stacks 0A47;
* IX.6.6 over a complete noetherian local base, with the Stein factorization as mathlib's
  relative normalization (Stacks 03H0): `SteinFactorizationCompleteLocal`
  (`etale_fromNormalization_and_isIso_steinComparison_iff`, both directions for the whole closed
  fibre); `SteinFactorizationLocalIso`: IX.6.6 stated (`SteinFactorizationLocalIsoStatement`),
  its sufficiency over a complete local base at the points over the closed point
  (`exists_opens_isIso_steinComparisonOver_of_completeLocal`), IX.6.6 ⇒ the sufficiency in IX.6.5
  for `S` locally noetherian and `f_* 𝒪_X = 𝒪_S`
  (`exists_iso_pullback_of_steinFactorizationLocalIsoStatement`), and that sufficiency over a
  complete local base (`exists_iso_pullback_of_completeLocal`);
* the remark IX.6.12 for `X'` proper over `X`, `S` locally noetherian (the locus of geometrically
  trivial fibres is open, `isOpen_setOf_isGeometricallyTrivial`; over a noetherian base the
  closed points suffice in IX.6.7–IX.6.8 and IX.6.11): `GeometricallyTrivialLocus`;
* IX.6.6 (`steinFactorizationLocalIsoStatement`): `SteinFactorizationCompletion`,
  `SteinFactorizationLocalIsoProof`, by base change to `Spec 𝒪̂_{S,s}` (Stacks 03GY);
* IX.6.5 over an arbitrary base (`localProperDescentStatement`): `LocalProperDescentNecessity`,
  `LocalProperDescentNoetherian` (`S` locally noetherian), `LocalProperDescentModel`,
  `LocalProperDescentLimit` (a noetherian model by EGA IV 8), `LocalProperDescentGeneral`.

* IX.5.1–5.3 (`DescentPresentationScheme`, `DescentFinitePresentationScheme`), IX.5.6
  (`ConnectedFibresDescent`), IX.6.10 (`NonProperDescentCounterexample`), IX.6.12
  (`GeometricallyTrivialConstructible`);
* IX.5.4 is false as printed (`not_pinchingStatement`); it holds if `T` is closed and the residue
  fields at its points are separably closed
  (`pinchingStatementWith_isClosed_and_isSepClosed`); IX.5.5 for curves covered by `ℙ¹`
  (`PinchingRationalCurve`).

IX.5.7 is `isTopologicallyFP_etaleFundamentalGroup_universe`; IX.5.8 is in the `Quotient*` and `SymmetricPower*` files; IX.6.1 is
false for fibres that are not quasi-separated (`not_exactSequenceStatement`). What is still missing is listed in
`notes/topics/sga1-open-items.md`, with a table in `docs/formalization.md`.
-/
