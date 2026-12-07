/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.Points
import SGA.SGA1.ExposeXII.FiniteLimits
import SGA.SGA1.ExposeXII.SimpleRoot
import SGA.SGA1.ExposeXII.Etale
import SGA.SGA1.ExposeXII.Comparison
import SGA.SGA1.ExposeXII.JacobsonConstructible
import SGA.SGA1.ExposeXII.ProperMapLocal
import SGA.SGA1.ExposeXII.SchemePoints
import SGA.SGA1.ExposeXII.SchemeLimits
import SGA.SGA1.ExposeXII.Separated
import SGA.SGA1.ExposeXII.Analytic
import SGA.SGA1.ExposeXII.RiemannExistence
import SGA.SGA1.ExposeXII.Smooth
import SGA.SGA1.ExposeXII.FundamentalGroup
import SGA.SGA1.ExposeXII.ProjectiveSpace
import SGA.SGA1.ExposeXII.Proper
import SGA.SGA1.ExposeXII.HenselianQuotient
import SGA.SGA1.ExposeXII.AnalyticAffine
import SGA.SGA1.ExposeXII.LocalRings
import SGA.SGA1.ExposeXII.ReducedComparison
import SGA.SGA1.ExposeXII.Nullstellensatz
import SGA.SGA1.ExposeXII.ClosureComparison
import SGA.SGA1.ExposeXII.EntirePolynomial
import SGA.SGA1.ExposeXII.PolynomialLines
import SGA.SGA1.ExposeXII.RootFunctions
import SGA.SGA1.ExposeXII.RootLocus
import SGA.SGA1.ExposeXII.PrimitiveElement
import SGA.SGA1.ExposeXII.Connected
import SGA.SGA1.ExposeXII.AnalyticGluing
import SGA.SGA1.ExposeXII.AnalyticGluingMap
import SGA.SGA1.ExposeXII.AnalyticGluingPoints
import SGA.SGA1.ExposeXII.AnalyticGluingReduced
import SGA.SGA1.ExposeXII.BranchedCover
import SGA.SGA1.ExposeXII.FundamentalGroupQuotient
import SGA.SGA1.ExposeXII.GAGA
import SGA.SGA1.ExposeXII.GAGACompactRiemannSurface
import SGA.SGA1.ExposeXII.GAGAFiberSeparating
import SGA.SGA1.ExposeXII.LocalTopology
import SGA.SGA1.ExposeXII.LocalTopologyCones
import SGA.SGA1.ExposeXII.LocalTopologyCurves
import SGA.SGA1.ExposeXII.LocalTopologyLPC
import SGA.SGA1.ExposeXII.LocalTopologySLSC
import SGA.SGA1.ExposeXII.MorphismComparison
import SGA.SGA1.ExposeXII.MorphismComparisonGlobal
import SGA.SGA1.ExposeXII.MorphismComparisonIso
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion
import SGA.SGA1.ExposeXII.MorphismComparisonPoints
import SGA.SGA1.ExposeXII.MorphismComparisonScheme
import SGA.SGA1.ExposeXII.MorphismComparisonSmooth
import SGA.SGA1.ExposeXII.RiemannCurves
import SGA.SGA1.ExposeXII.RiemannCurvesCompactification
import SGA.SGA1.ExposeXII.RiemannCurvesPuncturedPlane
import SGA.SGA1.ExposeXII.RiemannCurvesPuncturedPlaneExistence
import SGA.SGA1.ExposeXII.RiemannCurvesPuncturedPlaneGroup
import SGA.SGA1.ExposeXII.RiemannCurvesSeparable
import SGA.SGA1.ExposeXII.RiemannCurvesSymmetric
import SGA.SGA1.ExposeXII.RiemannFull
import SGA.SGA1.ExposeXII.RiemannKummer
import SGA.SGA1.ExposeXII.RiemannLocal
import SGA.SGA1.ExposeXII.RiemannLocalAffine
import SGA.SGA1.ExposeXII.RiemannLocalChart
import SGA.SGA1.ExposeXII.RiemannReduction
import SGA.SGA1.ExposeXII.RiemannReductionFiniteEtale
import SGA.SGA1.ExposeXII.RiemannReductionUniverse
import SGA.SGA1.ExposeXII.RiemannSimplyConnected
import SGA.SGA1.ExposeXII.StatementCorollaries

import SGA.SGA1.ExposeXII.GAGAModules
import SGA.SGA1.ExposeXII.GAGAProjective
import SGA.SGA1.ExposeXII.GAGAProjectiveSpace
import SGA.SGA1.ExposeXII.RiemannCurvesExistence
import SGA.SGA1.ExposeXII.RiemannExtension
import SGA.SGA1.ExposeXII.RiemannExtensionAlgebra
import SGA.SGA1.ExposeXII.RiemannExtensionClosure
import SGA.SGA1.ExposeXII.RiemannExtensionCriterion
import SGA.SGA1.ExposeXII.RiemannExtensionLocal
import SGA.SGA1.ExposeXII.RiemannExtensionTopology
import SGA.SGA1.ExposeXII.RiemannHigher
import SGA.SGA1.ExposeXII.RiemannHigherAssembly
import SGA.SGA1.ExposeXII.RiemannHigherBase
import SGA.SGA1.ExposeXII.RiemannHigherDescent
import SGA.SGA1.ExposeXII.RiemannHigherDescentAffine
import SGA.SGA1.ExposeXII.RiemannHigherFibrePresentation
import SGA.SGA1.ExposeXII.RiemannHigherFibrewise
import SGA.SGA1.ExposeXII.RiemannHigherFrames
import SGA.SGA1.ExposeXII.RiemannHigherGeneric
import SGA.SGA1.ExposeXII.RiemannHigherGenericEtale
import SGA.SGA1.ExposeXII.RiemannHigherIsotopy
import SGA.SGA1.ExposeXII.RiemannHigherLine
import SGA.SGA1.ExposeXII.RiemannHigherParameter
import SGA.SGA1.ExposeXII.RiemannHigherPointedChart
import SGA.SGA1.ExposeXII.RiemannHigherPolyFamily
import SGA.SGA1.ExposeXII.RiemannHigherPolyPoints
import SGA.SGA1.ExposeXII.RiemannHigherPresentation
import SGA.SGA1.ExposeXII.RiemannHigherProductCovering
import SGA.SGA1.ExposeXII.RiemannHigherQuasiSection
import SGA.SGA1.ExposeXII.RiemannHigherRigidity
import SGA.SGA1.ExposeXII.RiemannHigherRootSpace
import SGA.SGA1.ExposeXII.RiemannHigherSmooth
import SGA.SGA1.ExposeXII.RiemannHigherTransport
import SGA.SGA1.ExposeXII.RiemannReductionNoether
import SGA.SGA1.ExposeXII.RiemannReductionProduct
import SGA.SGA1.ExposeXII.LocalRingsExcellent
import SGA.SGA1.ExposeXII.LocalRingsSerre
import SGA.SGA1.ExposeXII.LocalRingsScheme
import SGA.SGA1.ExposeXII.ClosureComparisonUniverse
import SGA.SGA1.ExposeXII.MorphismComparisonFibres
import SGA.SGA1.ExposeXII.GAGAAffineSpace
import SGA.SGA1.ExposeXII.GAGAAffineSpaceChart
import SGA.SGA1.ExposeXII.GAGAAffineSpaceCohomology
import SGA.SGA1.ExposeXII.GAGAAffineSpaceModel
import SGA.SGA1.ExposeXII.GAGAClosedImmersion
import SGA.SGA1.ExposeXII.GAGAClosedImmersionStalk
import SGA.SGA1.ExposeXII.GAGAHom
import SGA.SGA1.ExposeXII.GAGAHomProjective
import SGA.SGA1.ExposeXII.GAGAProjectiveChart
import SGA.SGA1.ExposeXII.GAGAProjectiveChartAlgebra
import SGA.SGA1.ExposeXII.GAGAProjectiveChartData
import SGA.SGA1.ExposeXII.GAGAProjectiveChartSections
import SGA.SGA1.ExposeXII.GAGAProjectiveSpaceProof
import SGA.SGA1.ExposeXII.GAGAProjectiveTwist
import SGA.SGA1.ExposeXII.GAGARegularAffine
import SGA.SGA1.ExposeXII.GAGASerre
import SGA.SGA1.ExposeXII.GAGAValues
import SGA.SGA1.ExposeXII.GAGACartanSerre
import SGA.SGA1.ExposeXII.GAGACoherence
import SGA.SGA1.ExposeXII.GAGAEssSurj
import SGA.SGA1.ExposeXII.GAGALinear
import SGA.SGA1.ExposeXII.GAGALinearPoints
import SGA.SGA1.ExposeXII.GAGASerreStepTransfer
import SGA.SGA1.ExposeXII.GAGASerreStep
import SGA.SGA1.ExposeXII.GAGASerreQuotient
import SGA.SGA1.ExposeXII.GAGASerreEssSurj
import SGA.SGA1.ExposeXII.CoveringAlgebra
import SGA.SGA1.ExposeXII.CoveringAnalyticSpace
import SGA.SGA1.ExposeXII.GAGAValuesContinuous
import SGA.SGA1.ExposeXII.GAGACoveringAlgebra
import SGA.SGA1.ExposeXII.GAGACoveringStalk
import SGA.SGA1.ExposeXII.RiemannProjective
import SGA.SGA1.ExposeXII.EtaleLocalIsomorphism
import SGA.SGA1.ExposeXII.GAGAFiniteEtale
import SGA.SGA1.ExposeXII.AnalyticFaithful
import SGA.SGA1.ExposeXII.FiniteAnalyticHomExt
import SGA.SGA1.ExposeXII.AnalyticFiniteFiber
import SGA.SGA1.ExposeXII.AnalyticFiniteDirectImage
import SGA.SGA1.ExposeXII.GAGAFinite
import SGA.SGA1.ExposeXII.GAGADirectImageAlgebra
import SGA.SGA1.ExposeXII.GAGAFiniteEssSurj
import SGA.SGA1.ExposeXII.GAGAFiniteEquivalence
import SGA.SGA1.ExposeXII.GAGAProperBoxes
import SGA.SGA1.ExposeXII.GAGAProperFiniteness
import SGA.SGA1.ExposeXII.GAGAProperModules
import SGA.SGA1.ExposeXII.GAGAProperPair
import SGA.SGA1.ExposeXII.GAGAProperPairProperties
import SGA.SGA1.ExposeXII.GAGAProper
import SGA.SGA1.ExposeXII.GAGAProperFinite
import SGA.SGA1.ExposeXII.GAGAProperAlgebraic
import SGA.SGA1.ExposeXII.GAGAProperClosed
import SGA.SGA1.ExposeXII.GAGAProperLocalLift
import SGA.SGA1.ExposeXII.GAGAProperAct
import SGA.SGA1.ExposeXII.GAGAProperTorsion
import SGA.SGA1.ExposeXII.GAGAProperPoles
import SGA.SGA1.ExposeXII.GAGAProperPencil
import SGA.SGA1.ExposeXII.GAGAProperPairs
import SGA.SGA1.ExposeXII.GAGAProperStep
import SGA.SGA1.ExposeXII.GAGAProperStepLift
import SGA.SGA1.ExposeXII.GAGAProperGood
import SGA.SGA1.ExposeXII.GAGAProperBad
import SGA.SGA1.ExposeXII.GAGAProperBoxCover
import SGA.SGA1.ExposeXII.GAGAProperFiniteSupport
import SGA.SGA1.ExposeXII.GAGAProperPoints
import SGA.SGA1.ExposeXII.GAGAProperExtension
import SGA.SGA1.ExposeXII.GAGAProperEssSurj
import SGA.SGA1.ExposeXII.GAGAProperFiniteEquivalence
import SGA.SGA1.ExposeXII.MorphismExt
import SGA.SGA1.ExposeXII.GAGAMorphismLocal
import SGA.SGA1.ExposeXII.GAGAMorphism
import SGA.SGA1.ExposeXII.RiemannHigherFibreDatum
import SGA.SGA1.ExposeXII.RiemannHigherDominant
import SGA.SGA1.ExposeXII.RiemannHigherGenericDescent
import SGA.SGA1.ExposeXII.RiemannHigherPresCovering
import SGA.SGA1.ExposeXII.RiemannHigherPresFrames
import SGA.SGA1.ExposeXII.RiemannHigherInduction
import SGA.SGA1.ExposeXII.RiemannHigherUnibranch
import SGA.SGA1.ExposeXII.RiemannHigherNormal
import SGA.SGA1.ExposeXII.NormalAnalyticGerm
import SGA.SGA1.ExposeXII.NormalPointCount
import SGA.SGA1.ExposeXII.RiemannAnalytic
import SGA.SGA1.ExposeXII.ProperConverse
import SGA.SGA1.ExposeXII.FiniteConverse
import SGA.SGA1.ExposeXII.InjectiveConverse
import SGA.SGA1.ExposeXII.RiemannExistenceMap
import SGA.SGA1.ExposeXII.LocalRingsGlobal
import SGA.SGA1.ExposeXII.MonomorphismComparison
import SGA.SGA1.ExposeXII.MorphismComparisonReduced
import SGA.SGA1.ExposeXII.MorphismComparisonNormal
import SGA.SGA1.ExposeXII.AnalyticUniversal
import SGA.SGA1.ExposeXII.AnalyticUniversalComparison
import SGA.SGA1.ExposeXII.RelativeComparisonFinite
import SGA.SGA1.ExposeXII.RelativeComparison
import SGA.SGA1.ExposeXII.HigherDirectImages
import SGA.SGA1.ExposeXII.RelativeComparisonBasic
import SGA.SGA1.ExposeXII.RelativeComparisonChangeBase
import SGA.SGA1.ExposeXII.RelativeComparisonDevissage
import SGA.SGA1.ExposeXII.RelativeCharts
import SGA.SGA1.ExposeXII.RelativeChartsVanishing
import SGA.SGA1.ExposeXII.RelativeProjectiveSpace
import SGA.SGA1.ExposeXII.RelativeBoxes
import SGA.SGA1.ExposeXII.RelativeProjectiveVanishing
import SGA.SGA1.ExposeXII.RelativeProjectiveComparison
import SGA.SGA1.ExposeXII.RelativeComparisonProjective
import SGA.SGA1.ExposeXII.OpenImmersionBaseChange
import SGA.SGA1.ExposeXII.RelativeComparisonLocal
import SGA.SGA1.ExposeXII.HigherDirectImagesLocal
import SGA.SGA1.ExposeXII.RelativeComparisonProper
import SGA.SGA1.ExposeXII.RelativeComparisonNatural
import SGA.SGA1.ExposeXII.DerivedSquareLocal
import SGA.SGA1.ExposeXII.RelativeComparisonGeneral
import SGA.SGA1.ExposeXII.MorphismComparisonImmersion
import SGA.SGA1.ExposeXII.AnalyticModulesAnyScheme
import SGA.SGA1.ExposeXII.MorphismComparisonAnyScheme
import SGA.SGA1.ExposeXII.RelativeComparisonNaturalAny
import SGA.SGA1.ExposeXII.RelativeComparisonLeray
import SGA.SGA1.ExposeXII.NormalConnectedComplement
import SGA.SGA1.ExposeXII.NormalCoveringsFullyFaithful
import SGA.SGA1.ExposeXII.GrauertRemmert
import SGA.SGA1.ExposeXII.SinCovering
import SGA.SGA1.ExposeXII.SinCoveringNoExtension
import SGA.SGA1.ExposeXII.GrauertRemmertAlgebraic
import SGA.SGA1.ExposeXII.NormalExtensionGluing
import SGA.SGA1.ExposeXII.NormalExtensionLocal
import SGA.SGA1.ExposeXII.NormalExtensionLarger
import SGA.SGA1.ExposeXII.NormalExtensionRestrict
import SGA.SGA1.ExposeXII.GrauertRemmertAlgebraicRamified
import SGA.SGA1.ExposeXII.AffineSpaceAnalytic
import SGA.SGA1.ExposeXII.GrauertRemmertNormalCrossings
import SGA.SGA1.ExposeXII.OpenChart
import SGA.SGA1.ExposeXII.GrauertRemmertCurves
import SGA.SGA1.ExposeXII.CoveringNullHomotopic
import SGA.SGA1.ExposeXII.GrauertRemmertCodimTwo
import SGA.SGA1.ExposeXII.GrauertRemmertReduction
import SGA.SGA1.ExposeXII.FibrewiseCovering
import SGA.SGA1.ExposeXII.IntegralSeparatingFunction
import SGA.SGA1.ExposeXII.SquarefreeFamily
import SGA.SGA1.ExposeXII.SheetSeparation
import SGA.SGA1.ExposeXII.SheetPolynomial
import SGA.SGA1.ExposeXII.SheetPolynomialFamily
import SGA.SGA1.ExposeXII.IsolatedPoint
import SGA.SGA1.ExposeXII.LocalParameters
import SGA.SGA1.ExposeXII.FiniteMapSheets
import SGA.SGA1.ExposeXII.LocalParametrizationGerm
import SGA.SGA1.ExposeXII.LocalParametrizationProof
import SGA.SGA1.ExposeXII.IdealSpreading
import SGA.SGA1.ExposeXII.RadicalSpreading
import SGA.SGA1.ExposeXII.NormalLocusOpen
import SGA.SGA1.ExposeXII.PolynomialApproximation
import SGA.SGA1.ExposeXII.FiniteModel
import SGA.SGA1.ExposeXII.GermLift
import SGA.SGA1.ExposeXII.NormalizationModel
import SGA.SGA1.ExposeXII.NormalizationProof
import SGA.SGA1.ExposeXII.NormalizationTheorem
import SGA.SGA1.ExposeXII.HypersurfaceCoordinates
import SGA.SGA1.ExposeXII.GrauertRemmertComparison
import SGA.SGA1.ExposeXII.GrauertRemmertProof
import SGA.SGA1.ExposeXII.HolomorphicRootSets
import SGA.SGA1.ExposeXII.CoveringBoxes
import SGA.SGA1.ExposeXII.EtaleOffHypersurface
import SGA.SGA1.ExposeXII.BranchLocusRigid
import SGA.SGA1.ExposeXII.HypersurfaceDirection
import SGA.SGA1.ExposeXII.BranchLocusHypersurface
import SGA.SGA1.ExposeXII.BranchLocusCodimTwo
import SGA.SGA1.ExposeXII.CodimensionTwoGerms
import SGA.SGA1.ExposeXII.GrauertRemmertRamified
import SGA.SGA1.ExposeXII.MorphismComparisonExamples
import SGA.SGA1.ExposeXII.RiemannAnalyticAnyScheme
import SGA.SGA1.ExposeXII.IrreducibleAnalytic
/-!
# SGA 1, Exposé XII — Algebraic geometry and analytic geometry

English translation: `translation/SGA1/ExposeXII/` (repo root).
This module is the barrel for the Lean formalization of the exposé.

Mathlib has no complex analytic spaces. Over any topological field `K` (for XII, `K = ℂ`) we
build the space `X(K)` of a `K`-scheme and, for `K` complete normed, the reduced analytic space
`(X^an)_red`; for affine `X` the (non-reduced) analytic space `X^an` of
`SGA.Foundations.Analytic` is related to it, and for separated `X` over `ℂ` the non-reduced `X^an`
is glued from the affine charts:

* §1 (`Points`, `FiniteLimits`, `SchemePoints`, `SchemeLimits`, `Analytic`, `AnalyticAffine`,
  `ReducedComparison`): the topology on `X(K)`, first for affine `X` (independent of the
  presentation), then glued from affine charts; functoriality, open and closed immersions, affine
  spaces and fibre products; the sheaf of analytic functions, the locally ringed space
  `analytification K X`, the canonical morphism `φ : X^an → X` and the functor `f ↦ f^an`
  (XII.1.1, XII.1.2, reduced versions); for affine `X`, the non-reduced `X^an` with underlying
  space `X(K)`, independent of the presentation, functorial, with its universal property, and the
  comparison morphism `(X^an)_red → X^an`;
* §1 for separated `X` (`AnalyticGluing`, `AnalyticGluingMap`, `AnalyticGluingPoints`,
  `AnalyticGluingReduced`): `X^an` glued from the `U^an`, `U` affine, the canonical morphism
  `φ : X^an → X` (XII.1.1: a comparison morphism, injective, with image the closed points), the
  morphism `f^an` and its functoriality (XII.1.2), the homeomorphism `X^an ≃ₜ X(ℂ)` compatible
  with `f^an` (`AnalyticGluing.pointsHomeomorph`), and, for affine `X`, `(X^an)_red` as the
  reduction of `X^an`. SGA's universal property of `X^an` is proved here only for affine `X` (for all `X` see `AnalyticUniversal`), tested
  on local models, and the uniqueness of `f^an` is not proved;
* §§2–3 (`Comparison`, `SchemePoints`, `Separated`, `Etale`, `SimpleRoot`,
  `JacobsonConstructible`, `ProperMapLocal`, `Smooth`, `IndexedProjectiveSpace`, `Proper`,
  `AnalyticAffine`, `HenselianQuotient`, `LocalRings`, `Nullstellensatz`, `ClosureComparison`,
  `Connected` with `RootLocus`, `PrimitiveElement`, `EntirePolynomial`, `PolynomialLines`,
  `RootFunctions`): the comparison statements that concern points and topology: surjectivity,
  injectivity, discreteness and dimension `0`, separatedness and Hausdorffness, immersions and
  embeddings; étale morphisms give local homeomorphisms (implicit function theorem), smooth
  schemes give spaces locally homeomorphic to `Kⁿ`, finite morphisms proper maps with finite
  fibres, finite étale morphisms finite coverings, proper morphisms proper maps (compactness of
  `ℙⁿ(K)` and Chow's lemma); the local rings of `X^an` (affine `X`): noetherian henselian with
  residue field `K`, the same jets and completions as those of `X`, the same dimension, regular
  together, normality and reducedness descending (XII.2.1); XII.2.2 and XII.2.3 (Rückert's
  Nullstellensatz; XII.2.2 is `SchemePoints.closureComparison`, and for affine `X`
  `Points.closureComparisonStatement_zero`, `A : Type`, and `Points.closureComparisonStatement`,
  every universe, in `ClosureComparisonUniverse`), XII.2.4 (connectedness, via Noether
  normalization, removable singularities and Liouville, without GAGA) and XII.2.6 (`π₀`);
* XII.2.1 with the Stacks library (`LocalRingsExcellent`, `LocalRingsSerre`, `LocalRingsScheme`):
  `𝒪_{X,φ(x)}` is excellent, so (ii)–(vii) (Cohen–Macaulay, `(Sₙ)`, regular, `(Rₙ)`, normal,
  reduced) hold for `𝒪_{X,φ(x)}` iff for `𝒪_{X^an,x}`, for affine and for separated `X`; for `X`
  separated, (iv), (vi), (vii), (viii) for `X` and `X^an` as a whole, the properties of `X^an`
  being stated on its local rings (`AnalyticGluing.isNormal_iff_forall_stalk_analyticSpace`, …);
* §3 for `f^an` (`MorphismComparison`, `MorphismComparisonScheme`, `MorphismComparisonGlobal`,
  `MorphismComparisonSmooth`, `MorphismComparisonPoints`, `MorphismComparisonIso`,
  `MorphismComparisonOpenImmersion`, `MorphismComparisonFibres`), for `X`, `Y` separated:
  XII.3.1 (i), (ii) (flat, unramified), (iii) (étale, with "`f^an` étale" read as flat and
  unramified at every point, not shown to be a local isomorphism;
  `AnalyticGluing.etale_iff_forall_analyticMap`) and (iv) (smooth, with "`f^an` smooth" read as
  flat with regular fibres), also for affine `X`, `Y`; (v), (vi) for the local rings of the
  fibres only (`AnalyticGluing.flat_and_forall_isReduced_fibre_iff_forall_analyticMap`,
  `AnalyticGluing.flat_and_forall_isIntegrallyClosed_fibre_iff_forall_analyticMap`);
  XII.3.1 (ix) and (xi), the converse implications for `f` quasi-compact
  (`isIso_iff_isIso_analyticMap`, `isOpenImmersion_iff_isOpenImmersion_analyticMap`); the direct
  implications of XII.3.1 (vii) and of XII.3.2 (v) (topological part) and (vi) (`f^an` proper
  with finite fibres, `AnalyticGluing.isFiniteMap_analyticMap`); XII.3.2 (i), (ii) for `f`
  quasi-compact, i.e. of finite type as in SGA (`surjective_analyticMap_iff`,
  `denseRange_analyticMap_iff`);
* §4 (`GAGA`): XII.4.3–XII.4.6 as statements on the glued `X^an`, with `F^an` the pullback along
  `φ` (`CohomologyComparisonStatement`, `CoherentEquivalenceStatement`,
  `AnalyticFullyFaithfulStatement`, `FiniteAnalyticEquivalenceStatement`);
* §5, XII.5.2 (`RiemannExistence`, `FundamentalGroup`, `FundamentalGroupQuotient`,
  `LocalTopology`, `LocalTopologyLPC`, `LocalTopologySLSC`, `LocalTopologyCurves`,
  `LocalTopologyCones`, `BranchedCover`, `StatementCorollaries`): the functor `Ψ : Y ↦ Y(ℂ)` of
  XII.5.1 on points, for schemes and for algebras, its compatibility with the fibre functors of
  V.7, and the Riemann existence theorem XII.5.1 as a statement; without XII.5.1, the surjection
  `π̂₁(X(ℂ), x) ↠ π₁(X, x)` (`surjective_autWhiskerLeft_schemePointsFunctor`); `X(ℂ)` is locally
  path-connected and semilocally simply connected for every `X` (`locallyPathConnectedStatement`,
  `semilocallySimplyConnectedStatement`; branched coverings and semialgebraic geometry, no
  triangulation), hence the topological input `CoveringFundamentalGroupStatement`
  (`coveringFundamentalGroupStatement`), so XII.5.2 follows from XII.5.1 alone, with the
  isomorphism stated as `Nonempty` (`schemeFundamentalGroupComparison_of_riemannExistence`; affine
  form `fundamentalGroupComparison_of_riemannExistence`); strong local contractibility of `X(ℂ)`
  for smooth `X`, in dimension `≤ 1` and at the vertex of a quasi-homogeneous cone;
* §5, XII.5.1 (`RiemannFull`, `RiemannLocal`, `RiemannLocalAffine`, `RiemannLocalChart`,
  `RiemannReduction`, `RiemannReductionUniverse`, `RiemannReductionFiniteEtale`,
  `RiemannSimplyConnected`, `RiemannKummer`, `RiemannCurves`, `RiemannCurvesSymmetric`,
  `RiemannCurvesPuncturedPlane`, `RiemannCurvesSeparable`, `RiemannCurvesPuncturedPlaneExistence`,
  `RiemannCurvesPuncturedPlaneGroup`, `RiemannCurvesCompactification`, `GAGACompactRiemannSurface`,
  `GAGAFiberSeparating`): `Ψ` is fully faithful (step 1) of SGA's proof; for `X : Scheme.{0}`,
  `schemePointsFunctorFullyFaithful`); the scheme and affine forms of XII.5.1 are equivalent
  (`schemeRiemannExistence_iff`), the affine form does not depend on the universe
  (`riemannExistence_iff_zero`) and passes to finite étale coverings
  (`isEquivalence_pointsFunctor_of_finiteEtale`), and for connected `X` XII.5.1 is equivalent to
  the injectivity of `π̂₁(X(ℂ), x) ↠ π₁(X, x)`; XII.5.1 holds when `X(ℂ)` is simply connected
  (`isEquivalence_schemePointsFunctor_of_simplyConnectedSpace`, e.g. `𝔸ⁿ_ℂ`), for `𝔾_{m,ℂ}`
  (`riemannExistence_laurentPolynomial`), and for `ℂ` minus a finite set and its finite étale
  coverings (`PuncturedPlane.riemannExistence_coordRing`,
  `PuncturedPlane.riemannExistence_finiteEtale`).
  The last case goes by this project's route, not SGA's: on a compact Riemann surface every point
  is the only pole of a meromorphic function (`compactRiemannSurfaceMeromorphic`), and a finite
  covering of `ℂ ∖ S` is an open subset of a compact Riemann surface
  (`puncturedPlaneCompactification`); hence separating functions on such coverings
  (`fiberSeparatingFunction`, `separatingFunctionStatement`). As a consequence the étale `π₁` of
  `ℙ¹_ℂ` minus `n + 1` points is isomorphic to the profinite completion of a free group on `n`
  generators
  (`PuncturedPlane.etaleFundamentalGroup_mulEquiv_completion_freeGroup`; an abstract isomorphism,
  the generators are not identified with loops or inertia generators).

XII.5.1 in general is `schemeRiemannExistenceStatement` (`RiemannHigherNormal` and the
`RiemannHigher*` files it imports), for `X` locally of finite type over `ℂ`, with topological coverings of
`X(ℂ)`; with `X^an` for separated `X` it is `AnalyticGluing.analyticRiemannExistence`
(`RiemannAnalytic`); XII.5.2 is `schemeFundamentalGroupComparisonStatement`. XII.4.5 is
`analyticFullyFaithfulStatement` (`GAGAMorphism`). XII.3.1 (vii) and XII.3.2 (iii), (v), (vi) are in
`ProperConverse`, `FiniteConverse` and `InjectiveConverse`.

XII.1.1 and XII.1.2 for every `X` are in `AnalyticUniversal`. XII.4.1 and XII.4.2 are in `RelativeComparison*` (the general
case is `RelativeComparisonGeneral`). XII.2.5 is in `NormalConnectedComplement`, XII.5.3 in `NormalCoveringsFullyFaithful`.

XII.5.4 is `grauertRemmertStatement` (`GrauertRemmertProof`).

XII.5.5 for ramified coverings is in `GrauertRemmertRamified`.

Open: strong local
contractibility of `X(ℂ)` for singular `X` of dimension `≥ 2` (`LocallyContractibleStatement`, not
needed for XII.5.2). `notes/topics/sga1-open-items.md` has the current list.

GAGA (§4) for `X` H-projective, by Serre's route (`GAGASerre` and the `GAGA*` files it imports;
`SGA.Foundations.Analytic.CechLaurent*`, `ModulesBaseChange*`, `ModulesHomAnalytification*`):
XII.4.3 (`projectiveCohomologyComparisonStatement`), from `𝒪(d)` on `ℙⁿ`
(`projectiveSpaceTwistComparisonStatement`) and the acyclicity of `F^an` on the standard charts
(`projectiveSpaceAnalyticLerayStatement`); the full faithfulness in XII.4.4
(`bijective_analytification_map_of_isHProjective`); `F^an` of finite presentation for separated
`X` (`AnalyticGluing.isFinitePresentation_analytification`, `GAGAHom`); XII.4.4 in full for
H-projective `X` (`projectiveCoherentEquivalenceStatement`, `GAGASerreEssSurj`), with the
Cartan–Serre finiteness theorem in degree 1 (`SGA.Foundations.Analytic.CartanSerreOne`). For
every proper `X`: XII.4.3 (`cohomologyComparisonStatement`, `GAGAProper`), XII.4.4
(`coherentEquivalenceStatement`, `GAGAProperEssSurj`) and XII.4.6
(`finiteAnalyticEquivalenceStatement`, `GAGAProperFiniteEquivalence`), the last with Grauert's finite
mapping theorem for the structure sheaf (`SGA.Foundations.Analytic.FiniteMapGrauert`).
-/
