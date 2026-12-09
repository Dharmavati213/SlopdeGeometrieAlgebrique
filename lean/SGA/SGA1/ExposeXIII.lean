/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.Stacks
import SGA.SGA1.ExposeXIII.EtaleBaseChange
import SGA.SGA1.ExposeXIII.EtaleRestriction
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves
import SGA.SGA1.ExposeXIII.CohomologicalProperness
import SGA.SGA1.ExposeXIII.ExactDiagrams
import SGA.SGA1.ExposeXIII.TameRamification
import SGA.SGA1.ExposeXIII.NormalCrossings
import SGA.SGA1.ExposeXIII.ProLQuotient
import SGA.SGA1.ExposeXIII.SchemeFundamentalGroup
import SGA.SGA1.ExposeXIII.HomotopySequence
import SGA.SGA1.ExposeXIII.ProperHomotopySequence
import SGA.SGA1.ExposeXIII.Coinvariants
import SGA.SGA1.ExposeXIII.ArtinSchreier
import SGA.SGA1.ExposeXIII.AffineLineFundamentalGroup
import SGA.SGA1.ExposeXIII.AffineLinePrimeToP
import SGA.SGA1.ExposeXIII.RegularLocalRing
import SGA.SGA1.ExposeXIII.RootAdjunction
import SGA.SGA1.ExposeXIII.KummerCoverings
import SGA.SGA1.ExposeXIII.AbhyankarBasic
import SGA.SGA1.ExposeXIII.AbhyankarSmooth
import SGA.SGA1.ExposeXIII.AbhyankarPurity
import SGA.SGA1.ExposeXIII.AbhyankarDescent
import SGA.SGA1.ExposeXIII.Abhyankar
import SGA.SGA1.ExposeXIII.DirectImageFiniteness
import SGA.SGA1.ExposeXIII.AbhyankarAffineLine
import SGA.SGA1.ExposeXIII.AbhyankarAffineLineExamples
import SGA.SGA1.ExposeXIII.AffineLinePGroups
import SGA.SGA1.ExposeXIII.CurveFundamentalGroup
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupPresentation
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupProjectiveLine
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupTame
import SGA.SGA1.ExposeXIII.Desingularization
import SGA.SGA1.ExposeXIII.DesingularizationCurves
import SGA.SGA1.ExposeXIII.DesingularizationCurvesStrong
import SGA.SGA1.ExposeXIII.KunnethCurve
import SGA.SGA1.ExposeXIII.KunnethCurveOpen
import SGA.SGA1.ExposeXIII.KunnethField
import SGA.SGA1.ExposeXIII.KunnethFiniteEtale
import SGA.SGA1.ExposeXIII.KunnethInvariance
import SGA.SGA1.ExposeXIII.KunnethMain
import SGA.SGA1.ExposeXIII.KunnethNormal
import SGA.SGA1.ExposeXIII.KunnethNormalProduct
import SGA.SGA1.ExposeXIII.KunnethSurjective
import SGA.SGA1.ExposeXIII.KunnethTower
import SGA.SGA1.ExposeXIII.LocalAcyclicity
import SGA.SGA1.ExposeXIII.LocalAcyclicityField
import SGA.SGA1.ExposeXIII.LocalAcyclicityFieldAspherical
import SGA.SGA1.ExposeXIII.LocalAcyclicityFieldStalks
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmoothBaseChange
import SGA.SGA1.ExposeXIII.MultiplicativeGroup
import SGA.SGA1.ExposeXIII.MultiplicativeGroupInertia
import SGA.SGA1.ExposeXIII.MultiplicativeGroupInertiaChart
import SGA.SGA1.ExposeXIII.MultiplicativeGroupInertiaKummer
import SGA.SGA1.ExposeXIII.ProLShortExact
import SGA.SGA1.ExposeXIII.ProperBaseChange
import SGA.SGA1.ExposeXIII.ProperBaseChangeClosure
import SGA.SGA1.ExposeXIII.ProperBaseChangeField
import SGA.SGA1.ExposeXIII.ProperBaseChangeHenselian
import SGA.SGA1.ExposeXIII.ProperBaseChangeNoetherian
import SGA.SGA1.ExposeXIII.ProperBaseChangeRepresentable
import SGA.SGA1.ExposeXIII.ProperSmoothTame
import SGA.SGA1.ExposeXIII.RelativeAbhyankar
import SGA.SGA1.ExposeXIII.SerrePKernel
import SGA.SGA1.ExposeXIII.SerrePKernelCounting
import SGA.SGA1.ExposeXIII.SerrePKernelFrobenius
import SGA.SGA1.ExposeXIII.SerrePKernelLift
import SGA.SGA1.ExposeXIII.SerrePKernelProper
import SGA.SGA1.ExposeXIII.SerrePKernelVector

import SGA.SGA1.ExposeXIII.AbhyankarAffineLineBaseChange
import SGA.SGA1.ExposeXIII.AbhyankarAffineLineBranch
import SGA.SGA1.ExposeXIII.AbhyankarAffineLineExpand
import SGA.SGA1.ExposeXIII.AbhyankarAffineLineNode
import SGA.SGA1.ExposeXIII.AbhyankarAffineLinePatching
import SGA.SGA1.ExposeXIII.AbhyankarAffineLineTame
import SGA.SGA1.ExposeXIII.AffineLinePGroupsArtinSchreier
import SGA.SGA1.ExposeXIII.AffineLinePGroupsNode
import SGA.SGA1.ExposeXIII.AffineLinePGroupsPrincipal
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupComparison
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupCompletion
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupComplex
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupInertia
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoop
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopAlgebra
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopBaseChange
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopEnds
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopGalois
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopInertia
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopOrbits
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopTopology
import SGA.SGA1.ExposeXIII.KunnethAbhyankar
import SGA.SGA1.ExposeXIII.KunnethCompactification
import SGA.SGA1.ExposeXIII.KunnethCurveExtension
import SGA.SGA1.ExposeXIII.KunnethCurveInvariance
import SGA.SGA1.ExposeXIII.KunnethCurveKummer
import SGA.SGA1.ExposeXIII.KunnethCurvePurity
import SGA.SGA1.ExposeXIII.KunnethProjectiveLine
import SGA.SGA1.ExposeXIII.ProperSmoothRegularCodimOne
import SGA.SGA1.ExposeXIII.ProperSmoothRegularField
import SGA.SGA1.ExposeXIII.ProperSmoothRegularGeneric
import SGA.SGA1.ExposeXIII.ProperSmoothRegularGroup
import SGA.SGA1.ExposeXIII.SemistableReductionAssembly
import SGA.SGA1.ExposeXIII.SemistableReductionFibre
import SGA.SGA1.ExposeXIII.SemistableReductionGood
import SGA.SGA1.ExposeXIII.SemistableReductionQuadratic
import SGA.SGA1.ExposeXIII.SemistableReductionRationalPoint
import SGA.SGA1.ExposeXIII.SemistableReductionSmooth
import SGA.SGA1.ExposeXIII.ProperBaseChangeFiniteEtale
import SGA.SGA1.ExposeXIII.IntegralBaseChange
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral
import SGA.SGA1.ExposeXIII.GaloisCoveringsTame
import SGA.SGA1.ExposeXIII.AffineLineScalarExtension
import SGA.SGA1.ExposeXIII.RelativeAbhyankarLocal
import SGA.SGA1.ExposeXIII.RelativeAbhyankarTame
import SGA.SGA1.ExposeXIII.RelativeAbhyankarField
import SGA.SGA1.ExposeXIII.RelativeAbhyankarFibre
import SGA.SGA1.ExposeXIII.RelativeAbhyankarPerfect
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZero
import SGA.SGA1.ExposeXIII.TameRamificationRadicial
import SGA.SGA1.ExposeXIII.RelativeAbhyankarRadicial
import SGA.SGA1.ExposeXIII.RelativeAbhyankarImperfect
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormal
import SGA.SGA1.ExposeXIII.TameRamificationIndEtale
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGeneric
import SGA.SGA1.ExposeXIII.RelativeAbhyankarReduced
import SGA.SGA1.ExposeXIII.RelativeAbhyankarEqualChar
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinates
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalLocal
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalBase
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth
import SGA.SGA1.ExposeXIII.TameRamificationAscent
import SGA.SGA1.ExposeXIII.AbhyankarMixedKummer
import SGA.SGA1.ExposeXIII.AbhyankarMixed
import SGA.SGA1.ExposeXIII.RelativeAbhyankarMixed
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalMixed
import SGA.SGA1.ExposeXIII.CohomologicalPropernessGroups
import SGA.SGA1.ExposeXIII.NormalCrossingsBaseChange
import SGA.SGA1.ExposeXIII.KummerConnectedFibres
import SGA.SGA1.ExposeXIII.KummerConnectedCoverings
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase
import SGA.SGA1.ExposeXIII.RelativeAbhyankarUnique
import SGA.SGA1.ExposeXIII.SectionsThroughPoints
import SGA.SGA1.ExposeXIII.SectionsClosedCover
import SGA.SGA1.ExposeXIII.SectionsGalois
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGluing
import SGA.SGA1.ExposeXIII.RelativeAbhyankarBranch
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZeroPoint
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModel
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelDescent
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinateChart
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelExists
import SGA.SGA1.ExposeXIII.RelativeAbhyankarBranchModel
import SGA.SGA1.ExposeXIII.RelativeAbhyankarAnyBase
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGenericCharZero
import SGA.SGA1.ExposeXIII.TameRamificationSeparable
import SGA.SGA1.ExposeXIII.TameAtLocalRing
import SGA.SGA1.ExposeXIII.TameGroundField
import SGA.SGA1.ExposeXIII.TameGroundFieldLocal
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelTame
import SGA.SGA1.ExposeXIII.RelativeAbhyankarMaximalFibre
import SGA.SGA1.ExposeXIII.RelativeAbhyankarFibrePoint
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelCoordinates
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGeneral
import SGA.SGA1.ExposeXIII.TameWeaklyEtale
import SGA.SGA1.ExposeXIII.TameKummerSplitting
import SGA.SGA1.ExposeXIII.TameMaximalPoints
import SGA.SGA1.ExposeXIII.SectionsConnectedCover
import SGA.SGA1.ExposeXIII.TameBaseChange
import SGA.SGA1.ExposeXIII.TameStrictlyLocal
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOne
import SGA.SGA1.ExposeXIII.GaloisQuotientComparison
import SGA.SGA1.ExposeXIII.TameComparison
import SGA.SGA1.ExposeXIII.TameCoveringsBaseChange
import SGA.SGA1.ExposeXIII.TameFundamentalGroup
import SGA.SGA1.ExposeXIII.TameKummerTower
import SGA.SGA1.ExposeXIII.TamePrimeToPAlgebra
import SGA.SGA1.ExposeXIII.TamePrimeToPTorsor
import SGA.SGA1.ExposeXIII.TameTorsorsBaseChange
import SGA.SGA1.ExposeXIII.TameTorsorsStrictlyLocal
import SGA.SGA1.ExposeXIII.TorsorInverseImage
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneQuotient
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneIntegral
import SGA.SGA1.ExposeXIII.ConstantGroupTorsor
import SGA.SGA1.ExposeXIII.ConstantGroupModel
import SGA.SGA1.ExposeXIII.ConstantGroupSpread
import SGA.SGA1.ExposeXIII.ConstantGroupProper
import SGA.SGA1.ExposeXIII.LocallyConstantGroupProper
import SGA.SGA1.ExposeXIII.TorsorReductionBaseChange
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneIntegralIff
import SGA.SGA1.ExposeXIII.TameFundamentalGroupPadic
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEZeroQuotient
import SGA.SGA1.ExposeXIII.TameDirectImageProper
import SGA.SGA1.ExposeXIII.CohomologicalPropernessQuotient
import SGA.SGA1.ExposeXIII.TorsorSpread
import SGA.SGA1.ExposeXIII.TameKummerStratum
import SGA.SGA1.ExposeXIII.TorsorSpreadMap
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint
import SGA.SGA1.ExposeXIII.TameTorsorsNear
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TameNear
import SGA.SGA1.ExposeXIII.TamePrimeToPLEZero
import SGA.SGA1.ExposeXIII.TamePrimeToPProper
import SGA.SGA1.ExposeXIII.SectionsSpread
import SGA.SGA1.ExposeXIII.TameSpread
import SGA.SGA1.ExposeXIII.TameOnOpen
import SGA.SGA1.ExposeXIII.TameBaseChangeR1
import SGA.SGA1.ExposeXIII.TameBaseChangeR1Injective
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TameDirectImage
import SGA.SGA1.ExposeXIII.TameR1BaseChange
import SGA.SGA1.ExposeXIII.TameKummerSections
import SGA.SGA1.ExposeXIII.TameKummerTorsors
import SGA.SGA1.ExposeXIII.SpecializationGeneric
import SGA.SGA1.ExposeXIII.SpecializationSections
import SGA.SGA1.ExposeXIII.SpecializationProper
import SGA.SGA1.ExposeXIII.TameTorsorMap
import SGA.SGA1.ExposeXIII.TameKummerIntegral
import SGA.SGA1.ExposeXIII.TameTorsorsEmbedded
import SGA.SGA1.ExposeXIII.TameKummerConverse
import SGA.SGA1.ExposeXIII.ConstructibleGroupEmbedding
import SGA.SGA1.ExposeXIII.TameTorsorsConstructible
import SGA.SGA1.ExposeXIII.TameTorsorsFromBase
import SGA.SGA1.ExposeXIII.TameTorsorsNearFromBase
import SGA.SGA1.ExposeXIII.TameNearSheaf
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase
import SGA.SGA1.ExposeXIII.TameBaseChangeGroupsFromBase
import SGA.SGA1.ExposeXIII.TameBaseChangeGroupsIso
import SGA.SGA1.ExposeXIII.LocalValues
import SGA.SGA1.ExposeXIII.ConstantAlongSpecializations
import SGA.SGA1.ExposeXIII.SpecializationConstructible
import SGA.SGA1.ExposeXIII.FibreSections
import SGA.SGA1.ExposeXIII.CoveringThroughSection
import SGA.SGA1.ExposeXIII.HomotopySequenceGeneral
import SGA.SGA1.ExposeXIII.HomotopySequenceExact
import SGA.SGA1.ExposeXIII.SpecializationTorsors
import SGA.SGA1.ExposeXIII.CohomologicalPropernessRestrict
import SGA.SGA1.ExposeXIII.GaloisQuotientTorsor
import SGA.SGA1.ExposeXIII.HomotopySequenceConstantGroups
import SGA.SGA1.ExposeXIII.TameHomSheafFromBase
import SGA.SGA1.ExposeXIII.TameTorsorsFromBaseLEOne
import SGA.SGA1.ExposeXIII.SpecializationTorsorsLocal
import SGA.SGA1.ExposeXIII.SpecializationTorsorsGeneric
import SGA.SGA1.ExposeXIII.SpecializationTorsorsSurjective
import SGA.SGA1.ExposeXIII.DirectImageR1
import SGA.SGA1.ExposeXIII.SpecializationR1
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA1.ExposeXIII.DirectImageR1BaseChange
import SGA.SGA1.ExposeXIII.TameR1Comparison
import SGA.SGA1.ExposeXIII.LocalAcyclicityIntegral
import SGA.SGA1.ExposeXIII.SpecializationOverBase
import SGA.SGA1.ExposeXIII.IndLGroups
import SGA.SGA1.ExposeXIII.SpecializationTorsorsOverBase
import SGA.SGA1.ExposeXIII.SpecializationR1OverBase
import SGA.SGA1.ExposeXIII.HomotopySequenceOverBase
import SGA.SGA1.ExposeXIII.RigidTorsor
import SGA.SGA1.ExposeXIII.RigidTorsorUnique
import SGA.SGA1.ExposeXIII.RigidTorsorTransition
import SGA.SGA1.ExposeXIII.RigidTorsorGluing
import SGA.SGA1.ExposeXIII.RigidTorsorLocal
import SGA.SGA1.ExposeXIII.RigidTorsorAutomorphism
import SGA.SGA1.ExposeXIII.RigidTorsorNear
import SGA.SGA1.ExposeXIII.RigidTorsorFinite
import SGA.SGA1.ExposeXIII.RigidTorsorCovering
import SGA.SGA1.ExposeXIII.RigidTorsorFibre
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact
import SGA.SGA1.ExposeXIII.HomotopySequenceSemidirect
import SGA.SGA1.ExposeXIII.SpecializationFiniteStalks
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian
import SGA.SGA1.ExposeXIII.TorsorChart
import SGA.SGA1.ExposeXIII.TorsorChartTransition
import SGA.SGA1.ExposeXIII.TorsorChartGluing
import SGA.SGA1.ExposeXIII.TorsorChartCocycle
import SGA.SGA1.ExposeXIII.TorsorChartTrivialization
import SGA.SGA1.ExposeXIII.GodementGroup
import SGA.SGA1.ExposeXIII.ProperCompositionAffine
import SGA.SGA1.ExposeXIII.ProperComposition
import SGA.SGA1.ExposeXIII.RigidPrincipalCoverings
import SGA.SGA1.ExposeXIII.RigidPrincipalCounterexample
import SGA.SGA1.ExposeXIII.CoinvariantsClosed
import SGA.SGA1.ExposeXIII.ConnectedAlong
import SGA.SGA1.ExposeXIII.StratumSections
import SGA.SGA1.ExposeXIII.StratumChartExists
import SGA.SGA1.ExposeXIII.CocycleChart
import SGA.SGA1.ExposeXIII.StratumTorsorSections
import SGA.SGA1.ExposeXIII.StratumTorsors
import SGA.SGA1.ExposeXIII.StratumGroupChart
import SGA.SGA1.ExposeXIII.KummerLevel
import SGA.SGA1.ExposeXIII.FibresLE
import SGA.SGA1.ExposeXIII.TameStrata
import SGA.SGA1.ExposeXIII.StrataCharts
import SGA.SGA1.ExposeXIII.LocallyConstantAlong
import SGA.SGA1.ExposeXIII.TameDirectImageConstructible
import SGA.SGA1.ExposeXIII.DirectImageR1Etale
import SGA.SGA1.ExposeXIII.TameR1Sheaf
import SGA.SGA1.ExposeXIII.TameR1Constructible
import SGA.SGA1.ExposeXIII.FundamentalGroupNames
import SGA.SGA1.ExposeXIII.HomotopySequenceChangeOfBase
import SGA.SGA1.ExposeXIII.SpecializationProL
import SGA.SGA1.ExposeXIII.TameDirectImageFromBase
import SGA.SGA1.ExposeXIII.FundamentalGroupFibres
import SGA.SGA1.ExposeXIII.ProperHomotopySequenceAnyBase
import SGA.SGA1.ExposeXIII.RetractionDescent
import SGA.SGA1.ExposeXIII.KunnethConstantCoverings
import SGA.SGA1.ExposeXIII.KunnethFiniteType
import SGA.SGA1.ExposeXIII.KunnethCharZero
import SGA.SGA1.ExposeXIII.TameR1EtaleAny
import SGA.SGA1.ExposeXIII.TameFromBase
import SGA.SGA1.ExposeXIII.TameR1FromBase
import SGA.SGA1.ExposeXIII.BigStack
import SGA.SGA1.ExposeXIII.BigStackExactDiagrams
import SGA.SGA1.ExposeXIII.NormalCrossingsConnected
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence
import SGA.SGA1.ExposeXIII.FiniteEtaleSpecializesProper
import SGA.SGA1.ExposeXIII.TamePrimeToPCorollaries
import SGA.SGA1.ExposeXIII.NormalCrossingsSpecialization
import SGA.SGA1.ExposeXIII.KunnethLocallyConstant
import SGA.SGA1.ExposeXIII.KunnethAnyBase
import SGA.SGA1.ExposeXIII.KunnethAnyBaseGlue
import SGA.SGA1.ExposeXIII.KunnethAnyBaseMain
import SGA.SGA1.ExposeXIII.TorsorMonodromy
import SGA.SGA1.ExposeXIII.DirectImageR1StalkClass
import SGA.SGA1.ExposeXIII.DirectImageR1Monodromy
import SGA.SGA1.ExposeXIII.BigStackHomSheaf
import SGA.SGA1.ExposeXIII.BigStackProper
import SGA.SGA1.ExposeXIII.BigStackInverseImage
import SGA.SGA1.ExposeXIII.TameDirectImageFromBaseConstructible
import SGA.SGA1.ExposeXIII.SheafFromBase
import SGA.SGA1.ExposeXIII.SheafFromBaseGeneral
import SGA.SGA1.ExposeXIII.BigStackProperReduction
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopAlgebraChart
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopGaloisGroup
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopInertiaSide
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopTopologySide
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopComparison
import SGA.SGA1.ExposeXIII.CurveLoopNeighbourhood
import SGA.SGA1.ExposeXIII.CurveSurfaceGroupReorder
import SGA.SGA1.ExposeXIII.CurveTameComplex
import SGA.SGA1.ExposeXIII.CurveInertiaPrimes
import SGA.SGA1.ExposeXIII.CurveInertiaBaseChange
import SGA.SGA1.ExposeXIII.CurveTameBaseField
import SGA.SGA1.ExposeXIII.CurveTameCharZero
import SGA.SGA1.ExposeXIII.InertiaKummerSurjective
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothCore
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothDescent
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothSplit
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothNbhd
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothInduction
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothPoints
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothUnion
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothStrict
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothSection
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothTensor
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth
import SGA.SGA1.ExposeXIII.ZeroAcyclicFlat
import SGA.SGA1.ExposeXIII.TorsorFromBase
import SGA.SGA1.ExposeXIII.DirectImageR1FiniteFibres
import SGA.SGA1.ExposeXIII.ProperSmoothHomotopySequence
import SGA.SGA1.ExposeXIII.CurveTameLiftGroups
import SGA.SGA1.ExposeXIII.CurveTameLiftFibre
import SGA.SGA1.ExposeXIII.CurveTameLiftSections
import SGA.SGA1.ExposeXIII.InertiaSpecialization
import SGA.SGA1.ExposeXIII.CurveTameLiftTransfer
import SGA.SGA1.ExposeXIII.CurveTameCharP
import SGA.SGA1.ExposeXIII.TorsorChartFamily
import SGA.SGA1.ExposeXIII.TameProperComposition
import SGA.SGA1.ExposeXIII.TameGaloisClosure
import SGA.SGA1.ExposeXIII.TameFibrewise
import SGA.SGA1.ExposeXIII.TameCoveringsLift
import SGA.SGA1.ExposeXIII.TameKernelSpecialization
import SGA.SGA1.ExposeXIII.CurveTameFull
import SGA.SGA1.ExposeXIII.CurveTameSepClosed
import SGA.SGA1.ExposeXIII.TameEtaleLocal
import SGA.SGA1.ExposeXIII.CoveringExtension
import SGA.SGA1.ExposeXIII.CoveringExtensionSection
import SGA.SGA1.ExposeXIII.CoveringExtensionPurity
import SGA.SGA1.ExposeXIII.CoinvariantsKernel
import SGA.SGA1.ExposeXIII.CoinvariantsFundamentalGroup
import SGA.SGA1.ExposeXIII.CoinvariantsProper
import SGA.SGA1.ExposeXIII.TameSpecializationMap
import SGA.SGA1.ExposeXIII.InertiaSpecializationLe
import SGA.SGA1.ExposeXIII.TamePushforwardLocallyConstant
import SGA.SGA1.ExposeXIII.TameR1LocallyConstant
import SGA.SGA1.ExposeXIII.BigStackRestrict
import SGA.SGA1.ExposeXIII.BigStackAutomorphisms
import SGA.SGA1.ExposeXIII.BigStackGerms
import SGA.SGA1.ExposeXIII.BigStackClassSheaf
import SGA.SGA1.ExposeXIII.BigStackGluing
import SGA.SGA1.ExposeXIII.BigStackDescent
import SGA.SGA1.ExposeXIII.BigStackFraming
import SGA.SGA1.ExposeXIII.BigStackFramingCocycle
import SGA.SGA1.ExposeXIII.BigStackFramingCharts
import SGA.SGA1.ExposeXIII.BigStackCoproduct
import SGA.SGA1.ExposeXIII.BigStackProperLEOneLocal
import SGA.SGA1.ExposeXIII.BigStackProperLEOne
import SGA.SGA1.ExposeXIII.BigStackPushforwardStack
import SGA.SGA1.ExposeXIII.TorsorClassesFinite
import SGA.SGA1.ExposeXIII.FiniteTameTorsors
import SGA.SGA1.ExposeXIII.LocallyConstantPrimeToChar
import SGA.SGA1.ExposeXIII.TameR1Finite
import SGA.SGA1.ExposeXIII.TorsorModelInverseImage
import SGA.SGA1.ExposeXIII.AsphericityProperDescent
import SGA.SGA1.ExposeXIII.AsphericityMilnorFibres
import SGA.SGA1.ExposeXIII.AsphericityProperSurjective
import SGA.SGA1.ExposeXIII.AsphericityBaseDescent
import SGA.SGA1.ExposeXIII.GenericZeroAcyclicity
import SGA.SGA1.ExposeXIII.ResolutionCover
import SGA.SGA1.ExposeXIII.GenericLocalAsphericity
import SGA.SGA1.ExposeXIII.GenericLocalAsphericityStatement
import SGA.SGA1.ExposeXIII.GenericSpecializationProper
import SGA.SGA1.ExposeXIII.NormalCrossingsSemidirect
import SGA.SGA1.ExposeXIII.KummerZeroAcyclic
import SGA.SGA1.ExposeXIII.InertiaSpecializationBranches
import SGA.SGA1.ExposeXIII.AbhyankarComplements
import SGA.SGA1.ExposeXIII.DirectImageR1Transport
import SGA.SGA1.ExposeXIII.InertiaSpecializationTame
import SGA.SGA1.ExposeXIII.KummerUniversalCovering
import SGA.SGA1.ExposeXIII.ProperSmoothAnyBase
import SGA.SGA1.ExposeXIII.TameTransitivity
import SGA.SGA1.ExposeXIII.TameQuotients
import SGA.SGA1.ExposeXIII.TameExactSequence
import SGA.SGA1.ExposeXIII.TameGaloisCategory
import SGA.SGA1.ExposeXIII.TameSpecializationInjective
import SGA.SGA1.ExposeXIII.RigidTorsorSection
import SGA.SGA1.ExposeXIII.ProLFinitePresentation
import SGA.SGA1.ExposeXIII.CoinvariantsPushout
import SGA.SGA1.ExposeXIII.NormalCrossingsSmoothCharts
import SGA.SGA1.ExposeXIII.NormalCrossingsModel
import SGA.SGA1.ExposeXIII.NormalCrossingsNoetherianModel
import SGA.SGA1.ExposeXIII.NormalCrossingsAnyBase
import SGA.SGA1.ExposeXIII.TorsorQuotientPushforward
import SGA.SGA1.ExposeXIII.NormalCrossingsExactAnyBase
import SGA.SGA1.ExposeXIII.HomSheafInverseImage
import SGA.SGA1.ExposeXIII.CohomologicalPropernessBaseChange
import SGA.SGA1.ExposeXIII.SpecializationFromBase
import SGA.SGA1.ExposeXIII.TameSpecializationMapProper
import SGA.SGA1.ExposeXIII.InertiaSpecializationProper
import SGA.SGA1.ExposeXIII.KummerGlobalLimit
import SGA.SGA1.ExposeXIII.CoinvariantsSemidirectContinuous
import SGA.SGA1.ExposeXIII.RootAdjunctionAnyBase
import SGA.SGA1.ExposeXIII.LocallyArcwiseConnected
import SGA.SGA1.ExposeXIII.ArtinSchreierTorsor
import SGA.SGA1.ExposeXIII.TameBaseChangeCounterexample
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupOfAction
import SGA.SGA1.ExposeXIII.InvariantOpenSubgroups
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupSystem
import SGA.SGA1.ExposeXIII.FiniteEtaleQuotientModel
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupSystemExists
import SGA.SGA1.ExposeXIII.FundamentalGroupSystem
import SGA.SGA1.ExposeXIII.FiniteEtaleSpecializesField
import SGA.SGA1.ExposeXIII.CohomologicalPropernessCharZero
import SGA.SGA1.ExposeXIII.ExtendsClopens
import SGA.SGA1.ExposeXIII.ExtendsClopensModel
import SGA.SGA1.ExposeXIII.ConstantSheafFunctions
import SGA.SGA1.ExposeXIII.ConstantSheafProper
import SGA.SGA1.ExposeXIII.CompactificationNormalization
import SGA.SGA1.ExposeXIII.CompactificationModel
import SGA.SGA1.ExposeXIII.CompactificationCharts
import SGA.SGA1.ExposeXIII.GenericCompactification
import SGA.SGA1.ExposeXIII.GenericConstantSheaf
import SGA.SGA1.ExposeXIII.GenericConstantSheafAffine
import SGA.SGA1.ExposeXIII.GenericConstantSheafGeneral
import SGA.SGA1.ExposeXIII.ConstructibleNoetherian
import SGA.SGA1.ExposeXIII.ConstructibleSubsheaf
import SGA.SGA1.ExposeXIII.ConstantSheafNagata
import SGA.SGA1.ExposeXIII.GenericConstantSheafConstructible
import SGA.SGA1.ExposeXIII.ConstructiblePushout
import SGA.SGA1.ExposeXIII.GenericConstructibleSheaf
import SGA.SGA1.ExposeXIII.GenericConstructibleProper
import SGA.SGA1.ExposeXIII.ConstructibleUniverseBridge
import SGA.SGA1.ExposeXIII.ConstructibleQcqs
import SGA.SGA1.ExposeXIII.GenericConstructibleAnyBase
import SGA.SGA1.ExposeXIII.FieldLocalAsphericityLimit
import SGA.SGA1.ExposeXIII.ProperHomotopySequenceSepClosed
import SGA.SGA1.ExposeXIII.TameAboveMaximalPoints
import SGA.SGA1.ExposeXIII.TameDirectImageAnyBase
import SGA.SGA1.ExposeXIII.GroupSheafModel
import SGA.SGA1.ExposeXIII.GroupSheafLocallyConstant
import SGA.SGA1.ExposeXIII.TameR1Model
import SGA.SGA1.ExposeXIII.TameR1AnyBase
import SGA.SGA1.ExposeXIII.RootAdjunctionTame
import SGA.SGA1.ExposeXIII.NormalCrossingsExactFlat
import SGA.SGA1.ExposeXIII.NormalCrossingsFlatModel
/-!
# SGA 1, Exposé XIII — Cohomological properness of sheaves of sets and of non-commutative groups

English translation: `translation/SGA1/ExposeXIII/` (repo root).
This module is the barrel for the Lean formalization of the exposé.

* §0–§1, stacks, étale sheaves and cohomological properness: `Stacks`, `EtaleBaseChange`,
  `EtaleRestriction`, `LocallyConstantSheaves`, `CohomologicalProperness`, `ExactDiagrams`.
  XIII 1.4 in dimension `≤ -1` holds for every universally closed `f`, for sheaves of sets and of
  groups (`isCohomologicallyProperLENegOne_of_universallyClosed`,
  `isCohomologicallyProperLENegOneGroup_of_universallyClosed`), and with it 1.8 (sheaves of sets)
  and 1.9 in dimension `≤ -1`. SGA 4 VIII 5.6 for sheaves of sets is proved
  (`integralBaseChangeStatement`, `IntegralBaseChange`, from Stacks 0EYP in Axiom's Stacks
  library), so 1.9 for sheaves of sets holds in dimension `≤ 0` for every integral `f`
  (`isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom`; the finite case,
  `isCohomologicallyProperLEZero_pushforward_iff_of_isFinite`, does not need it). XIII 1.4 for
  sheaves of sets holds over every base (`properBaseChangeStatement`, `ProperBaseChangeGeneral`,
  from Stacks 0A3U), with 1.8 in dimension `≤ 0` (`IsCohomologicallyProperLEZero.comp_isProper`);
  over a locally noetherian base it is also proved from Gabber's theorem by SGA 4's argument
  (`isCohomologicallyProperLEZero_of_isProper_of_isLocallyNoetherian`,
  `ProperBaseChangeNoetherian`), and by a more elementary argument for sheaves represented by
  separated étale schemes (`ProperBaseChangeRepresentable`, `ProperBaseChangeField`,
  `ProperBaseChangeHenselian`);
  cohomological properness in dimension `≤ 0` passes to subsheaves for `f` universally closed,
  and to finite limits (`ProperBaseChangeClosure`). `ProperBaseChange` states proper base change
  in degree `≤ 1` for étale coverings over a henselian local base (SGA 4 XII 5.5, which contains
  IX.1.10; `HenselianEtaleCoveringsOfClosedFibreStatement`), proved in
  `ProperBaseChangeFiniteEtale` (`henselianEtaleCoveringsOfClosedFibreStatement`, Stacks 0A48);
  without the Stacks library, faithfulness is proved over every local base and fullness over a
  noetherian henselian base (`ProperBaseChangeHenselian`).
* §2, tame ramification and divisors with normal crossings: `TameRamification`,
  `NormalCrossings`, `ProLQuotient`; XIII.2.3 b) for Galois coverings of degree prime to `p` of
  `X` minus finitely many points, `X` a proper smooth connected curve over a separably closed
  field, the case used in 2.12 (`galoisCoveringsTameStatement`, `primeToPCoveringsTameStatement`,
  `CurveFundamentalGroupTame`); XIII.2.3 b) for Galois coverings with constant group of order
  prime to the residue characteristics, for every `X/S` (`isTamelyRamifiedCovering_of_isGalois`,
  `GaloisCoveringsTame`).
* XIII.2.12, the tame fundamental group of a curve minus `n` points: the statement and its
  "in other words" form (`CurveFundamentalGroup`, `CurveFundamentalGroupPresentation`), and the
  proof that the first implies the second (`CurveFundamentalGroupTame`). The cases
  `(g, n) = (0, 0)`, `(0, 1)` and `(0, 2)` on `ℙ¹`, for `k` algebraically closed and the points
  `∞`, resp. `0, ∞`, with the inertia conditions, are proved in the "in other words" form without
  Riemann's existence theorem (`tameCurvePrimeToPConclusion_projectiveLine_zero`, `_one`,
  `_two`): `π₁^{p'}(𝔸¹_k) = 1` (`AffineLinePrimeToP`), `π₁^{p'}(𝔾_m)` is the prime-to-`p`
  completion of `ℤ` (`MultiplicativeGroup`), inertia (`MultiplicativeGroupInertia`,
  `MultiplicativeGroupInertiaChart`, `MultiplicativeGroupInertiaKummer`), and `ℙ¹`
  (`CurveFundamentalGroupProjectiveLine`).
* Remark 2.13, the affine line in characteristic `p`: the Artin–Schreier description of
  `Hom(π₁(𝔸¹_k), ℤ/p)` and the fact that `π₁(𝔸¹_k)` is not topologically finitely generated
  (`ArtinSchreier`, `AffineLineFundamentalGroup`). Abhyankar's conjecture for the affine line
  (statement and necessary condition in `SchemeFundamentalGroup`): `p`-groups and central
  `p`-extensions (`AffineLinePGroups`; `exists_surjective_fundamentalGroup_affineLine_of_isPGroup`),
  `S₃` for `p = 2` and `A₄` for `p = 3` (`AbhyankarAffineLineExamples`), Serre's theorem on
  extensions by `p`-groups (`SerrePKernel.affineLinePExtension`; `SerrePKernel`,
  `SerrePKernelCounting`, `SerrePKernelFrobenius`, `SerrePKernelLift`, `SerrePKernelProper`,
  `SerrePKernelVector`), and with it the reduction of the conjecture to Raynaud's cases A
  (patching) and B, which are stated (`SerrePKernel.abhyankarAffineLine_of_patching_of_caseB`,
  `AbhyankarAffineLine`). For an extension `k ⊆ k'` of algebraically closed fields of
  characteristic `p`, `π₁(𝔸¹_{k'}) → π₁(𝔸¹_k)` is surjective and, for `k' ≠ k`, not bijective
  (`not_bijective_etaleFundamentalGroup_map_affineLine`, `AffineLineScalarExtension`, from
  Stacks 0A47).
* §3, generic cohomological properness and local acyclicity: `LocalAcyclicity` states 3.1 1),
  3.3, 3.4, 3.5 and their inputs SGA 4 XV 2.1 and 4.1 (4.1 is proved in base-change form in
  `SGA.Foundations.Etale.LocalAcyclicityFlatReduced`, from Stacks 0EYS; the Milnor-fibre form
  stated here is not deduced from it), and proves 3.3 and 3.4 for étale `f`, and
  for smooth `f` given SGA 4 XV 2.1 (`exists_isUniversallyLocallyOneAspherical_of_etale`,
  `exists_isUniversallyLocallyOneAspherical_of_smooth`); 3.2 1) is proved for every field
  (`fieldCohomologicalPropernessStatement`; `LocalAcyclicityField`, `LocalAcyclicityFieldStalks`);
  local `1`-asphericity over a field in the non-universal form
  (`LocalAcyclicityFieldAspherical`); smooth base change in degree `0`, given SGA 4 XV 2.1
  (`LocalAcyclicitySmoothBaseChange`). The desingularization hypotheses of §3 and of 4.6
  (`Desingularization`) are proved in dimension `≤ 1` over a perfect field
  (`DesingularizationCurves`, `DesingularizationCurvesStrong`).
* §4, homotopy exact sequences: `SchemeFundamentalGroup`, `HomotopySequence`,
  `ProperHomotopySequence` (4.4 first part, 4.5, 4.6 for `π₁^L` and `X` proper), `Coinvariants`
  (4.7–4.8). The conclusion of 4.3, hence the second part of 4.4 without the section, over a
  field, at the closed point of a complete regular local base, and over a complete discrete
  valuation ring with separably closed residue field (`ProLShortExact`, `ProperSmoothTame`). The
  Künneth formula 4.6: the surjectivity half in every characteristic, for `k` algebraically closed
  and `X`, `Y` connected (`surjective_map_prod_of_isAlgClosed`, `KunnethSurjective`); in
  characteristic `0`, for `k` algebraically closed and without resolution of singularities,
  `π₁(X ×ₖ 𝔸¹) ≅ π₁(X)` for `X` connected, normal and locally of finite type
  (`bijective_map_prod_affineLine_of_isNormalScheme`), and 4.6 for `X`, `Y` connected, normal and
  locally of finite type (`Y` quasi-compact and quasi-separated) given the case of the open subsets
  of `𝔸¹` (`AffineLineOpenInvarianceStatement`;
  `bijective_map_prod_of_isNormalScheme_of_isNormalScheme`) (`KunnethField`, `KunnethNormal`,
  `KunnethMain`, `KunnethInvariance`, `KunnethCurve`, `KunnethFiniteEtale`, `KunnethCurveOpen`,
  `KunnethTower`, `KunnethNormalProduct`).
* Appendix I, Abhyankar's lemma: `RegularLocalRing`, `RootAdjunction`, `KummerCoverings`,
  `AbhyankarBasic`, `AbhyankarSmooth`, `AbhyankarPurity`, `AbhyankarDescent`, `Abhyankar`; the
  relative lemma 5.5 is stated, existence part only (`RelativeAbhyankar`), and proved over a
  perfect field (`RelativeAbhyankarField`, `RelativeAbhyankarPerfect`, with
  `RelativeAbhyankarLocal`, `RelativeAbhyankarTame`, `RelativeAbhyankarFibre`) and over a regular
  base in residue characteristic 0 (`RelativeAbhyankarCharZero`).
* Appendix II, finiteness of direct images of stacks: `DirectImageFiniteness`.

Open, stated as `…Statement`: 2.3 a) and 2.4 1) (`TameRamificationAtMaximalPointsStatement`,
`TameBaseChangeStatement`); 2.12 (`TameCurveFundamentalGroupStatement`); 2.13
(`AbhyankarAffineLineStatement`, through `AffineLinePatchingStatement` and
`AffineLineCaseBStatement`; Raynaud's proof of case B uses `SemistableReductionStatement`); §3
(`GenericCohomologicalPropernessStatement`, `GenericCohomologicalPropernessConstructibleStatement`,
`GenericLocalAsphericityStatement`, `FieldLocalAsphericityStatement`,
`GenericSpecializationStatement`, and SGA 4 XV 2.1 and 4.1, `LocalAsphericitySmoothStatement`,
`LocalAcyclicityFlatReducedStatement`); 4.4, second and third parts
(`ProperSmoothHomotopyExactSequenceStatement`, `ProperSmoothHomotopyExactSequenceRegularStatement`,
`NormalCrossingsHomotopyExactSequenceStatement`, `NormalCrossingsShortExactSequenceStatement`);
4.6 in characteristic `0` (`KunnethCharZeroStatement`, `InvarianceCharZeroStatement`; the input
`AffineLineOpenInvarianceStatement` is proved); 5.2 and 5.5, existence parts
(`AbsoluteAbhyankarStatement`, `RelativeAbhyankarStatement`). Not formalized: stacks of torsors
and their inverse images; 1.4 for sheaves of groups in dimension `≤ 0`
(`IsCohomologicallyProperLEZeroGroup` is defined; no theorem proves it for proper `f`); 1.8 for
sheaves of groups, in any dimension;
cohomological properness in dimension `≤ 1` for sheaves of groups and 1-constructible stacks,
hence 3.1 2), 3.2 2), 4.3 as stated and 6.1–6.3; 2.3 b) for torsors that are not Galois
coverings with constant group; 5.6–5.7. `docs/formalization.md` and
`lean/SGA/Foundations/README.md` discuss what the in-scope and the out-of-scope items still need.
-/
