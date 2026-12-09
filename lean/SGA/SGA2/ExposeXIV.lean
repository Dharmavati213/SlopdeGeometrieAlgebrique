/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthSets
import SGA.SGA2.ExposeXIV.WeaklyEtaleOpenPart
import SGA.SGA2.ExposeXIV.EtaleDepthPointwise
import SGA.SGA2.ExposeXIV.EtaleDepthGroups
import SGA.SGA2.ExposeXIV.EtaleDepthGroupsPointwise
import SGA.SGA2.ExposeXIV.SectionsOverLocalBase
import SGA.SGA2.ExposeXIV.EtaleDepthComplexes
import SGA.SGA2.ExposeXIV.EtaleDepthComplexesPointwise
import SGA.SGA2.ExposeXIV.HomotopicalDepth
import SGA.SGA2.ExposeXIV.EtaleDepthFlat
import SGA.SGA2.ExposeXIV.ConstantSheafDepth
import SGA.SGA2.ExposeXIV.CoherentDepth
import SGA.SGA2.ExposeXIV.CompleteIntersectionPurity
import SGA.SGA2.ExposeXIV.EtaleDepthConverse
import SGA.SGA2.ExposeXIV.EtaleDepthLowestDegree
import SGA.SGA2.ExposeXIV.GeometricDepth
import SGA.SGA2.ExposeXIV.GeometricDepthFlat
import SGA.SGA2.ExposeXIV.ResidueFieldExtension
import SGA.SGA2.ExposeXIV.EtaleDepthOfScheme
import SGA.SGA2.ExposeXIV.EtaleDepthExtension
import SGA.SGA2.ExposeXIV.EtaleCoveringsDepth
import SGA.SGA2.ExposeXIV.EtaleDepthLowestDegreeAdditive
import SGA.SGA2.ExposeXIV.LocallyConstantDepth
import SGA.SGA2.ExposeXIV.SmoothPurity
import SGA.SGA2.ExposeXIV.DepthBaseChange
import SGA.SGA2.ExposeXIV.DepthSmoothBaseChange
import SGA.SGA2.ExposeXIV.DepthFieldExtension
import SGA.SGA2.ExposeXIV.DepthStrata
import SGA.SGA2.ExposeXIV.DepthTwoSheaf
import SGA.SGA2.ExposeXIV.RelativeDepthTwo
import SGA.SGA2.ExposeXIV.AffineSpaceDepth
import SGA.SGA2.ExposeXIV.RelativeSemiPurity
import SGA.SGA2.ExposeXIV.SemiPurity
import SGA.SGA2.ExposeXIV.ProductDepth
import SGA.SGA2.ExposeXIV.StrictLocalizationDepth
import SGA.SGA2.ExposeXIV.DimensionFunction
import SGA.SGA2.ExposeXIV.ConstructibleClosedPoints
import SGA.SGA2.ExposeXIV.ModuleDepth
import SGA.SGA2.ExposeXIV.SemiPurityEquality
import SGA.SGA2.ExposeXIV.StrictLocalizationDepthGeneral
import SGA.SGA2.ExposeXIV.EtaleDepthAtStrictLocalization
import SGA.SGA2.ExposeXIV.EtaleDepthBijective
import SGA.SGA2.ExposeXIV.EtaleDepthPoints
import SGA.SGA2.ExposeXIV.DimensionFunctionBaseChange
import SGA.SGA2.ExposeXIV.EtaleDepthGroupsOfLe
import SGA.SGA2.ExposeXIV.EtaleDepthGroupsR1
import SGA.SGA2.ExposeXIV.EtaleDepthColimits
import SGA.SGA2.ExposeXIV.RelativeDepth
import SGA.SGA2.ExposeXIV.RelativeDepthSum
import SGA.SGA2.ExposeXIV.RelativeDepthTorsion
import SGA.SGA2.ExposeXIV.AffineLefschetzStatement
import SGA.SGA2.ExposeXIV.AffineLefschetzComplexes
import SGA.SGA2.ExposeXIV.TopDegreeNonvanishing
import SGA.SGA2.ExposeXIV.SupportedCohomologySheaves
import SGA.SGA2.ExposeXIV.ProperSupportDepth
import SGA.SGA2.ExposeXIV.SupportedCohomologyGroups
import SGA.SGA2.ExposeXIV.ProperSupportDepthEtale
import SGA.SGA2.ExposeXIV.ProperSupportDirectImage
import SGA.SGA2.ExposeXIV.LocalDualityStatement
import SGA.SGA2.ExposeXIV.TopDegreeSepClosed
import SGA.SGA2.ExposeXIV.AffineCoverLefschetz
import SGA.SGA2.ExposeXIV.LefschetzRestrictionAffineCover
import SGA.SGA2.ExposeXIV.LocalDualityAffineCover

/-!
# SGA 2, Exposé XIV: depth and Lefschetz theorems in étale cohomology

* `EtaleDepthSets`: SGA 2, XIV.1: étale depth of a sheaf of sets

Partial: see `notes/topics/sga2-open-items.md`; the docstrings say how each statement differs from SGA.
-/
