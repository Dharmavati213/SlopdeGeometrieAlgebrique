/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.Topoi
import SGA.SGA4.ExposeIV.PointsSubtopoi
import SGA.SGA4.ExposeIV.RingedTopoi
import SGA.SGA4.ExposeIV.SubtopoiTopologies
import SGA.SGA4.ExposeIV.Giraud
import SGA.SGA4.ExposeIV.RightAdjoints
import SGA.SGA4.ExposeIV.Gluing
import SGA.SGA4.ExposeIV.SubtopoiIntersections
import SGA.SGA4.ExposeIV.EpimorphicFamilies
import SGA.SGA4.ExposeIV.CanonicalTopology
import SGA.SGA4.ExposeIV.GluedTopoi
import SGA.SGA4.ExposeIV.SubtopoiLattice
import SGA.SGA4.ExposeIV.LocalNature
import SGA.SGA4.ExposeIV.EnoughPoints
import SGA.SGA4.ExposeIV.GluingSheaf
import SGA.SGA4.ExposeIV.ModulesInTopoi
import SGA.SGA4.ExposeIV.ClosedSubtopoi
import SGA.SGA4.ExposeIV.SliceTopoi
import SGA.SGA4.ExposeIV.OpenSubtopoi
import SGA.SGA4.ExposeIV.LeftAdjoints
import SGA.SGA4.ExposeIV.SheafHoms
import SGA.SGA4.ExposeIV.SheafHomsLocalization
import SGA.SGA4.ExposeIV.SmallConservativeFamily
import SGA.SGA4.ExposeIV.InjectiveObjects
import SGA.SGA4.ExposeIV.PullbackRightAdjoint
import SGA.SGA4.ExposeIV.GeneratorsOfTopoi
import SGA.SGA4.ExposeIV.MorphismsToSets
import SGA.SGA4.ExposeIV.PointsOfSlices
import SGA.SGA4.ExposeIV.LocalRelations
import SGA.SGA4.ExposeIV.InducedMorphisms
import SGA.SGA4.ExposeIV.MorphismsToSlices
import SGA.SGA4.ExposeIV.ConservativePointsOfSlices
import SGA.SGA4.ExposeIV.ConnectedTopoi
import SGA.SGA4.ExposeIV.LocalizationSquare
import SGA.SGA4.ExposeIV.LocalizationSquareEquivalence
import SGA.SGA4.ExposeIV.TwoCategoryOfTopoi
import SGA.SGA4.ExposeIV.PresheafMorphisms
import SGA.SGA4.ExposeIV.PunctualPoints
import SGA.SGA4.ExposeIV.PresheafToposPoints
import SGA.SGA4.ExposeIV.CocontinuousCounterexample
import SGA.SGA4.ExposeIV.PresheafToposPointsCriterion
import SGA.SGA4.ExposeIV.ClassifyingToposPoints
import SGA.SGA4.ExposeIV.SiteMorphismCriterion
import SGA.SGA4.ExposeIV.FibreFunctorColimits
import SGA.SGA4.ExposeIV.OpenEmbeddings
import SGA.SGA4.ExposeIV.OpenSubtoposPoints
import SGA.SGA4.ExposeIV.ClassifyingSlice
import SGA.SGA4.ExposeIV.EtaleSlices
import SGA.SGA4.ExposeIV.ClassifyingMorphisms

/-!
# SGA 4, Exposé IV: topoi

Topoi are `CategoryTheory.IsGrothendieckTopos` and morphisms of topoi form a category
(`SGA.Foundations.Topos`).

* `Topoi`: IV §§1–5; IV 1.2 i) ⇒ i') (Stacks 03CI), IV 2.4 (`B_G` for a discrete group), IV 5.1–5.2
  (`isGrothendieckTopos_over`, `exists_localization_morphismOfTopoi`, from Stacks 0791); Giraud's
  theorem stated (`GiraudStatement`);
* `PointsSubtopoi`: IV §§6–9; IV 9.2.1 (`exists_localization_isEmbedding_iff`, Stacks 08LW), IV
  9.1.2 c) "⇐"; the subtopos–topology correspondence and gluing (IV 9.5.4) stated;
* `RingedTopoi`: IV §§10–13 (internal Hom, ringed topoi and their modules).
-/
