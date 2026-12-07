/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSpaces.FppfHypercoveringDerivedDescent
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSpaces.FppfHypercoveringDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.EtalePermanence
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
import SGA.SGA4.ExposeVbis.ProperSurjective

/-!
# SGA 4 Vbis 4.3.3 c): flat surjective maps are of cohomological descent

Let `f : X → Y` be a surjective map that is flat and locally of finite presentation. Its Čech nerve
is an fppf hypercovering, because it is `0`-coskeletal. Stacks 0DH7 and 0DH9 prove descent for fppf
hypercoverings. So `f` is of descent for étale sheaves of abelian groups.

The result is for algebraic spaces over a scheme `S`, on Stacks' étale site. Schemes are a special
case. Such maps are stable under base change, so the descent is universal.
-/

universe u

open CategoryTheory Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory.SimplicialSiteSituation.Augmentation

namespace SGA.SGA4.ExposeVbis

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

local instance : HasFiniteLimits (AlgebraicSpaces B S hS) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

theorem fppfSurjective_of_isIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) [IsIso f] :
    fppfSurjective B S hS f := by
  have : IsIso f.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map f))
  have h : IsEtale B S hS f.hom := isEtale_of_isIso B S hS _
  exact ⟨isFlat_of_isEtale B S hS h, isLocallyOfFinitePresentation_of_isEtale B S hS h,
    isSurjective_of_isIso B S hS _⟩

instance : (fppfSurjective B S hS).IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg :=
    ⟨isFlat_comp B S hS X.property Y.property Z.property f.hom g.hom hf.1 hg.1,
      isLocallyOfFinitePresentation_comp B S hS X.property Y.property Z.property f.hom g.hom
        hf.2.1 hg.2.1,
      isSurjective_comp B S hS hf.2.2 hg.2.2⟩

instance : (fppfSurjective B S hS).ContainsIdentities :=
  ⟨fun _ ↦ fppfSurjective_of_isIso B S hS _⟩

instance : (fppfSurjective B S hS).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f hf ↦
    have : IsIso f := hf
    fppfSurjective_of_isIso B S hS f

variable {B S hS} {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Vbis.4.3.3 c): the Čech nerve of a surjective map that is flat and locally of finite
presentation
is an fppf hypercovering. -/
theorem isFppfHypercovering_cechNerve (hf : fppfSurjective B S hS f) :
    IsFppfHypercovering (Arrow.mk f).augmentedCechNerve :=
  isHypercovering_augmentedCechNerve _ _ hf

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] HasDerivedCategory.standard
  additive_totalInverseImageAb_etaleAugmentation
  preservesFiniteLimits_totalInverseImageAb_etaleAugmentation
  preservesFiniteColimits_totalInverseImageAb_etaleAugmentation
  additive_abelianTotalPushforward_etaleAugmentation

/-- Vbis.4.3.3 c): let `f : X → Y` be a surjective map of algebraic spaces over `S` (so also of
schemes) that is flat and locally of finite presentation. Then `f` is of cohomological `1`-descent
for étale sheaves of abelian groups: `K → Ra_* a^* K` is an isomorphism for `K ∈ D⁺(Y_ét)`, `a`
being
the augmentation of the Čech nerve. SGA has sheaves of `ℤ/n`-modules; `n = 0` is this case. -/
theorem isIso_etaleAugmentation_unit_of_fppfSurjective (hf : fppfSurjective B S hS f)
    (K : DerivedCategory.Plus (Sheaf (SpacesEtale.topology B S hS Y) AddCommGrpCat.{u + 1})) :
    IsIso ((abelianTotalAdjunction (etaleSituation (Arrow.mk f).augmentedCechNerve) _ _
      (etaleAugmentation (Arrow.mk f).augmentedCechNerve)).rightDerivedFunctorPlus.unit.app K) :=
  (isFppfHypercovering_cechNerve f hf).isIso_abelianTotalAdjunction_rightDerivedFunctorPlus_unit_app
    K

/-- Vbis.4.3.3 c): the same map is of cohomological `2`-descent: `a^*` is an equivalence from
`D⁺(Y_ét)` to the complexes on the Čech nerve of `f` with cartesian cohomology sheaves. -/
noncomputable def derivedPlusEquivalenceOfFppfSurjective (hf : fppfSurjective B S hS f) :
    DerivedCategory.Plus (Sheaf (SpacesEtale.topology B S hS Y) AddCommGrpCat.{u + 1}) ≌
      (cartesianDerivedPlus (etaleSituation (Arrow.mk f).augmentedCechNerve)).FullSubcategory :=
  derivedPlusEquivalenceOfIsFppfHypercovering (isFppfHypercovering_cechNerve f hf)

end SGA.SGA4.ExposeVbis
