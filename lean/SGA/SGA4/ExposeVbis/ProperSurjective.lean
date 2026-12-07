/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Hypercovering.MorphismPropertySelfProduct
import StacksFrontier.Topology.Simplicial.ProperHypercovering.DerivedEquivalence
import StacksFrontier.Topology.Simplicial.ProperHypercovering.DerivedDescent
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSpaces.ProperHypercoveringTorsionDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSpaces.ProperHypercoveringDerivedDescent
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.IsomorphismLocusOnBase

/-!
# SGA 4 Vbis 4.1.6 and 4.3.2: proper surjective maps are of cohomological descent

Stacks proves descent for proper hypercoverings. The Čech nerve `[X | Y]` of a proper surjective
map `f : X → Y` is a proper hypercovering, because it is `0`-coskeletal. So `f` is of descent.

* Spaces: both are Hausdorff and locally compact (SGA has no such condition). The result is the
  full form "cohomological 2-descent": `a^*` is an equivalence from `D⁺(Y)` to the complexes with
  cartesian cohomology.
* Algebraic spaces (so also schemes), étale sheaves: for complexes with torsion cohomology, as in
  SGA, again in the full form.

Proper surjective maps are stable under base change, so descent is universal.
-/

universe u v

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeVbis

section General

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (P : MorphismProperty C)
  [P.RespectsIso] [P.ContainsIdentities] (f : Arrow C)
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]

/-- Vbis.1.2.7: the Čech nerve `[X | Y]` of a morphism `f` with a property `P` is a
`P`-hypercovering of `Y`. The property `P` has to contain the isomorphisms. -/
theorem isHypercovering_augmentedCechNerve (hf : P f.hom) :
    P.IsHypercovering f.augmentedCechNerve := by
  refine P.isHypercovering_of_isLimit_vertexFan _
    (fun n => f.isLimitVertexFanAugmentedCechNerve n) ?_
  have h : f.augmentedCechNerve.hom.app (op (SimplexCategory.mk 0)) =
      WidePullback.base (fun _ : Fin 1 => f.hom) := rfl
  have : IsIso (WidePullback.π (fun _ : Fin 1 => f.hom) 0) := by
    refine ⟨WidePullback.lift f.hom (fun _ => 𝟙 _) (fun _ => by simp), ?_,
      WidePullback.lift_π _ _ _ _ _⟩
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · fin_cases j
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (WidePullback.lift_π _ _ _ _ _)).trans ?_
      simp
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (WidePullback.lift_base _ _ _ _)).trans ?_
      simp
  rw [h, ← WidePullback.π_arrow (fun _ : Fin 1 => f.hom) 0]
  exact (P.cancel_left_of_respectsIso (WidePullback.π (fun _ : Fin 1 => f.hom) 0) f.hom).2 hf

end General

section Spaces

open Stacks.Topology Stacks.Topology.Simplicial Stacks.Topology.Simplicial.ProperHypercovering
  TopologicalSpace

theorem properSurjective_of_isProperMap {X Y : LocallyQuasiCompactHausdorff.{u}} (f : X ⟶ Y)
    (hf : _root_.IsProperMap (f : X → Y)) (hs : Function.Surjective (f : X → Y)) :
    properSurjective f :=
  ⟨⟨T2Space.isSeparatedMap _, hf.isUniversallyClosedMap⟩, hs⟩

instance : (properSurjective.{u}).IsMultiplicative where
  id_mem _ := properSurjective_of_isProperMap _ isProperMap_id Function.surjective_id
  comp_mem f g hf hg := by
    obtain ⟨hf, hf'⟩ := isProperMap_surjective_of_properSurjective hf
    obtain ⟨hg, hg'⟩ := isProperMap_surjective_of_properSurjective hg
    exact properSurjective_of_isProperMap (f ≫ g) (hg.comp hf) (hg'.comp hf')

instance : (properSurjective.{u}).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f hf => by
    have : IsIso f := hf
    let e := (locallyQuasiCompactHausdorffToTop.mapIso (asIso f))
    exact properSurjective_of_isProperMap f (TopCat.homeoOfIso e).isProperMap
      (TopCat.homeoOfIso e).surjective

variable {X Y : LocallyQuasiCompactHausdorff.{u}} (f : X ⟶ Y)

/-- The Čech nerve of a map of Hausdorff, locally compact spaces, as a simplicial space. -/
noncomputable abbrev cechSpace : SimplicialObject LocallyQuasiCompactHausdorff.{u} :=
  (Arrow.mk f).cechNerve

/-- The augmentation `[X | Y] → Y` of the Čech nerve. -/
noncomputable abbrev cechSpaceAugmentation :
    cechSpace f ⟶ (SimplicialObject.const LocallyQuasiCompactHausdorff).obj Y :=
  (Arrow.mk f).augmentedCechNerve.hom

/-- Vbis.4.1.6: the Čech nerve of a proper surjective map of Hausdorff, locally compact spaces is a
proper hypercovering. -/
theorem isHypercovering_cechNerve_of_isProperMap (hf : _root_.IsProperMap (f : X → Y))
    (hs : Function.Surjective (f : X → Y)) :
    MorphismProperty.IsHypercovering properSurjective
      ⟨cechSpace f, Y, cechSpaceAugmentation f⟩ :=
  isHypercovering_augmentedCechNerve _ _ (properSurjective_of_isProperMap f hf hs)

section

variable [HasDerivedCategory (Sheaf (Opens.grothendieckTopology
    (locallyQuasiCompactHausdorffToTop.obj Y)) AddCommGrpCat.{u})]
  [HasDerivedCategory (Sheaf (SimplicialOpen.grothendieckTopology
    (U (cechSpace f))) AddCommGrpCat.{u})]

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Vbis.4.1.6: a proper surjective map `f : X → Y` is of cohomological `1`-descent: for
`K ∈ D⁺(Y)` the map `K → Ra_* a^* K` is an isomorphism, `a` being the augmentation of the Čech
nerve `[X | Y]`. The difference from SGA: the spaces are Hausdorff and locally compact. Proper
surjective maps are stable under base change, so the descent is universal. -/
theorem isIso_derivedAdjunction_unit_app_of_isProperMap
    (hf : _root_.IsProperMap (f : X → Y)) (hs : Function.Surjective (f : X → Y))
    (K : DerivedCategory.Plus (Sheaf (Opens.grothendieckTopology
      (locallyQuasiCompactHausdorffToTop.obj Y)) AddCommGrpCat.{u})) :
    IsIso ((derivedAdjunction (cechSpace f) Y
      (cechSpaceAugmentation f)).unit.app K) :=
  isIso_derivedAdjunction_unit_app_of_isHypercovering
    (isHypercovering_cechNerve_of_isProperMap f hf hs) K

/-- Vbis.4.1.6, 4.1.10: a proper surjective map is of cohomological `2`-descent: `a^*` is an
equivalence from `D⁺(Y)` to the complexes on the Čech nerve with cartesian cohomology sheaves, and
`Ra_*` is its inverse. The spaces are Hausdorff and locally compact. -/
theorem derivedInverseImage_equivalence_of_isProperMap
    (hf : _root_.IsProperMap (f : X → Y)) (hs : Function.Surjective (f : X → Y)) :
    ∃ e : DerivedCategory.Plus (Sheaf (Opens.grothendieckTopology
          (locallyQuasiCompactHausdorffToTop.obj Y)) AddCommGrpCat.{u}) ≌
            (cartesianPlus (cechSpace f)).FullSubcategory,
        e.functor = (cartesianPlus (cechSpace f)).lift
          (abelianInverseImage (cechSpace f) Y (cechSpaceAugmentation f)).mapDerivedCategoryPlus
          (cartesianPlus_mapDerivedCategoryPlus_obj (cechSpace f) Y (cechSpaceAugmentation f)) ∧
        e.inverse = (cartesianPlus (cechSpace f)).ι ⋙
          (abelianDirectImage (cechSpace f) Y (cechSpaceAugmentation f)).rightDerivedFunctorPlus :=
  (derivedInverseImage_equivalence (isHypercovering_cechNerve_of_isProperMap f hf hs)).2

end

end Spaces

section AlgebraicSpaces

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory.SimplicialSiteSituation.Augmentation

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

local instance : HasFiniteLimits (AlgebraicSpaces B S hS) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

instance : (properSurjective B S hS).ContainsIdentities :=
  ⟨fun _ => ⟨isProper_of_isIso B S hS _, isSurjective_of_isIso B S hS _⟩⟩

variable {B S hS} {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Vbis.4.3.2: the Čech nerve of a proper surjective map of algebraic spaces is a proper
hypercovering. -/
theorem isProperHypercovering_cechNerve (hf : properSurjective B S hS f) :
    IsProperHypercovering B S hS (Arrow.mk f).augmentedCechNerve :=
  isHypercovering_augmentedCechNerve _ _ hf

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] HasDerivedCategory.standard
  additive_totalInverseImageAb_etaleAugmentation
  preservesFiniteLimits_totalInverseImageAb_etaleAugmentation
  preservesFiniteColimits_totalInverseImageAb_etaleAugmentation
  additive_abelianTotalPushforward_etaleAugmentation

/-- Vbis.4.3.2: a proper surjective map `f : X → Y` of algebraic spaces over `S` (so also of
schemes) is of cohomological `2`-descent for torsion étale sheaves: `a^*` is an equivalence between
the complexes in `D⁺(Y_ét)` with torsion cohomology and those on the Čech nerve of `f` with
cartesian torsion cohomology. SGA has schemes; proper surjective maps are stable under base change,
so the descent is universal. -/
noncomputable def derivedPlusTorsionEquivalenceOfProperSurjective
    (hf : properSurjective B S hS f) :
    ((DerivedCategoryB.derivedCategoryB
      (Stacks.Torsion.torsionSheafProperty.{u + 1, u + 1, u + 1}
        (SpacesEtale.topology B S hS Y))).inverseImage
          DerivedCategory.Plus.ι).FullSubcategory ≌
      ((DerivedCategoryB.derivedCategoryB
        (cartesianTorsionAbSheaf (etaleSituation (Arrow.mk f).augmentedCechNerve))).inverseImage
          DerivedCategory.Plus.ι).FullSubcategory :=
  derivedPlusTorsionEquivalenceOfIsProperHypercovering (isProperHypercovering_cechNerve f hf)

/-- Vbis.4.3.2: a proper surjective map of algebraic spaces is of cohomological `1`-descent for
torsion étale sheaves: `K → Ra_* a^* K` is an isomorphism for `K ∈ D⁺(Y_ét)` with torsion
cohomology, `a` being the augmentation of the Čech nerve. -/
theorem isIso_etaleAugmentation_unit_of_properSurjective
    (hf : properSurjective B S hS f)
    (K : DerivedCategory.Plus (Sheaf (SpacesEtale.topology B S hS Y) AddCommGrpCat.{u + 1}))
    (hK : ∀ i : ℤ, Stacks.Torsion.torsionSheafProperty _
      ((DerivedCategory.homologyFunctor _ i).obj (DerivedCategory.Plus.ι.obj K))) :
    IsIso ((abelianTotalAdjunction (etaleSituation (Arrow.mk f).augmentedCechNerve) _ _
      (etaleAugmentation (Arrow.mk f).augmentedCechNerve)).rightDerivedFunctorPlus.unit.app K) :=
  isIso_abelianTotalAdjunction_rightDerivedFunctorPlus_unit_app
    (isProperHypercovering_cechNerve f hf) K hK

end AlgebraicSpaces

end SGA.SGA4.ExposeVbis
