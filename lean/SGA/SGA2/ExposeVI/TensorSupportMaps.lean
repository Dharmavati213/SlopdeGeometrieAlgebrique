/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.TensorSupportObjectSequence
import SGA.SGA2.ExposeVI.ModuleSupportObjectSequence

/-!
# SGA 2, Exposé VI, 1.7: the maps of the exact sequence (1.7.2)

The sequence (1.7.2) is obtained from (1.7.1) by tensoring with `F`. `TensorSupportObjectSequence` proves
that a sequence with the terms of (1.7.2) is exact. Here its maps are shown to be the maps of (1.7.1)
tensored with the identity of `F`:

* `moduleNestedTensorSupportInclusion_eq`, `moduleNestedTensorSupportRestriction_eq`;
* `tensorSupportObjectSequence_shortExact`: (1.7.2) with these maps.

It also contains the functoriality and the symmetry of the tensor product of sheaves of modules on a site:
`moduleSheafTensorMap_one`, `moduleSheafTensorMap_mul`, `sheafTensorFlip`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false

section Site

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (S : Sheaf J CommRingCat.{u})

/-- The tensor product of two identities is the identity. -/
theorem moduleSheafTensorMap_one (M F : SheafOfModules.{u} (commRingSheafToRing J S)) :
    moduleSheafTensorMap J S (𝟙 M) (𝟙 F) = 𝟙 (moduleSheafTensor J S M F) :=
  (congrArg _ (MonoidalCategory.id_tensorHom_id (C := PresheafOfModules (S.obj ⋙ forget₂ CommRingCat RingCat))
    M.val F.val)).trans (CategoryTheory.Functor.map_id _ _)

/-- The tensor product of maps is compatible with composition. -/
@[reassoc]
theorem moduleSheafTensorMap_mul
    {M N P E F G : SheafOfModules.{u} (commRingSheafToRing J S)}
    (a : M ⟶ N) (b : N ⟶ P) (f : E ⟶ F) (g : F ⟶ G) :
    moduleSheafTensorMap J S a f ≫ moduleSheafTensorMap J S b g =
      moduleSheafTensorMap J S (a ≫ b) (f ≫ g) :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _
    (MonoidalCategory.tensorHom_comp_tensorHom
      (C := PresheafOfModules (S.obj ⋙ forget₂ CommRingCat RingCat)) a.val f.val b.val g.val))

/-- The symmetry `M ⊗ F ≅ F ⊗ M`. -/
def sheafTensorFlip (M F : SheafOfModules.{u} (commRingSheafToRing J S)) :
    moduleSheafTensor J S M F ≅ moduleSheafTensor J S F M :=
  (PresheafOfModules.sheafification (𝟙 (commRingSheafToRing J S).obj)).mapIso
    (BraidedCategory.braiding (C := PresheafOfModules (S.obj ⋙ forget₂ CommRingCat RingCat)) M.val F.val)

/-- The symmetry is natural in both factors. -/
@[reassoc]
theorem sheafTensorFlip_naturality {M N E F : SheafOfModules.{u} (commRingSheafToRing J S)}
    (a : M ⟶ N) (b : E ⟶ F) :
    moduleSheafTensorMap J S a b ≫ (sheafTensorFlip J S N F).hom =
      (sheafTensorFlip J S M E).hom ≫ moduleSheafTensorMap J S b a :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg _
    (BraidedCategory.braiding_naturality
      (C := PresheafOfModules (S.obj ⋙ forget₂ CommRingCat RingCat)) a.val b.val)).trans
    (CategoryTheory.Functor.map_comp _ _ _))

/-- The correspondence between maps `M ⊗ F ⟶ G` and maps `M ⟶ ℋom(F, G)` is natural in `M`. -/
private theorem tensorHomEquiv_map_left
    {M N : SheafOfModules.{u} (commRingSheafToRing J S)} (a : M ⟶ N)
    (F G : SheafOfModules.{u} (commRingSheafToRing J S)) (φ : moduleSheafTensor J S N F ⟶ G) :
    moduleSheafTensorHomEquiv J S M F G (moduleSheafTensorMap J S a (𝟙 F) ≫ φ) =
      a ≫ moduleSheafTensorHomEquiv J S N F G φ := by
  apply SheafOfModules.hom_ext
  change presheafTensorCurry (R := S.obj) (M := M.val) (F := F.val) (G := G.val)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (commRingSheafToRing J S).obj)).homEquiv
        _ G ((PresheafOfModules.sheafification (𝟙 (commRingSheafToRing J S).obj)).map
          (PresheafOfModules.Monoidal.tensorHom (R := S.obj) a.val (𝟙 F.val)) ≫ φ)) = _
  rw [Adjunction.homEquiv_naturality_left]
  ext U m
  apply moduleLocalHom_ext
  intro V x
  exact congrArg (fun z ↦ ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (commRingSheafToRing J S).obj)).homEquiv _ G φ).app (op V.left)
      (z ⊗ₜ[S.obj.obj (op V.left)] x)) (PresheafOfModules.naturality_apply a.val V.hom.op m)

end Site

variable {X : TopCat.{u}} (S : Sheaf CommRingCat.{u} X)
  (F : SheafOfModules.{u} (commRingSheafToRing (Opens.grothendieckTopology X) S))
  (W : ExposeI.LocallyClosedIn X) (T : Closeds W.asSet)

local notation "R" => commRingSheafToRing (Opens.grothendieckTopology X) S

private theorem tensorSupportHomEquiv_map (W₁ W₂ : ExposeI.LocallyClosedIn X)
    (a : moduleLocallyClosedSupport R W₁ ⟶ moduleLocallyClosedSupport R W₂) (G : SheafOfModules.{u} R)
    (φ : moduleSheafTensor (Opens.grothendieckTopology X) S (moduleLocallyClosedSupport R W₂) F ⟶ G) :
    locallyClosedTensorSupportHomEquiv S F G W₁
        (moduleSheafTensorMap (Opens.grothendieckTopology X) S a (𝟙 F) ≫ φ) =
      moduleLocallyClosedSupportHomEquiv R W₁ _
        (a ≫ moduleSheafTensorHomEquiv (Opens.grothendieckTopology X) S _ F G φ) :=
  congrArg (moduleLocallyClosedSupportHomEquiv R W₁ _)
    (tensorHomEquiv_map_left (Opens.grothendieckTopology X) S a F G φ)

set_option maxRecDepth 4000 in
-- the two descriptions of the sections are equal only after unfolding
private theorem inclusion_comp_eq (G : SheafOfModules.{u} R)
    (φ : moduleSheafTensor (Opens.grothendieckTopology X) S (moduleLocallyClosedSupport R W) F ⟶ G) :
    moduleNestedTensorSupportInclusion S F W T ≫ φ =
      moduleSheafTensorMap (Opens.grothendieckTopology X) S (moduleNestedSupportObjectInclusion R W T)
        (𝟙 F) ≫ φ := by
  have h1 := moduleNestedTensorSupportInclusion_sections S F W T φ
  have h2 := tensorSupportHomEquiv_map S F _ _ (moduleNestedSupportObjectInclusion R W T) G φ
  have h3 := moduleNestedSupportObjectInclusion_sections R W T
    (moduleSheafTensorHomEquiv (Opens.grothendieckTopology X) S _ F G φ)
  apply (locallyClosedTensorSupportHomEquiv S F G _).injective
  exact h1.trans (h2.trans h3).symm

set_option maxRecDepth 4000 in
-- the two descriptions of the sections are equal only after unfolding
private theorem restriction_comp_eq (G : SheafOfModules.{u} R)
    (φ : moduleSheafTensor (Opens.grothendieckTopology X) S
      (moduleLocallyClosedSupport R
        (ExposeI.nestedClosedSupportWitness W (ExposeI.nestedClosedSubspace W T))) F ⟶ G) :
    moduleNestedTensorSupportRestriction S F W T ≫ φ =
      moduleSheafTensorMap (Opens.grothendieckTopology X) S (moduleNestedSupportObjectRestriction R W T)
        (𝟙 F) ≫ φ := by
  have h1 := moduleNestedTensorSupportRestriction_sections S F W T φ
  have h2 := tensorSupportHomEquiv_map S F _ _ (moduleNestedSupportObjectRestriction R W T) G φ
  have h3 := moduleNestedSupportObjectRestriction_sections R W T
    (moduleSheafTensorHomEquiv (Opens.grothendieckTopology X) S _ F G φ)
  apply (locallyClosedTensorSupportHomEquiv S F G _).injective
  exact h1.trans (h2.trans h3).symm

/-- The first map of (1.7.2) is the first map of (1.7.1) tensored with `F`. -/
theorem moduleNestedTensorSupportInclusion_eq :
    moduleNestedTensorSupportInclusion S F W T =
      moduleSheafTensorMap (Opens.grothendieckTopology X) S (moduleNestedSupportObjectInclusion R W T)
        (𝟙 F) :=
  (Category.comp_id _).symm.trans ((inclusion_comp_eq S F W T _ (𝟙 _)).trans (Category.comp_id _))

/-- The second map of (1.7.2) is the second map of (1.7.1) tensored with `F`. -/
theorem moduleNestedTensorSupportRestriction_eq :
    moduleNestedTensorSupportRestriction S F W T =
      moduleSheafTensorMap (Opens.grothendieckTopology X) S (moduleNestedSupportObjectRestriction R W T)
        (𝟙 F) :=
  (Category.comp_id _).symm.trans ((restriction_comp_eq S F W T _ (𝟙 _)).trans (Category.comp_id _))

/-- VI.1.7.2: the sequence `0 → 𝒪_{X,Z''} ⊗ F → 𝒪_{X,Z} ⊗ F → 𝒪_{X,Z'} ⊗ F → 0` deduced from (1.7.1) by
tensoring with `F` is exact. SGA writes `F` on the left; see `sheafTensorFlip`. -/
theorem tensorSupportObjectSequence_shortExact :
    ∃ w, (ShortComplex.mk
      (moduleSheafTensorMap (Opens.grothendieckTopology X) S (moduleNestedSupportObjectInclusion R W T)
        (𝟙 F))
      (moduleSheafTensorMap (Opens.grothendieckTopology X) S (moduleNestedSupportObjectRestriction R W T)
        (𝟙 F)) w).ShortExact := by
  rw [← moduleNestedTensorSupportInclusion_eq, ← moduleNestedTensorSupportRestriction_eq]
  exact ⟨(moduleNestedTensorSupportSequence S F W T).zero,
    moduleNestedTensorSupportSequence_shortExact S F W T⟩

end SGA.SGA2.ExposeVI
