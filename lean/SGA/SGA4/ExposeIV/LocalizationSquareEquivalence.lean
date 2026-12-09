/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.LocalizationSquare
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# SGA 4, Exposé IV, 5.11 as an equivalence of categories

Let `f : E' → E` be a morphism of topoi, `X` an object of `E` and `X' = f^* X`. SGA's 5.11 says
that, for every topos `F`, the functor `k ↦ (f_{/X} ∘ k, j_{X'} ∘ k, α ∗ k)` from `Homtop(F, E'/X')`
to the category of triples `(g₁ : F → E/X, g₂ : F → E', β : j_X ∘ g₁ ≅ f ∘ g₂)` is an equivalence.

* `localizationSquareFunctor`: this functor, on the opposite categories, with values in the
  categorical pullback (mathlib's `CategoricalPullback`) of the two functors `h ↦ h^* ∘ j_X^*` and
  `g ↦ g^* ∘ f^*` to `E ⥤ F` (`sliceLeg`, `baseLeg`). An arrow `k ⟶ k'` of morphisms of topoi is a
  transformation of the direct images, that is one of the inverse images in the other direction
  (IV 3.2.1, `MorphismOfTopoi.fullyFaithfulInverseImageFunctor`), so this is SGA's category of
  triples, up to the passage to inverse images.
* `isEquivalence_localizationSquareFunctor`: **5.11**, it is an equivalence: faithful and full by
  the second part of `LocalizationSquare` (`existsUnique_of_localizationSquare`), essentially
  surjective by the first (`exists_morphism_of_localizationSquare`).
* `inverseImage_id_hcomp`: the inverse image of `id ⋆ t` is `t^*` whiskered (from mathlib's
  `conjugateEquiv_whiskerLeft`).
-/

universe w u u' u''

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

/-- The inverse image of `id_{f'} ⋆ t` is `f'^*` whiskered with the inverse image of `t`. -/
lemma inverseImage_id_hcomp {E : Type*} [Category E] {F : Type*} [Category F] {G : Type*}
    [Category G] {f g : MorphismOfTopoi E F} (f' : MorphismOfTopoi F G)
    (t : TwoMorphismOfTopoi f g) :
    ((TwoMorphismOfTopoi.id f').hcomp t).inverseImage =
      Functor.whiskerLeft f'.inverseImage t.inverseImage := by
  rw [TwoMorphismOfTopoi.id_hcomp]
  change (conjugateEquiv (f'.adj.comp f.adj) (f'.adj.comp g.adj)).symm _ = _
  rw [Equiv.symm_apply_eq, conjugateEquiv_whiskerLeft]
  exact congrArg (fun s : f.pushforward ⟶ g.pushforward ↦ Functor.whiskerRight s f'.pushforward)
    ((conjugateEquiv f.adj g.adj).apply_symm_apply (show f.pushforward ⟶ g.pushforward from t)).symm

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']
  {F : Type u''} [Category.{w} F] [IsTopos F] (f : MorphismOfTopoi E' E) (X : E)

variable (F) in
/-- `h ↦ h^* ∘ j_X^*`: the inverse image of `j_X ∘ h`, on `Homtop(F, E/X)ᵒᵖ`. -/
noncomputable def sliceLeg : (MorphismOfTopoi F (Over X))ᵒᵖ ⥤ (E ⥤ F) :=
  MorphismOfTopoi.inverseImageFunctor F (Over X) ⋙
    (Functor.whiskeringLeft E (Over X) F).obj (Over.star X)

variable (F) in
/-- `g ↦ g^* ∘ f^*`: the inverse image of `f ∘ g`, on `Homtop(F, E')ᵒᵖ`. -/
noncomputable def baseLeg : (MorphismOfTopoi F E')ᵒᵖ ⥤ (E ⥤ F) :=
  MorphismOfTopoi.inverseImageFunctor F E' ⋙
    (Functor.whiskeringLeft E E' F).obj f.inverseImage

variable (F) in
/-- The functor of IV.5.11, on the opposite categories: `k : F → E'/X'` goes to `f_{/X} ∘ k`,
`j_{X'} ∘ k` and the isomorphism of the composites to `E` given by the square 5.10.1. -/
noncomputable def localizationSquareFunctor :
    (MorphismOfTopoi F (Over (f.inverseImage.obj X)))ᵒᵖ ⥤
      CategoricalPullback (sliceLeg F X) (baseLeg F f) where
  obj k :=
    { fst := Opposite.op ((inducedMorphism f X).comp k.unop)
      snd := Opposite.op ((localizationMorphism (f.inverseImage.obj X)).comp k.unop)
      iso := Functor.isoWhiskerRight (inducedMorphismSquare f X) k.unop.inverseImage }
  map {k k'} φ :=
    { fst := Quiver.Hom.op ((TwoMorphismOfTopoi.id (inducedMorphism f X)).hcomp φ.unop)
      snd := Quiver.Hom.op
        ((TwoMorphismOfTopoi.id (localizationMorphism (f.inverseImage.obj X))).hcomp φ.unop)
      w := by
        ext Y
        simp only [sliceLeg, baseLeg, Functor.comp_map, MorphismOfTopoi.inverseImageFunctor_map,
          Quiver.Hom.unop_op, inverseImage_id_hcomp, Functor.isoWhiskerRight_hom]
        exact (φ.unop.inverseImage.naturality _).symm }
  map_id k := by
    ext
    · exact Quiver.Hom.unop_inj (TwoMorphismOfTopoi.hcomp_id_id _ _)
    · exact Quiver.Hom.unop_inj (TwoMorphismOfTopoi.hcomp_id_id _ _)
  map_comp φ ψ := by
    ext
    · refine Quiver.Hom.unop_inj ?_
      change (TwoMorphismOfTopoi.id _).hcomp (ψ.unop.vcomp φ.unop) =
        ((TwoMorphismOfTopoi.id _).hcomp ψ.unop).vcomp ((TwoMorphismOfTopoi.id _).hcomp φ.unop)
      rw [← TwoMorphismOfTopoi.hcomp_vcomp, TwoMorphismOfTopoi.id_vcomp]
    · refine Quiver.Hom.unop_inj ?_
      change (TwoMorphismOfTopoi.id _).hcomp (ψ.unop.vcomp φ.unop) =
        ((TwoMorphismOfTopoi.id _).hcomp ψ.unop).vcomp ((TwoMorphismOfTopoi.id _).hcomp φ.unop)
      rw [← TwoMorphismOfTopoi.hcomp_vcomp, TwoMorphismOfTopoi.id_vcomp]

omit [IsTopos E] [IsTopos F] in
/-- A 2-morphism of topoi is determined by its inverse image. -/
lemma inverseImage_injective {f₁ f₂ : MorphismOfTopoi F E} :
    Function.Injective (TwoMorphismOfTopoi.inverseImage (f := f₁) (g := f₂)) :=
  (conjugateEquiv f₁.adj f₂.adj).symm.injective

omit [IsTopos F] in
/-- The compatibility in 5.11 of two arrows between the composites, written with inverse images. -/
lemma localizationSquare_compat {k k' : MorphismOfTopoi F (Over (f.inverseImage.obj X))}
    (c : k.inverseImage ⟶ k'.inverseImage) (Y : E) :
    (Functor.whiskerLeft (Over.post f.inverseImage) c).app ((Over.star X).obj Y) ≫
        k'.inverseImage.map ((inducedMorphismSquare f X).hom.app Y) =
      k.inverseImage.map ((inducedMorphismSquare f X).hom.app Y) ≫
        (Functor.whiskerLeft (Over.star (f.inverseImage.obj X)) c).app (f.inverseImage.obj Y) :=
  (c.naturality _).symm

instance : (localizationSquareFunctor F f X).Faithful where
  map_injective {k k'} φ φ' h := by
    have := k.unop.preservesFiniteLimits
    have := k'.unop.preservesFiniteLimits
    have h₁ := congrArg (fun m ↦ m.fst.unop.inverseImage) h
    have h₂ := congrArg (fun m ↦ m.snd.unop.inverseImage) h
    simp only [localizationSquareFunctor, Quiver.Hom.unop_op, inverseImage_id_hcomp] at h₁ h₂
    have e := (existsUnique_of_localizationSquare f X k.unop.inverseImage k'.unop.inverseImage
      _ _ (localizationSquare_compat f X φ.unop.inverseImage)).unique ⟨rfl, rfl⟩ ⟨h₂.symm, h₁.symm⟩
    exact Quiver.Hom.unop_inj (inverseImage_injective e)

instance : (localizationSquareFunctor F f X).Full where
  map_surjective {k k'} m := by
    have := k.unop.preservesFiniteLimits
    have := k'.unop.preservesFiniteLimits
    have hw := m.w
    obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := existsUnique_of_localizationSquare f X k.unop.inverseImage
      k'.unop.inverseImage m.snd.unop.inverseImage m.fst.unop.inverseImage (fun Y ↦ by
        have := congrArg (fun t ↦ NatTrans.app t Y) hw
        exact this)
    refine ⟨(MorphismOfTopoi.fullyFaithfulInverseImageFunctor F _).preimage c, ?_⟩
    have hp : ((MorphismOfTopoi.fullyFaithfulInverseImageFunctor F _).preimage c).unop.inverseImage
        = c := (MorphismOfTopoi.fullyFaithfulInverseImageFunctor F _).map_preimage c
    ext
    · refine Quiver.Hom.unop_inj (inverseImage_injective ?_)
      change ((TwoMorphismOfTopoi.id _).hcomp _).inverseImage = _
      rw [inverseImage_id_hcomp, hp]
      exact hc₂
    · refine Quiver.Hom.unop_inj (inverseImage_injective ?_)
      change ((TwoMorphismOfTopoi.id _).hcomp _).inverseImage = _
      rw [inverseImage_id_hcomp, hp]
      exact hc₁

instance : (localizationSquareFunctor F f X).EssSurj where
  mem_essImage P := by
    obtain ⟨k, a, b, hab⟩ :=
      exists_morphism_of_localizationSquare f X P.snd.unop P.fst.unop P.iso.symm
    let FF := MorphismOfTopoi.fullyFaithfulInverseImageFunctor F (Over X)
    let FF' := MorphismOfTopoi.fullyFaithfulInverseImageFunctor F E'
    let eₗ := FF.preimageIso (X := Opposite.op ((inducedMorphism f X).comp k)) (Y := P.fst) b
    let eᵣ := FF'.preimageIso
      (X := Opposite.op ((localizationMorphism (f.inverseImage.obj X)).comp k)) (Y := P.snd) a
    have h1 : (MorphismOfTopoi.inverseImageFunctor F (Over X)).map eₗ.hom = b.hom :=
      FF.map_preimage _
    have h2 : (MorphismOfTopoi.inverseImageFunctor F E').map eᵣ.hom = a.hom :=
      FF'.map_preimage _
    refine ⟨Opposite.op k, ⟨CategoricalPullback.mkIso eₗ eᵣ ?_⟩⟩
    ext Y
    change ((MorphismOfTopoi.inverseImageFunctor F (Over X)).map eₗ.hom).app ((Over.star X).obj Y) ≫
        P.iso.hom.app Y =
      k.inverseImage.map ((inducedMorphismSquare f X).hom.app Y) ≫
        ((MorphismOfTopoi.inverseImageFunctor F E').map eᵣ.hom).app (f.inverseImage.obj Y)
    rw [h1, h2]
    exact (Iso.eq_comp_inv (P.iso.app Y)).mp ((hab Y).trans (Category.assoc _ _ _).symm)

/-- **IV.5.11**: the square 5.10.1 is 2-cartesian. For every topos `F`, the functor
`k ↦ (f_{/X} ∘ k, j_{X'} ∘ k, α ∗ k)` from the morphisms `F → E'/X'` to the triples of a morphism
`F → E/X`, a morphism `F → E'` and an isomorphism of the two composites `F → E` is an equivalence
of categories. Here on the opposite categories, with the triples described by their inverse images
(`CategoricalPullback (sliceLeg F X) (baseLeg F f)`); arrows of morphisms of topoi are
transformations of the direct images, which are the transformations of the inverse images in the
other direction (IV 3.2.1, `fullyFaithfulInverseImageFunctor`). -/
instance isEquivalence_localizationSquareFunctor :
    (localizationSquareFunctor F f X).IsEquivalence where

end SGA.SGA4.ExposeIV
