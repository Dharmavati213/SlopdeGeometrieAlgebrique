/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.PresheafToposPoints
import SGA.SGA4.ExposeIV.PresheafMorphisms

/-!
# SGA 4, Exposé IV, 4.6.3.2: when are all morphisms `Ĉ → Ĉ'` given by functors?

Let `C`, `C'` be small categories. 4.6.2.2 is the embedding `i : C' ⥤ Points(Ĉ')`,
`c' ↦ (F ↦ F(c'))` (`pointsEmbedding`), fully faithful by Yoneda (`fullyFaithfulPointsEmbedding`).

* `whiskeringRightEmbeddingCompIso`: 4.6.3.2. The functor `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')` of 4.6.2.1
  is the composite of `F ↦ i ∘ F` with the equivalence `Hom(C, Points(Ĉ')) ≌ Homtop(Ĉ, Ĉ')` of
  4.6.3.1.
* `isEquivalence_presheafMorphismFunctor_iff`: hence 4.6.2.1 is an equivalence if and only if `C`
  is empty or `i` is essentially surjective. (It is not, for `C' = ℕᵒᵖ`: `PunctualPoints`.)
-/

universe w

open CategoryTheory Limits Opposite
open MorphismOfTopoi (inverseImageFunctor fullyFaithfulInverseImageFunctor)

namespace SGA.SGA4.ExposeIV

variable {C : Type w} [SmallCategory C] {C' : Type w} [SmallCategory C']

variable (C') in
/-- **IV 4.6.2.2**: the canonical embedding `i : C' ⥤ Points(Ĉ')`, `c' ↦ (F ↦ F(c'))`. -/
noncomputable abbrev pointsEmbedding : C' ⥤ MorphismOfTopoi (Type w) (C'ᵒᵖ ⥤ Type w) :=
  pointsOfMorphism (MorphismOfTopoi.id (C'ᵒᵖ ⥤ Type w))

/-- The inverse image of the morphism of topoi defined by `F ⋙ i` is `F^*`. -/
noncomputable def pointsInverseImageCompEmbeddingIso (F : C ⥤ C') :
    (pointsInverseImage (C'ᵒᵖ ⥤ Type w)).obj (op (F ⋙ pointsEmbedding C')) ≅
      (presheafMorphism F).inverseImage :=
  NatIso.ofComponents (fun e ↦ NatIso.ofComponents
    (fun (c : Cᵒᵖ) ↦ Iso.refl (e.obj (op (F.obj c.unop)))) fun {c c' : Cᵒᵖ} (a : c ⟶ c') ↦ by
      have h := congr_app (inverseImageFunctor_map_pointsOfMorphism_map
        (MorphismOfTopoi.id (C'ᵒᵖ ⥤ Type w)) (F.map a.unop)) e
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact h) fun g ↦ by
    ext c
    rfl

/-- **IV 4.6.3.2**: the morphism of topoi defined by `F ⋙ i` is the morphism `F̂` of 4.6.2.1. -/
noncomputable def morphismOfPointsCompEmbeddingIso (F : C ⥤ C') :
    morphismOfPoints (F ⋙ pointsEmbedding C') ≅ presheafMorphism F :=
  ((fullyFaithfulInverseImageFunctor _ _).preimageIso (X := op (presheafMorphism F))
    (Y := op (morphismOfPoints (F ⋙ pointsEmbedding C')))
    (pointsInverseImageCompEmbeddingIso F).symm).unop


lemma inverseImageFunctor_map_morphismOfPointsCompEmbeddingIso_hom (F : C ⥤ C') :
    (inverseImageFunctor _ _).map (morphismOfPointsCompEmbeddingIso F).hom.op =
      (pointsInverseImageCompEmbeddingIso F).inv :=
  (fullyFaithfulInverseImageFunctor _ _).map_preimage (X := op (presheafMorphism F))
    (Y := op (morphismOfPoints (F ⋙ pointsEmbedding C'))) _

lemma pointsInverseImage_map_whiskerRight_app_app {F G : C ⥤ C'} (u : F ⟶ G)
    (e : C'ᵒᵖ ⥤ Type w) (c : Cᵒᵖ) :
    (((pointsInverseImage (C'ᵒᵖ ⥤ Type w)).map
      (Functor.whiskerRight u (pointsEmbedding C')).op).app e).app c = e.map (u.app c.unop).op :=
  congr_app (inverseImageFunctor_map_pointsOfMorphism_map
    (MorphismOfTopoi.id (C'ᵒᵖ ⥤ Type w)) (u.app c.unop)) e

variable (C C') in
/-- **IV 4.6.3.2**: the composite of `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')` (4.6.2.1) with the equivalence
4.6.3.1 is `F ↦ i ∘ F`. -/
noncomputable def whiskeringRightEmbeddingCompIso :
    (Functor.whiskeringRight C C' _).obj (pointsEmbedding C') ⋙
        morphismOfPointsFunctor C (C'ᵒᵖ ⥤ Type w) ≅ presheafMorphismFunctor :=
  NatIso.ofComponents morphismOfPointsCompEmbeddingIso fun {F G} u ↦ by
    refine Quiver.Hom.op_inj ((fullyFaithfulInverseImageFunctor _ _).map_injective ?_)
    rw [op_comp, op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have h1 := inverseImageFunctor_map_morphismOfPointsCompEmbeddingIso_hom G
    have h2 := inverseImageFunctor_map_morphismOfPointsFunctor_map
      (Functor.whiskerRight u (pointsEmbedding C'))
    have h3 := presheafMorphismMap_op u
    have h4 := inverseImageFunctor_map_morphismOfPointsCompEmbeddingIso_hom F
    refine (congrArg₂ (· ≫ ·) h1 h2).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) h3 h4).symm)
    refine NatTrans.ext (funext fun e ↦ NatTrans.ext (funext fun c ↦ ?_))
    exact (Category.id_comp _).trans
      ((pointsInverseImage_map_whiskerRight_app_app u e c).trans (Category.comp_id _).symm)


/-- Yoneda for the evaluation functors: a transformation `ev_{c'} ⟶ ev_c` of functors on `Ĉ'` is
`e ↦ e(a)` for the arrow `a = θ(yoneda c')(𝟙)`. -/
lemma map_app_yoneda_id {c c' : C'}
    (θ : (evaluation C'ᵒᵖ (Type w)).obj (op c') ⟶ (evaluation C'ᵒᵖ (Type w)).obj (op c))
    (e : C'ᵒᵖ ⥤ Type w) (x : e.obj (op c')) :
    e.map (θ.app (yoneda.obj c') (𝟙 c')).op x = θ.app e x := by
  have h := NatTrans.naturality_apply θ (yonedaEquiv.symm x) (𝟙 c')
  have h1 : (yonedaEquiv.symm x).app (op c') (𝟙 c') = x := by
    change e.map (𝟙 c').op x = x
    simp
  simp only [evaluation_obj_map] at h
  rw [h1] at h
  exact h.symm

/-- The inverse image of the point `i(c')` is the evaluation at `c'`. -/
noncomputable def pointsEmbeddingInverseImageIso (c' : C') :
    ((pointsEmbedding C').obj c').inverseImage ≅ (evaluation C'ᵒᵖ (Type w)).obj (op c') :=
  Iso.refl _

/-- The arrow `c ⟶ c'` defined by a morphism of points `i(c) ⟶ i(c')`. -/
noncomputable def pointsEmbeddingPreimage {c c' : C'}
    (t : (pointsEmbedding C').obj c ⟶ (pointsEmbedding C').obj c') : c ⟶ c' :=
  ((pointsEmbeddingInverseImageIso c').inv ≫ (inverseImageFunctor _ _).map t.op ≫
    (pointsEmbeddingInverseImageIso c).hom).app (yoneda.obj c') (𝟙 c')

variable (C') in
/-- **IV 4.6.2.2**: the embedding `i : C' ⥤ Points(Ĉ')` is fully faithful (Yoneda). -/
noncomputable def fullyFaithfulPointsEmbedding : (pointsEmbedding C').FullyFaithful where
  preimage t := pointsEmbeddingPreimage t
  map_preimage {c c'} t := by
    refine Quiver.Hom.op_inj ((fullyFaithfulInverseImageFunctor _ _).map_injective ?_)
    refine (inverseImageFunctor_map_pointsOfMorphism_map (MorphismOfTopoi.id (C'ᵒᵖ ⥤ Type w))
      (pointsEmbeddingPreimage t)).trans ?_
    refine NatTrans.ext (funext fun e ↦ ?_)
    have h := map_app_yoneda_id ((pointsEmbeddingInverseImageIso c').inv ≫
      (inverseImageFunctor _ _).map t.op ≫ (pointsEmbeddingInverseImageIso c).hom) e
    ext x
    exact h x
  preimage_map {c c'} a := by
    have h := congr_app (inverseImageFunctor_map_pointsOfMorphism_map
      (MorphismOfTopoi.id (C'ᵒᵖ ⥤ Type w)) a) (yoneda.obj c')
    have h' := ConcreteCategory.congr_hom h (𝟙 c')
    simp only [pointsEmbeddingPreimage, pointsEmbeddingInverseImageIso, Iso.refl_inv, Iso.refl_hom]
    refine h'.trans ?_
    change a ≫ 𝟙 c' = a
    exact Category.comp_id a

/-- **IV 4.6.3**, after 4.6.3.2: `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')` (4.6.2.1) is an equivalence if and
only if `C` is empty or `i : C' ⥤ Points(Ĉ')` (4.6.2.2) is essentially surjective. -/
theorem isEquivalence_presheafMorphismFunctor_iff :
    (presheafMorphismFunctor (C := C) (C' := C')).IsEquivalence ↔
      IsEmpty C ∨ (pointsEmbedding C').EssSurj := by
  let W := (Functor.whiskeringRight C C' (MorphismOfTopoi (Type w) (C'ᵒᵖ ⥤ Type w))).obj
    (pointsEmbedding C')
  have hW : W.FullyFaithful := (fullyFaithfulPointsEmbedding C').whiskeringRight C
  have : W.Full := hW.full
  have : W.Faithful := hW.faithful
  have hiff : (presheafMorphismFunctor (C := C) (C' := C')).IsEquivalence ↔ W.EssSurj := by
    rw [← Functor.isEquivalence_iff_of_iso (whiskeringRightEmbeddingCompIso C C')]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : W.IsEquivalence := Functor.isEquivalence_of_comp_right W
        (morphismOfPointsFunctor C (C'ᵒᵖ ⥤ Type w))
      infer_instance
    · have : W.IsEquivalence := { }
      infer_instance
  rw [hiff]
  constructor
  · intro h
    by_cases hC : IsEmpty C
    · exact Or.inl hC
    · obtain ⟨c₀⟩ := not_isEmpty_iff.mp hC
      refine Or.inr ⟨fun P ↦ ?_⟩
      obtain ⟨F, ⟨e⟩⟩ := h.mem_essImage ((Functor.const C).obj P)
      exact ⟨F.obj c₀, ⟨e.app c₀⟩⟩
  · rintro (hC | hi)
    · let F : C ⥤ C' :=
        { obj := fun c ↦ isEmptyElim c, map := fun {c} ↦ isEmptyElim c,
          map_id := fun c ↦ isEmptyElim c, map_comp := fun {c} ↦ isEmptyElim c }
      exact ⟨fun p ↦ ⟨F, ⟨NatIso.ofComponents (fun c ↦ isEmptyElim c) fun {c} ↦ isEmptyElim c⟩⟩⟩
    · have : (pointsEmbedding C').Full := (fullyFaithfulPointsEmbedding C').full
      have : (pointsEmbedding C').Faithful := (fullyFaithfulPointsEmbedding C').faithful
      have : (pointsEmbedding C').IsEquivalence := { }
      refine ⟨fun p ↦ ⟨p ⋙ (pointsEmbedding C').asEquivalence.inverse,
        ⟨Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft p (pointsEmbedding C').asEquivalence.counitIso ≪≫
          Functor.rightUnitor p⟩⟩⟩

end SGA.SGA4.ExposeIV
