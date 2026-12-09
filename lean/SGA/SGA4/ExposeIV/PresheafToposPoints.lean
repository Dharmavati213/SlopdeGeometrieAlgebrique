/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.RightAdjoints
import SGA.Foundations.Topos.MorphismOfTopoi

/-!
# SGA 4, Exposé IV, 4.6.3: morphisms from a presheaf topos

Let `C` be a small category and `E` a topos, here a category in which functors that commute with
small colimits have right adjoints (`IsLeftAdjointOfPreservesColimits`: sheaves or presheaves on a
small site). SGA's 4.6.3.1: the morphisms of
topoi `Ĉ → E` are the functors `C ⥤ Points(E)`, where `Points(E) = Homtop(Set, E)` is the category
of points of `E` (`homtopEquivPoints`).

A morphism `f : Ĉ → E` is its inverse image `f^* : E ⥤ Ĉ`, a functor which commutes with colimits
and finite limits (`MorphismOfTopoi.fullyFaithfulInverseImageFunctor`), that is a functor
`Cᵒᵖ ⥤ (E ⥤ Set)` whose values `e ↦ (f^* e)(c)` commute with colimits and finite limits: inverse
images of points. Colimits and finite limits of presheaves are computed objectwise
(`preservesFiniteLimits_of_evaluation`), and a functor out of `E` which commutes with colimits has
a right adjoint (IV 1.5).

* `morphismOfPointsFunctor`: `p ↦ (the morphism with inverse image e ↦ (c ↦ p(c)^* e))`, fully
  faithful (`fullyFaithfulMorphismOfPointsFunctor`) and essentially surjective: `f` comes from
  `pointsOfMorphism f`, `c ↦ (e ↦ (f^* e)(c))`.
-/

universe w u

open CategoryTheory Limits Opposite
open MorphismOfTopoi (inverseImageFunctor fullyFaithfulInverseImageFunctor)

namespace SGA.SGA4.ExposeIV

/-- The categories `E` in which a functor that commutes with small colimits, to a category with
small hom sets, has a right adjoint: topoi (IV 1.5), for example sheaves or presheaves on a small
site. -/
class IsLeftAdjointOfPreservesColimits (E : Type u) [Category.{w} E] : Prop where
  isLeftAdjoint {D : Type (w + 1)} [Category.{w} D] (F : E ⥤ D)
    [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint

instance {D : Type w} [SmallCategory D] (K : GrothendieckTopology D) :
    IsLeftAdjointOfPreservesColimits.{w} (Sheaf K (Type w)) :=
  ⟨fun F _ ↦ isLeftAdjoint_of_preservesColimits_sheaf K F⟩

instance {D : Type w} [SmallCategory D] : IsLeftAdjointOfPreservesColimits.{w} (Dᵒᵖ ⥤ Type w) :=
  ⟨fun F _ ↦ isLeftAdjoint_of_preservesColimits_presheaf F⟩

variable {C : Type w} [SmallCategory C] (E : Type u) [Category.{w} E]
  [IsLeftAdjointOfPreservesColimits.{w} E]

/-- The inverse images of a functor `p : C ⥤ Points(E)`: `e ↦ (c ↦ p(c)^* e)`, as a functor of
`p`. -/
noncomputable def pointsInverseImage :
    (C ⥤ MorphismOfTopoi (Type w) E)ᵒᵖ ⥤ (E ⥤ (Cᵒᵖ ⥤ Type w)) :=
  (Functor.opUnopEquiv _ _).functor ⋙
    (Functor.whiskeringRight _ _ _).obj (inverseImageFunctor (Type w) E) ⋙
    Functor.flipping.functor

/-- `pointsInverseImage` is fully faithful. -/
noncomputable def fullyFaithfulPointsInverseImage :
    (pointsInverseImage (C := C) E).FullyFaithful :=
  ((Functor.opUnopEquiv _ _).fullyFaithfulFunctor.comp
    ((fullyFaithfulInverseImageFunctor (Type w) E).whiskeringRight _)).comp
    Functor.flipping.fullyFaithfulFunctor

variable {E} (p : C ⥤ MorphismOfTopoi (Type w) E)

/-- At `c`, the inverse image of `p` is the inverse image of the point `p(c)`. -/
noncomputable def evaluationPointsInverseImageIso (c : Cᵒᵖ) :
    (pointsInverseImage E).obj (op p) ⋙ (evaluation _ _).obj c ≅ (p.obj c.unop).inverseImage :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

instance : PreservesFiniteLimits ((pointsInverseImage E).obj (op p)) :=
  preservesFiniteLimits_of_evaluation _ fun c ↦
    have := (p.obj c.unop).preservesFiniteLimits
    preservesFiniteLimits_of_natIso (evaluationPointsInverseImageIso p c).symm

instance : PreservesColimitsOfSize.{w, w} ((pointsInverseImage E).obj (op p)) :=
  preservesColimits_of_evaluation _ fun c ↦
    have := (p.obj c.unop).adj.leftAdjoint_preservesColimits
    preservesColimits_of_natIso (evaluationPointsInverseImageIso p c).symm

instance : ((pointsInverseImage E).obj (op p)).IsLeftAdjoint :=
  IsLeftAdjointOfPreservesColimits.isLeftAdjoint _

/-- The morphism of topoi `Ĉ → E` defined by a functor `p : C ⥤ Points(E)`: its inverse image is
`e ↦ (c ↦ p(c)^* e)`. -/
@[simps inverseImage]
noncomputable def morphismOfPoints : MorphismOfTopoi (Cᵒᵖ ⥤ Type w) E where
  pushforward := ((pointsInverseImage E).obj (op p)).rightAdjoint
  inverseImage := (pointsInverseImage E).obj (op p)
  adj := Adjunction.ofIsLeftAdjoint _
  preservesFiniteLimits := inferInstance

variable (E C) in
/-- **IV 4.6.3**, the functor `Hom(C, Points(E)) ⥤ Homtop(Ĉ, E)`. -/
@[simps obj]
noncomputable def morphismOfPointsFunctor :
    (C ⥤ MorphismOfTopoi (Type w) E) ⥤
      MorphismOfTopoi (Cᵒᵖ ⥤ Type w) E where
  obj p := morphismOfPoints p
  map {p p'} α := ((fullyFaithfulInverseImageFunctor _ _).preimage
    (X := op (morphismOfPoints p')) (Y := op (morphismOfPoints p))
    ((pointsInverseImage E).map α.op)).unop
  map_id p := by
    refine Quiver.Hom.op_inj ((fullyFaithfulInverseImageFunctor _ _).map_injective ?_)
    refine ((fullyFaithfulInverseImageFunctor _ _).map_preimage _).trans ?_
    rw [op_id]
    exact ((pointsInverseImage E).map_id _).trans
      ((inverseImageFunctor _ _).map_id (op (morphismOfPoints p))).symm
  map_comp {p p' p''} α β := by
    refine Quiver.Hom.op_inj ((fullyFaithfulInverseImageFunctor _ _).map_injective ?_)
    let F := fullyFaithfulInverseImageFunctor (Cᵒᵖ ⥤ Type w) E
    let a := F.preimage (X := op (morphismOfPoints p')) (Y := op (morphismOfPoints p))
      ((pointsInverseImage E).map α.op)
    let b := F.preimage (X := op (morphismOfPoints p'')) (Y := op (morphismOfPoints p'))
      ((pointsInverseImage E).map β.op)
    have h : (a.unop ≫ b.unop).op = b ≫ a := rfl
    have ha : (inverseImageFunctor _ _).map a = (pointsInverseImage E).map α.op :=
      F.map_preimage _
    have hb : (inverseImageFunctor _ _).map b = (pointsInverseImage E).map β.op :=
      F.map_preimage _
    refine (F.map_preimage _).trans ?_
    rw [h, Functor.map_comp, ha, hb]
    exact (pointsInverseImage E).map_comp β.op α.op

lemma inverseImageFunctor_map_morphismOfPointsFunctor_map
    {p p' : C ⥤ MorphismOfTopoi (Type w) E} (α : p ⟶ p') :
    (inverseImageFunctor _ _).map ((morphismOfPointsFunctor C E).map α).op =
      (pointsInverseImage E).map α.op :=
  (fullyFaithfulInverseImageFunctor _ _).map_preimage (X := op (morphismOfPoints p'))
    (Y := op (morphismOfPoints p)) ((pointsInverseImage E).map α.op)

variable (E C) in
/-- `Hom(C, Points(E)) ⥤ Homtop(Ĉ, E)` is fully faithful. -/
noncomputable def fullyFaithfulMorphismOfPointsFunctor :
    (morphismOfPointsFunctor C E).FullyFaithful where
  preimage {p p'} t := ((fullyFaithfulPointsInverseImage E).preimage
    (X := op p') (Y := op p) ((inverseImageFunctor _ _).map t.op)).unop
  map_preimage {p p'} t := by
    refine Quiver.Hom.op_inj ((fullyFaithfulInverseImageFunctor _ _).map_injective ?_)
    refine (inverseImageFunctor_map_morphismOfPointsFunctor_map _).trans ?_
    rw [Quiver.Hom.op_unop]
    exact (fullyFaithfulPointsInverseImage E).map_preimage _
  preimage_map {p p'} α := by
    refine Quiver.Hom.op_inj ((fullyFaithfulPointsInverseImage E).map_injective ?_)
    rw [Quiver.Hom.op_unop]
    refine ((fullyFaithfulPointsInverseImage E).map_preimage _).trans ?_
    exact inverseImageFunctor_map_morphismOfPointsFunctor_map _

section EssSurj

variable (f : MorphismOfTopoi (Cᵒᵖ ⥤ Type w) E)

instance (c : Cᵒᵖ) :
    PreservesColimitsOfSize.{w, w} (f.inverseImage ⋙ (evaluation Cᵒᵖ (Type w)).obj c) :=
  have := f.adj.leftAdjoint_preservesColimits
  comp_preservesColimits _ _

instance (c : Cᵒᵖ) : (f.inverseImage ⋙ (evaluation Cᵒᵖ (Type w)).obj c).IsLeftAdjoint :=
  IsLeftAdjointOfPreservesColimits.isLeftAdjoint _

/-- The point of `E` defined by `f : Ĉ → E` and an object `c` of `C`: its inverse image is
`e ↦ (f^* e)(c)`. -/
@[simps inverseImage]
noncomputable def pointOfObj (c : C) : MorphismOfTopoi (Type w) E where
  pushforward := (f.inverseImage ⋙ (evaluation Cᵒᵖ (Type w)).obj (op c)).rightAdjoint
  inverseImage := f.inverseImage ⋙ (evaluation Cᵒᵖ (Type w)).obj (op c)
  adj := Adjunction.ofIsLeftAdjoint _
  preservesFiniteLimits := by
    have := f.preservesFiniteLimits
    exact comp_preservesFiniteLimits _ _

/-- The functor `C ⥤ Points(E)` defined by `f : Ĉ → E`. -/
@[simps obj]
noncomputable def pointsOfMorphism : C ⥤ MorphismOfTopoi (Type w) E where
  obj c := pointOfObj f c
  map {c c'} a := ((fullyFaithfulInverseImageFunctor _ _).preimage
    (X := op (pointOfObj f c')) (Y := op (pointOfObj f c))
    (Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map a.op))).unop
  map_id c := by
    refine Quiver.Hom.op_inj ((fullyFaithfulInverseImageFunctor _ _).map_injective ?_)
    refine ((fullyFaithfulInverseImageFunctor _ _).map_preimage _).trans ?_
    have h1 :
        Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map (𝟙 c).op) = 𝟙 _ := by
      rw [op_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
    exact h1.trans ((inverseImageFunctor _ _).map_id (op (pointOfObj f c))).symm
  map_comp {c c' c''} a b := by
    let F := fullyFaithfulInverseImageFunctor (Type w) E
    let x := F.preimage (X := op (pointOfObj f c')) (Y := op (pointOfObj f c))
      (Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map a.op))
    let y := F.preimage (X := op (pointOfObj f c'')) (Y := op (pointOfObj f c'))
      (Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map b.op))
    have h : (x.unop ≫ y.unop).op = y ≫ x := rfl
    have hx : (inverseImageFunctor _ _).map x =
      Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map a.op) := F.map_preimage _
    have hy : (inverseImageFunctor _ _).map y =
      Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map b.op) := F.map_preimage _
    refine Quiver.Hom.op_inj (F.map_injective ?_)
    refine (F.map_preimage _).trans ?_
    rw [h, Functor.map_comp, hx, hy, op_comp, Functor.map_comp, Functor.whiskerLeft_comp]
    rfl

lemma inverseImageFunctor_map_pointsOfMorphism_map {c c' : C} (a : c ⟶ c') :
    (inverseImageFunctor _ _).map ((pointsOfMorphism f).map a).op =
      Functor.whiskerLeft f.inverseImage ((evaluation Cᵒᵖ (Type w)).map a.op) :=
  (fullyFaithfulInverseImageFunctor _ _).map_preimage (X := op (pointOfObj f c'))
    (Y := op (pointOfObj f c)) _

/-- The inverse image of the morphism of topoi defined by `pointsOfMorphism f` is that of `f`. -/
noncomputable def pointsInverseImagePointsOfMorphismIso :
    (pointsInverseImage E).obj (op (pointsOfMorphism f)) ≅ f.inverseImage :=
  NatIso.ofComponents (fun e ↦ NatIso.ofComponents
    (fun (c : Cᵒᵖ) ↦ Iso.refl ((f.inverseImage.obj e).obj c)) fun {c c' : Cᵒᵖ} (a : c ⟶ c') ↦ by
      have h := congr_app (inverseImageFunctor_map_pointsOfMorphism_map f a.unop) e
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact h) fun g ↦ by
    ext c
    rfl

end EssSurj

instance : (morphismOfPointsFunctor C E).EssSurj where
  mem_essImage f := ⟨pointsOfMorphism (C := C) f,
    ⟨((fullyFaithfulInverseImageFunctor _ _).preimageIso (X := op f)
      (Y := op (morphismOfPoints (pointsOfMorphism f)))
      (pointsInverseImagePointsOfMorphismIso f).symm).unop⟩⟩

instance : (morphismOfPointsFunctor C E).IsEquivalence where
  faithful := (fullyFaithfulMorphismOfPointsFunctor C E).faithful
  full := (fullyFaithfulMorphismOfPointsFunctor C E).full

variable (C E) in
/-- **IV 4.6.3.1**: for a presheaf topos `Ĉ` (`C` small) and a topos `E`, the morphisms of topoi
`Ĉ → E` are the functors `C ⥤ Points(E)`, where `Points(E) = Homtop(Set, E)`. -/
noncomputable def homtopEquivPoints :
    MorphismOfTopoi (Cᵒᵖ ⥤ Type w) E ≌
      (C ⥤ MorphismOfTopoi (Type w) E) :=
  (morphismOfPointsFunctor C E).asEquivalence.symm

end SGA.SGA4.ExposeIV
