/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVI.BaseChange
import SGA.SGA1.ExposeVI.CatOverOver

/-!
# SGA 1, Exposé VI, VI.11 b): presheaves on variable spaces, from `Cat_{//𝒞}` by change of base

SGA: "the category of presheaves is deduced from [`Cat_{//𝒞}`] by the change of base
`Topᵒᵖ ⟶ Cat`, `S ↦ 𝒰(S)`, which gives a fibered category over `Topᵒᵖ`, and passing to the opposite
category one obtains the cofibered category of presheaves over `Top`". (A presheaf on `S` is a functor
on `𝒰(S)ᵒᵖ`, so the functor is `S ↦ 𝒰(S)ᵒᵖ`.) `presheafCatIso` is this isomorphism of categories, and
`presheafCatToBaseChange_comp` says that it lies over `Top`.
-/

universe w v u

namespace SGA.SGA1.ExposeVI

open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace Pseudofunctor

section Lemmas

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

lemma eqToHom_unop_app {F G : D ⥤ C} (h : (op F : (D ⥤ C)ᵒᵖ) = op G) (U : D) :
    (eqToHom h).unop.app U = eqToHom (congrArg (fun X : (D ⥤ C)ᵒᵖ ↦ X.unop.obj U) h.symm) := by
  obtain rfl : F = G := congrArg unop h
  rfl

lemma eqToHom_comp_unop_app {F G H : D ⥤ C} (h : (op F : (D ⥤ C)ᵒᵖ) = op G) (v : op G ⟶ op H)
    (U : D) : (eqToHom h ≫ v).unop.app U =
      v.unop.app U ≫ eqToHom (congrArg (fun X : (D ⥤ C)ᵒᵖ ↦ X.unop.obj U) h.symm) := by
  obtain rfl : F = G := congrArg unop h
  simp

lemma eqToHom_comp_eqToHom_app_eq_id {F G H : D ⥤ C} (h : F = G) (h' : G = H) (U : D)
    (e : F.obj U = H.obj U) : (eqToHom h ≫ eqToHom h').app U = eqToHom e := by
  subst h h'
  simp

lemma comp_eqToHom_comp_eqToHom_app {F G H K L : D ⥤ C} (v : F ⟶ G) (w : G ⟶ H) (h : H = K)
    (h' : K = L) (U : D) (e : H.obj U = L.obj U) :
    ((v ≫ w ≫ eqToHom h) ≫ eqToHom h').app U = v.app U ≫ w.app U ≫ eqToHom e := by
  subst h h'
  simp

variable {E : Type*} [Category* E] (Φ : Eᵒᵖ ⥤ Cat.{v, u})

/-- The fiber part of an identity in a split category. -/
lemma SplitFibered.id_fiber (X : SplitFibered Φ) :
    (𝟙 X : X ⟶ X).fiber = eqToHom (SplitFibered.obj_map_id Φ X.fiber) := by
  simp only [CoGrothendieck.categoryStruct_id_fiber, Functor.toPseudofunctor'_mapId, eqToIso.inv,
    Cat.Hom₂.eqToHom_toNatTrans]
  exact eqToHom_app _ _

lemma SplitFibered.obj_map_comp {X Y Z : SplitFibered Φ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Φ.map f.base.op).toFunctor.obj ((Φ.map g.base.op).toFunctor.obj Z.fiber) =
      (Φ.map (f ≫ g).base.op).toFunctor.obj Z.fiber := by
  rw [CoGrothendieck.categoryStruct_comp_base, op_comp, Φ.map_comp]
  rfl

/-- The fiber part of a composite in a split category. -/
lemma SplitFibered.comp_fiber {X Y Z : SplitFibered Φ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fiber = f.fiber ≫ (Φ.map f.base.op).toFunctor.map g.fiber ≫
      eqToHom (SplitFibered.obj_map_comp Φ f g) := by
  simp only [CoGrothendieck.categoryStruct_comp_fiber, Functor.toPseudofunctor'_mapComp,
    eqToIso.inv, Cat.Hom₂.eqToHom_toNatTrans]
  refine congrArg (f.fiber ≫ ·) (congrArg ((Φ.map f.base.op).toFunctor.map g.fiber ≫ ·) ?_)
  exact eqToHom_app _ _

end Lemmas

variable (C : Type u) [Category.{v} C]

/-- VI.11 b): the functor `Topᵒᵖ ⥤ Cat`, `S ↦ 𝒰(S)ᵒᵖ` (the opposite of the ordered set of open
sets). -/
def opensCat : TopCat.{w}ᵒᵖ ⥤ Cat.{w, w} where
  obj X := Cat.of (Opens X.unop)ᵒᵖ
  map f := (Opens.map f.unop).op.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The category over `Topᵒᵖ` deduced from `Cat_{//𝒞}` by the change of base `S ↦ 𝒰(S)ᵒᵖ`. -/
abbrev OpensBaseChange :=
  BaseChange (SplitFibered.forget (functorCategoryFunctor.{w, w} C)) opensCat.{w}

/-- The object `(𝒰(S)ᵒᵖ, P)` of `Cat_{//𝒞}` defined by a presheaf `P` on `S`. -/
abbrev toCatOverOver (P : PresheafCat.{w} C) : CatOverOver.{w, w} C :=
  ⟨Cat.of (Opens P.base)ᵒᵖ, P.fiber.unop⟩

/-- The arrow of `Cat_{//𝒞}` defined by an arrow of presheaves (in the other direction). -/
abbrev toCatOverOverHom {P Q : PresheafCat.{w} C} (φ : P ⟶ Q) :
    toCatOverOver C Q ⟶ toCatOverOver C P :=
  ⟨opensCat.map φ.base.op, φ.fiber.unop⟩

lemma toCatOverOverHom_id (P : PresheafCat.{w} C) : toCatOverOverHom C (𝟙 P) = 𝟙 _ := by
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  rw [SplitFibered.id_fiber]
  refine NatTrans.ext (funext fun U ↦ ?_)
  refine Eq.trans (b := 𝟙 (P.fiber.unop.obj U)) (eqToHom_unop_app _ U) ?_
  exact (eqToHom_comp_eqToHom_app_eq_id (C := C) (D := (Opens P.base)ᵒᵖ) (F := P.fiber.unop)
    (G := P.fiber.unop) (H := P.fiber.unop) rfl rfl U rfl).symm

lemma toCatOverOverHom_comp {P Q R : PresheafCat.{w} C} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    toCatOverOverHom C (φ ≫ ψ) = toCatOverOverHom C ψ ≫ toCatOverOverHom C φ := by
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  rw [SplitFibered.comp_fiber]
  refine NatTrans.ext (funext fun U ↦ ?_)
  let V : (Opens Q.base)ᵒᵖ := (Opens.map ψ.base).op.obj U
  let ψ' : R.fiber.unop.obj U ⟶ Q.fiber.unop.obj V := ψ.fiber.unop.app U
  let φ' : Q.fiber.unop.obj V ⟶ P.fiber.unop.obj ((Opens.map φ.base).op.obj V) :=
    φ.fiber.unop.app V
  refine Eq.trans (b := ψ' ≫ φ')
    ((eqToHom_comp_unop_app _ _ U).trans (Category.comp_id _)) ?_
  refine Eq.symm ?_
  refine (comp_eqToHom_comp_eqToHom_app (C := C) (D := (Opens R.base)ᵒᵖ) ψ.fiber.unop
    (Functor.whiskerLeft (Opens.map ψ.base).op φ.fiber.unop) _ _ U rfl).trans ?_
  exact congrArg (ψ' ≫ ·) (Category.comp_id φ')

/-- VI.11 b): the functor from the category of presheaves on variable spaces to the opposite of the
category deduced from `Cat_{//𝒞}` by change of base. -/
def presheafCatToBaseChange : PresheafCat.{w} C ⥤ (OpensBaseChange.{w} C)ᵒᵖ where
  obj P := op ⟨(toCatOverOver C P, op P.base), rfl⟩
  map φ := Quiver.Hom.op ⟨toCatOverOverHom C φ, φ.base.op,
    CategoryTheory.IsHomLift.map (SplitFibered.forget (functorCategoryFunctor.{w, w} C))
      (toCatOverOverHom C φ)⟩
  map_id P := Quiver.Hom.unop_inj (BaseChange.Hom.ext (toCatOverOverHom_id C P) rfl)
  map_comp φ ψ := Quiver.Hom.unop_inj (BaseChange.Hom.ext (toCatOverOverHom_comp C φ ψ) rfl)

/-- VI.11 b): the functor `presheafCatToBaseChange` lies over `Top`. -/
theorem presheafCatToBaseChange_comp :
    presheafCatToBaseChange.{w} C ⋙ (BaseChange.snd _ _).op =
      CategoryTheory.Grothendieck.forget _ ⋙ opOp TopCat.{w} :=
  rfl

instance : (presheafCatToBaseChange.{w} C).IsIso where
  faithful := ⟨fun {P Q} {φ ψ} h ↦ by
    have h' := congrArg Quiver.Hom.unop h
    have h₁ : toCatOverOverHom C φ = toCatOverOverHom C ψ := congrArg BaseChange.Hom.left h'
    have h₂ : φ.base.op = ψ.base.op := congrArg BaseChange.Hom.right h'
    obtain ⟨φb, φf⟩ := φ
    obtain ⟨ψb, ψf⟩ := ψ
    obtain rfl : φb = ψb := Quiver.Hom.op_inj h₂
    have h₃ := CoGrothendieck.Hom.congr h₁
    simp only [eqToHom_refl] at h₃
    refine Grothendieck.ext _ _ rfl ?_
    refine (Category.id_comp _).trans ?_
    exact Quiver.Hom.unop_inj (h₃.trans (Category.comp_id _))⟩
  full := ⟨fun {P Q} m ↦ by
    obtain ⟨m', rfl⟩ : ∃ m', m = Quiver.Hom.op m' := ⟨m.unop, rfl⟩
    obtain ⟨l, r, hm⟩ := m'
    have hb : l.base = opensCat.map r :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (SplitFibered.forget (functorCategoryFunctor.{w, w} C))
        (toCatOverOver C Q) (toCatOverOver C P) (opensCat.map r) l hm).symm
    obtain ⟨l, v⟩ := l
    change l = opensCat.map r at hb
    subst hb
    exact ⟨⟨r.unop, Quiver.Hom.op v⟩, rfl⟩⟩
  bijective_obj := by
    constructor
    · rintro ⟨X, P⟩ ⟨Y, Q⟩ h
      have h' := congrArg Opposite.unop h
      obtain rfl : X = Y := congrArg (fun x : OpensBaseChange.{w} C ↦ x.val.2.unop) h'
      have h₁ : toCatOverOver C ⟨X, P⟩ = toCatOverOver C ⟨X, Q⟩ :=
        congrArg (fun x : OpensBaseChange.{w} C ↦ x.val.1) h'
      have h₂ : P.unop = Q.unop := by
        have := (Pseudofunctor.CoGrothendieck.mk.injEq ..).mp h₁
        exact eq_of_heq this.2
      rw [show P = Q from Opposite.unop_injective h₂]
    · rintro ⟨⟨⟨⟨U, P⟩, X⟩, h⟩⟩
      change U = Cat.of (Opens X.unop)ᵒᵖ at h
      subst h
      exact ⟨⟨X.unop, op P⟩, rfl⟩

/-- VI.11 b): the category of presheaves on variable spaces is the opposite of the category over
`Topᵒᵖ` deduced from `Cat_{//𝒞}` by the change of base `S ↦ 𝒰(S)ᵒᵖ`. -/
noncomputable def presheafCatIso : IsoCat (PresheafCat.{w} C) (OpensBaseChange.{w} C)ᵒᵖ :=
  (presheafCatToBaseChange C).asIsomorphism

end SGA.SGA1.ExposeVI
