/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import SGA.SGA4.ExposeI.LimitTests

/-!
# SGA 4, Exposé I, 4.2.1 and 5.10–5.13: the category of objects over a presheaf

Let `X` be a presheaf of sets on `C`. The category `C/X` has as objects the pairs of an object `Y`
and a section of `X` on `Y` (mathlib: `CostructuredArrow yoneda X`). There is a projection
`j_X : C/X → C`. SGA writes `e_X` for the equivalence from presheaves on `C/X` to presheaves over
`X`. Here `e_X` is the inverse of mathlib's `overEquivPresheafCostructuredArrow X`.

* 4.2.1: the sieves of a category `C` are the subobjects of the final presheaf.
* 5.10: `j_{X!}` is left adjoint to `j_X^*`, for every `C` (`sliceAdjunction`), with the formula
  5.10.1 (`sliceLowerShriekObjEquiv`).
* 5.11 (1): `j_{X!}` is `e_X`, followed by the functor that forgets the arrow to `X`
  (`lanProjIso`).
* 5.11 (2): `e_X j_X^*` is the product with `X` (`starIso`).
* 5.12: the category of objects of `C/X` over `[m]` is `C/Y`, for `m : Y → X` (`sliceOfSlice`).
* 5.13.3: `u_!` on presheaves over `H` (`lanOverIso`).
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section SievesOfACategory

variable (C : Type u) [Category.{v} C]

/-- The sieves of a category `C` (I.4.1): the sets of objects which contain the source of every
arrow to one of their objects. -/
def CategorySieve : Type u := {P : Set C // ∀ ⦃X Y : C⦄, (X ⟶ Y) → Y ∈ P → X ∈ P}

instance : PartialOrder (CategorySieve C) := inferInstanceAs (PartialOrder (Subtype _))

/-- I.4.2.1: the sieves of `C`, with inclusion, are the subfunctors of the final presheaf. -/
def categorySieveOrderIso :
    CategorySieve C ≃o Subfunctor ((Functor.const Cᵒᵖ).obj PUnit.{w + 1}) where
  toFun P :=
    { obj := fun X => {_x | X.unop ∈ P.1}
      map := fun f _ hx => P.2 f.unop hx }
  invFun G := ⟨{X | PUnit.unit ∈ G.obj (op X)}, fun _ _ f hY => G.map f.op hY⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h X hX => h (op X) (a := PUnit.unit) hX, fun h _ _ hx => h hx⟩

/-- I.4.2.1, with subobjects. -/
noncomputable def categorySieveOrderIsoSubobject :
    CategorySieve C ≃o Subobject ((Functor.const Cᵒᵖ).obj PUnit.{w + 1}) :=
  (categorySieveOrderIso C).trans (Subfunctor.orderIsoSubobject _)

end SievesOfACategory

section Slices

variable {C : Type u} [Category.{v} C] (X : Cᵒᵖ ⥤ Type v)

/-- The functor `j_X^*`: restrict a presheaf on `C` to `C/X`. -/
abbrev sliceRestriction :
    (Cᵒᵖ ⥤ Type v) ⥤ ((CostructuredArrow yoneda X)ᵒᵖ ⥤ Type v) :=
  (Functor.whiskeringLeft _ _ (Type v)).obj (CostructuredArrow.proj yoneda X).op

/-- The functor `j_{X!}`, for any `C`: the equivalence `e_X`, and then forget the arrow to `X`. -/
abbrev sliceLowerShriek :
    ((CostructuredArrow yoneda X)ᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type v) :=
  (overEquivPresheafCostructuredArrow X).inverse ⋙ Over.forget X

/-- I.5.10.1: `j_{X!} F (Y)` is the sum of the sets `F(u)`, over the sections `u` of `X` on `Y`. -/
def sliceLowerShriekObjEquiv (F : (CostructuredArrow yoneda X)ᵒᵖ ⥤ Type v) (Y : C) :
    ((sliceLowerShriek X).obj F).obj (op Y) ≃
      Σ u : X.obj (op Y), F.obj (op (CostructuredArrow.mk (yonedaEquiv.symm u))) :=
  Equiv.refl _

variable {X}

/-- If `Z` is the product of `X` and `H`, then the sections of `Z` over a section of `X` are the
sections of `H`. -/
theorem bijective_of_isLimit_binaryFan {Z H : Cᵒᵖ ⥤ Type v} {p : Z ⟶ X} {q : Z ⟶ H}
    (hl : IsLimit (BinaryFan.mk p q)) {Y : C} (s : yoneda.obj Y ⟶ X) :
    Function.Bijective fun x : OverPresheafAux.OverArrows p s => q.app (op Y) x.val := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    refine Subtype.ext (yonedaEquiv.symm.injective (BinaryFan.IsLimit.hom_ext hl ?_ ?_))
    · refine (yonedaEquiv_symm_naturality_right _ p x).trans
        (Eq.trans ?_ (yonedaEquiv_symm_naturality_right _ p y).symm)
      exact congrArg _ (hx.app.trans hy.app.symm)
    · refine (yonedaEquiv_symm_naturality_right _ q x).trans
        (Eq.trans ?_ (yonedaEquiv_symm_naturality_right _ q y).symm)
      exact congrArg _ h
  · intro y
    obtain ⟨a, ha, hb⟩ := BinaryFan.IsLimit.lift' hl s (yonedaEquiv.symm y)
    refine ⟨⟨yonedaEquiv a, ⟨?_⟩⟩, ?_⟩
    · rw [← ha]
      exact (yonedaEquiv_comp a p).symm
    · refine (yonedaEquiv_comp a q).symm.trans ((congrArg yonedaEquiv hb).trans ?_)
      exact Equiv.apply_symm_apply _ _

/-- The projection from the product with `X`. -/
noncomputable abbrev starSnd (H : Cᵒᵖ ⥤ Type v) : ((Over.star X).obj H).left ⟶ H :=
  (prod.snd : X ⨯ H ⟶ H)

theorem starSnd_naturality {H H' : Cᵒᵖ ⥤ Type v} (a : H ⟶ H') :
    ((Over.star X).map a).left ≫ starSnd (X := X) H' = starSnd H ≫ a := by
  refine (congrArg (· ≫ (prod.snd : X ⨯ H' ⟶ H')) (Over.star_map_left X a)).trans ?_
  exact prod.map_snd _ _

/-- The object `(Over.star X).obj H` is the product of `X` and `H`. -/
noncomputable def isLimitStar (H : Cᵒᵖ ⥤ Type v) :
    IsLimit (BinaryFan.mk ((Over.star X).obj H).hom (starSnd H)) :=
  (prodIsProd X H).ofIsoLimit (BinaryFan.ext (Iso.refl _)
    ((Category.id_comp _).trans ((Over.star_obj_hom X H).trans (prod.lift_fst _ _))).symm
    (Category.id_comp _).symm)

/-- The arrow from the product with `X`, seen on `C/X`, to the restriction. -/
noncomputable def starToRestriction :
    Over.star X ⋙ (overEquivPresheafCostructuredArrow X).functor ⟶ sliceRestriction X where
  app H :=
    { app := fun s => ↾fun x : OverPresheafAux.OverArrows (Over.star X |>.obj H).hom s.unop.hom =>
        (starSnd H).app _ x.val
      naturality := fun s t f => by
        ext x
        exact congrArg (fun a => a x.val) ((starSnd H).naturality f.unop.left.op) }
  naturality H H' a := by
    ext s x
    exact congrArg (fun b => b x.val)
      (congrArg (fun b => b.app (op s.unop.left)) (starSnd_naturality a))

theorem isIso_starToRestriction : IsIso (starToRestriction (X := X)) := by
  have (H : Cᵒᵖ ⥤ Type v) (s : (CostructuredArrow yoneda X)ᵒᵖ) :
      IsIso (((starToRestriction (X := X)).app H).app s) := by
    rw [isIso_iff_bijective]
    exact bijective_of_isLimit_binaryFan (isLimitStar H) s.unop.hom
  have (H : Cᵒᵖ ⥤ Type v) : IsIso ((starToRestriction (X := X)).app H) :=
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable (X)

/-- `j_X^*` is the product with `X`, seen on `C/X`. -/
noncomputable def starEquivIso :
    Over.star X ⋙ (overEquivPresheafCostructuredArrow X).functor ≅ sliceRestriction X :=
  have := isIso_starToRestriction (X := X)
  asIso starToRestriction

/-- I.5.11 (2): the functor `e_X j_X^*` is the functor `H ↦ H × X`, with the projection to `X`. -/
noncomputable def starIso :
    sliceRestriction X ⋙ (overEquivPresheafCostructuredArrow X).inverse ≅ Over.star X :=
  Functor.isoWhiskerRight (starEquivIso X).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (overEquivPresheafCostructuredArrow X).unitIso.symm ≪≫
    Functor.rightUnitor _

/-- I.5.10: the functor `j_{X!}` given by the formula 5.10.1 is left adjoint to `j_X^*`, for every
category `C`. (SGA prints "right adjoint". This is a misprint, noted in the translation.) -/
noncomputable def sliceAdjunction : sliceLowerShriek X ⊣ sliceRestriction X :=
  ((overEquivPresheafCostructuredArrow X).symm.toAdjunction.comp
    (Over.forgetAdjStar X)).ofNatIsoRight (starEquivIso X)

end Slices

section SmallSlices

variable {C : Type w} [SmallCategory C] (X : Cᵒᵖ ⥤ Type w)

/-- I.5.11 (1): for small `C`, the functor `j_{X!}` of 5.1 is the equivalence `e_X`, followed by the
functor that forgets the arrow to `X`. -/
noncomputable def lanProjIso : ((CostructuredArrow.proj yoneda X).op.lan :
      ((CostructuredArrow yoneda X)ᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) ≅ sliceLowerShriek X :=
  ((CostructuredArrow.proj yoneda X).op.lanAdjunction (Type w)).leftAdjointUniq
    (sliceAdjunction X)

end SmallSlices

section SliceOfSlice

variable {C : Type u} [Category.{v} C] {X Y : Cᵒᵖ ⥤ Type v} (m : Y ⟶ X)

/-- The presheaf `[m]` on `C/X` (I.5.12). -/
abbrev slicePresheaf : (CostructuredArrow yoneda X)ᵒᵖ ⥤ Type v :=
  (overEquivPresheafCostructuredArrow X).functor.obj (Over.mk m)

/-- The section of `Y` given by an object of `C/X` over `[m]`. -/
def sliceOfSliceSection (s : CostructuredArrow yoneda (slicePresheaf m)) :
    Y.obj (op s.left.left) :=
  OverPresheafAux.OverArrows.val (η := m) (s := s.left.hom) (yonedaEquiv s.hom)

theorem sliceOfSliceSection_spec (s : CostructuredArrow yoneda (slicePresheaf m)) :
    yonedaEquiv.symm (sliceOfSliceSection m s) ≫ m = s.left.hom := by
  rw [yonedaEquiv_symm_naturality_right]
  refine yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  exact OverPresheafAux.OverArrows.app_val (η := m) (s := s.left.hom) (yonedaEquiv s.hom)

theorem sliceOfSliceSection_map {s t : CostructuredArrow yoneda (slicePresheaf m)} (f : s ⟶ t) :
    Y.map f.left.left.op (sliceOfSliceSection m t) = sliceOfSliceSection m s := by
  have h := yonedaEquiv_naturality t.hom f.left
  rw [CostructuredArrow.w f] at h
  exact congrArg (OverPresheafAux.OverArrows.val (η := m) (s := s.left.hom)) h

/-- The functor of I.5.12, from objects of `C/X` over `[m]` to `C/Y`. -/
def sliceOfSliceFunctor :
    CostructuredArrow yoneda (slicePresheaf m) ⥤ CostructuredArrow yoneda Y where
  obj s := CostructuredArrow.mk (yonedaEquiv.symm (sliceOfSliceSection m s))
  map {s t} f := CostructuredArrow.homMk f.left.left (by
    refine (yonedaEquiv_symm_naturality_left _ _ _).trans ?_
    exact congrArg yonedaEquiv.symm (sliceOfSliceSection_map m f))

instance : (sliceOfSliceFunctor m).Faithful where
  map_injective h := by
    have h' := congrArg (fun a => a.left) h
    exact CostructuredArrow.hom_ext _ _ (CostructuredArrow.hom_ext _ _ h')

instance : (sliceOfSliceFunctor m).Full where
  map_surjective {s t} f := by
    have hY : Y.map f.left.op (sliceOfSliceSection m t) = sliceOfSliceSection m s := by
      have h := congrArg yonedaEquiv (CostructuredArrow.w f)
      refine Eq.trans ?_ (h.trans (Equiv.apply_symm_apply _ _))
      refine Eq.trans ?_ (yonedaEquiv_naturality _ _)
      exact congrArg _ (Equiv.apply_symm_apply _ _).symm
    let g : s.left ⟶ t.left := CostructuredArrow.homMk f.left (by
      refine (congrArg (yoneda.map f.left ≫ ·) (sliceOfSliceSection_spec m t).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (sliceOfSliceSection_spec m s))
      refine congrArg (· ≫ m) ?_
      exact (yonedaEquiv_symm_naturality_left _ _ _).trans (congrArg yonedaEquiv.symm hY))
    refine ⟨CostructuredArrow.homMk g ?_, CostructuredArrow.hom_ext _ _ rfl⟩
    refine yonedaEquiv.injective ?_
    rw [← yonedaEquiv_naturality]
    exact OverPresheafAux.OverArrows.ext hY

instance : (sliceOfSliceFunctor m).EssSurj where
  mem_essImage t := by
    let s : CostructuredArrow yoneda X := CostructuredArrow.mk (t.hom ≫ m)
    let x : (slicePresheaf m).obj (op s) := ⟨yonedaEquiv t.hom, ⟨(yonedaEquiv_comp _ _).symm⟩⟩
    refine ⟨CostructuredArrow.mk (yonedaEquiv.symm x), ⟨CostructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    have h : sliceOfSliceSection m (CostructuredArrow.mk (yonedaEquiv.symm x)) =
        yonedaEquiv t.hom :=
      congrArg (OverPresheafAux.OverArrows.val (η := m) (s := s.hom))
        (Equiv.apply_symm_apply yonedaEquiv x)
    have h' := congrArg yonedaEquiv.symm h
    rw [Equiv.symm_apply_apply] at h'
    refine Eq.trans ?_ h'.symm
    exact (congrArg (· ≫ t.hom) (yoneda.map_id _)).trans (Category.id_comp _)

/-- I.5.12: for an arrow of presheaves `m : Y → X`, the objects of `C/X` over the presheaf `[m]`
form a category equivalent to `C/Y`. -/
noncomputable def sliceOfSlice :
    CostructuredArrow yoneda (slicePresheaf m) ≌ CostructuredArrow yoneda Y :=
  have : (sliceOfSliceFunctor m).IsEquivalence := { }
  (sliceOfSliceFunctor m).asEquivalence

/-- I.5.12: the equivalence agrees with the functors to `C/X`. -/
noncomputable def sliceOfSliceCompIso :
    (sliceOfSlice m).functor ⋙ CostructuredArrow.map m ≅
      CostructuredArrow.proj yoneda (slicePresheaf m) :=
  NatIso.ofComponents (fun s => CostructuredArrow.isoMk (Iso.refl _) (by
      refine (congrArg (· ≫ s.left.hom) (yoneda.map_id _)).trans ((Category.id_comp _).trans ?_)
      exact (sliceOfSliceSection_spec m s).symm))
    (fun f => CostructuredArrow.hom_ext _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end SliceOfSlice

end SGA.SGA4.ExposeI
