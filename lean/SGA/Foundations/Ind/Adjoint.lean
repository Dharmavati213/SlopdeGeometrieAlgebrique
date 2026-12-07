/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import SGA.Foundations.Ind.FullyFaithful

/-!
# Right adjoints of functors on ind-objects

Let `G : Ind C ⥤ E` commute with filtered colimits. An ind-object `Z` represents
`X ↦ Hom(G(X), Y)` on `Ind C` as soon as it does so on `C`. For `G = Ind(f)` this gives:
`Ind(f)` has a right adjoint if and only if the presheaves `X ↦ Hom(f(X), Y)` are ind-objects. One
says that `f` *admits an ind-adjoint*.

* `Ind.isRepresentable_of_restriction`: the general criterion.
* `Functor.HasIndAdjoint`, `Ind.map_isLeftAdjoint_iff`: the criterion for `Ind(f)`.
* `Functor.hasIndAdjoint_of_preservesFiniteColimits`: a right exact functor on a small category with
  finite colimits admits an ind-adjoint.
-/

universe w v u v' u'

namespace CategoryTheory

open Limits Opposite

variable {C : Type u} [Category.{v} C]

/-- A functor `f : C ⥤ D` admits an ind-adjoint if the presheaves `X ↦ Hom(f(X), Y)`, `Y ∈ D`, are
ind-representable. -/
def Functor.HasIndAdjoint {D : Type u'} [Category.{v} D] (f : C ⥤ D) : Prop :=
  ∀ Y : D, IsIndObject (f.op ⋙ CategoryTheory.yoneda.obj Y)

namespace Ind

section

variable {E : Type u'} [Category.{v'} E] (G : Ind C ⥤ E)
  [PreservesFilteredColimitsOfSize.{v, v} G] {Y : E} {Z : Ind C}

/-- If `Z` represents `X ↦ Hom(G(X), Y)` on the objects of `C`, then it does so on `Ind C`. -/
theorem rightAdjointObjIsDefined_of_restriction
    (e : ∀ X : C, (Ind.yoneda.obj X ⟶ Z) ≃ (G.obj (Ind.yoneda.obj X) ⟶ Y))
    (he : ∀ {X X' : C} (a : X ⟶ X') (b : Ind.yoneda.obj X' ⟶ Z),
      e X (Ind.yoneda.map a ≫ b) = G.map (Ind.yoneda.map a) ≫ e X' b) :
    G.rightAdjointObjIsDefined Y := by
  obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit Z
  let hGc := isColimitOfPreserves G hc
  let s : Cocone ((K ⋙ Ind.yoneda) ⋙ G) :=
    { pt := Y
      ι :=
        { app := fun j ↦ e (K.obj j) (ι.app j)
          naturality := fun i j t ↦ by
            have hw : Ind.yoneda.map (K.map t) ≫ ι.app j = ι.app i := by
              simpa using ι.naturality t
            refine (he (K.map t) (ι.app j)).symm.trans ?_
            rw [hw]
            exact (Category.comp_id _).symm } }
  let ε : G.obj Z ⟶ Y := hGc.desc s
  have hε (j : J) : G.map (ι.app j) ≫ ε = e (K.obj j) (ι.app j) := hGc.fac s j
  have key {X : C} (a : Ind.yoneda.obj X ⟶ Z) : G.map a ≫ ε = e X a := by
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
    obtain ⟨q, rfl⟩ := (Ind.yoneda (C := C)).map_surjective (X := X) (Y := K.obj j) p
    have hp' : Ind.yoneda.map q ≫ ι.app j = a := hp
    rw [← hp', he, G.map_comp, Category.assoc, hε]
  have hbij (X : Ind C) : Function.Bijective (fun a : X ⟶ Z ↦ G.map a ≫ ε) := by
    obtain ⟨J', _, _, K', ι', ⟨hc'⟩⟩ := exists_isColimit X
    constructor
    · intro a b hab
      refine hc'.hom_ext fun j ↦ (e (K'.obj j)).injective ?_
      rw [← key, ← key]
      change G.map (ι'.app j ≫ a) ≫ ε = G.map (ι'.app j ≫ b) ≫ ε
      rw [G.map_comp, G.map_comp, Category.assoc, Category.assoc]
      exact congrArg _ hab
    · intro b
      let s' : Cocone (K' ⋙ Ind.yoneda) :=
        { pt := Z
          ι :=
            { app := fun j ↦ (e (K'.obj j)).symm (G.map (ι'.app j) ≫ b)
              naturality := fun i j t ↦ by
                have hw : Ind.yoneda.map (K'.map t) ≫ ι'.app j = ι'.app i := by
                  simpa using ι'.naturality t
                refine ((e (K'.obj i)).injective ?_ : Ind.yoneda.map (K'.map t) ≫ _ = _ ≫ 𝟙 Z)
                rw [he, Category.comp_id, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
                  ← Category.assoc, ← G.map_comp, hw] } }
      refine ⟨hc'.desc s', (isColimitOfPreserves G hc').hom_ext fun j ↦ ?_⟩
      have h₁ : ι'.app j ≫ hc'.desc s' = (e (K'.obj j)).symm (G.map (ι'.app j) ≫ b) :=
        hc'.fac s' j
      change G.map (ι'.app j) ≫ G.map (hc'.desc s') ≫ ε = G.map (ι'.app j) ≫ b
      rw [← Category.assoc, ← G.map_comp, h₁, key, Equiv.apply_symm_apply]
  rw [Functor.rightAdjointObjIsDefined_iff]
  exact ⟨Z, ⟨{ homEquiv := fun {X} ↦ Equiv.ofBijective _ (hbij X)
               homEquiv_comp := fun f g ↦ by simp }⟩⟩

end

section

variable {D : Type u'} [Category.{v} D] (f : C ⥤ D)

/-- If `f` admits an ind-adjoint, the composite of an ind-representable presheaf with `f` is
ind-representable. -/
theorem isIndObject_comp_of_hasIndAdjoint (hf : f.HasIndAdjoint) (Y : Ind D) :
    IsIndObject (f.op ⋙ (Ind.inclusion D).obj Y) := by
  obtain ⟨J, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit Y
  let W := Ind.inclusion D ⋙ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type v)).obj f.op
  have : PreservesFilteredColimitsOfSize.{v, v} W := ⟨fun _ _ _ ↦ inferInstance⟩
  have hj (j : J) : IsIndObject (((K ⋙ Ind.yoneda) ⋙ W).obj j) := by
    refine IsIndObject.map (Functor.whiskerLeft f.op
      ((yonedaCompInclusion (C := D)).inv.app (K.obj j))) (hf (K.obj j))
  exact IsIndObject.map
    ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitOfPreserves W hc)).hom
    (isIndObject_colimit J _ hj)

/-- Maps from an object of `C` to an ind-object, as elements of a presheaf. -/
noncomputable def yonedaHomEquiv (X : C) (Y : Ind C) :
    (Ind.yoneda.obj X ⟶ Y) ≃ ((Ind.inclusion C).obj Y).obj (op X) :=
  ((coyonedaIso X).app Y).toEquiv

/-- The identity of `X`, as an element of the presheaf of the ind-object `X`. -/
noncomputable def yonedaElement (X : C) : ((Ind.inclusion C).obj (Ind.yoneda.obj X)).obj (op X) :=
  ((yonedaCompInclusion (C := C)).inv.app X).app (op X) (𝟙 X)

theorem yonedaHomEquiv_apply (X : C) (Y : Ind C) (b : Ind.yoneda.obj X ⟶ Y) :
    yonedaHomEquiv X Y b = ((Ind.inclusion C).map b).app (op X) (yonedaElement X) := by
  simp [yonedaHomEquiv, coyonedaIso, Functor.FullyFaithful.homEquiv, CategoryTheory.yonedaEquiv,
    yonedaElement]

theorem map_yonedaElement {X X' : C} (a : X ⟶ X') :
    ((Ind.inclusion C).map (Ind.yoneda.map a)).app (op X) (yonedaElement X) =
      ((Ind.inclusion C).obj (Ind.yoneda.obj X')).map a.op (yonedaElement X') := by
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((yonedaCompInclusion (C := C)).inv.naturality a) (op X)) (𝟙 X)
  have h₂ := ConcreteCategory.congr_hom
    (((yonedaCompInclusion (C := C)).inv.app X').naturality a.op) (𝟙 X')
  have h₃ : (CategoryTheory.yoneda.map a).app (op X) (𝟙 X) =
      (CategoryTheory.yoneda.obj X').map a.op (𝟙 X') := by simp
  have h₄ : ((yonedaCompInclusion (C := C)).inv.app X').app (op X)
      ((CategoryTheory.yoneda.map a).app (op X) (𝟙 X)) =
      ((Ind.inclusion C).obj (Ind.yoneda.obj X')).map a.op (yonedaElement X') := by
    rw [h₃]
    exact h₂
  exact h₁.symm.trans h₄

theorem yonedaHomEquiv_comp {X X' : C} (a : X ⟶ X') {Y : Ind C} (b : Ind.yoneda.obj X' ⟶ Y) :
    yonedaHomEquiv X Y (Ind.yoneda.map a ≫ b) =
      ((Ind.inclusion C).obj Y).map a.op (yonedaHomEquiv X' Y b) := by
  have h := ConcreteCategory.congr_hom (((Ind.inclusion C).map b).naturality a.op)
    (yonedaElement X')
  rw [yonedaHomEquiv_apply, yonedaHomEquiv_apply, Functor.map_comp, NatTrans.comp_app]
  simp only [types_comp_apply] at h ⊢
  rw [map_yonedaElement]
  exact h

theorem yonedaHomEquiv_naturality {X : C} {Y Y' : Ind C} (b : Ind.yoneda.obj X ⟶ Y) (c : Y ⟶ Y') :
    yonedaHomEquiv X Y' (b ≫ c) = ((Ind.inclusion C).map c).app (op X) (yonedaHomEquiv X Y b) := by
  rw [yonedaHomEquiv_apply, yonedaHomEquiv_apply, Functor.map_comp, NatTrans.comp_app]
  rfl

theorem yonedaHomEquiv_symm_comp {X X' : C} (a : X ⟶ X') {Y : Ind C}
    (b : ((Ind.inclusion C).obj Y).obj (op X')) :
    Ind.yoneda.map a ≫ (yonedaHomEquiv X' Y).symm b =
      (yonedaHomEquiv X Y).symm (((Ind.inclusion C).obj Y).map a.op b) := by
  apply (yonedaHomEquiv X Y).injective
  rw [yonedaHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `Ind(f)` has a right adjoint if and only if `f` admits an ind-adjoint. -/
theorem map_isLeftAdjoint_iff : (map f).IsLeftAdjoint ↔ f.HasIndAdjoint := by
  constructor
  · intro _ Y
    let adj := Adjunction.ofIsLeftAdjoint (map f)
    let Z := (map f).rightAdjoint.obj (Ind.yoneda.obj Y)
    let e : (Ind.inclusion C).obj Z ≅ f.op ⋙ CategoryTheory.yoneda.obj Y :=
      NatIso.ofComponents (fun X ↦ ((yonedaHomEquiv X.unop Z).symm.trans
        ((adj.homEquiv (Ind.yoneda.obj X.unop) (Ind.yoneda.obj Y)).symm.trans
          ((((mapIso f).app X.unop).homCongr (Iso.refl _)).trans
            Ind.yoneda.fullyFaithful.homEquiv.symm))).toIso) (fun {X X'} a ↦ by
        ext b
        apply Ind.yoneda.map_injective
        simp [Functor.FullyFaithful.homEquiv]
        have h₁ := (mapIso f).inv.naturality a.unop
        have h₂ := yonedaHomEquiv_symm_comp a.unop b
        have h₃ : (mapIso f).inv.app (unop X') ≫ (map f).map (Ind.yoneda.map a.unop) =
            Ind.yoneda.map (f.map a.unop) ≫ (mapIso f).inv.app (unop X) := h₁.symm
        rw [← reassoc_of% h₃, ← Adjunction.homEquiv_naturality_left_symm]
        exact congrArg _ (congrArg _ h₂.symm))
    exact IsIndObject.map e.hom (isIndObject_inclusion_obj Z)
  · intro hf
    rw [Functor.isLeftAdjoint_iff_rightAdjointObjIsDefined_eq_top]
    ext Y
    simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
    let Z : Ind C := (Ind.equivalence C).inverse.obj ⟨_, isIndObject_comp_of_hasIndAdjoint f hf Y⟩
    let e : (Ind.inclusion C).obj Z ≅ f.op ⋙ (Ind.inclusion D).obj Y :=
      (ObjectProperty.ι _).mapIso ((Ind.equivalence C).counitIso.app
        ⟨_, isIndObject_comp_of_hasIndAdjoint f hf Y⟩)
    refine rightAdjointObjIsDefined_of_restriction (Z := Z) (map f) (fun X ↦
      (yonedaHomEquiv X Z).trans ((e.app (op X)).toEquiv.trans
        ((yonedaHomEquiv (f.obj X) Y).symm.trans
          (((mapIso f).app X).symm.homCongr (Iso.refl Y))))) (fun {X X'} a b ↦ ?_)
    have h₁ := ConcreteCategory.congr_hom (e.hom.naturality a.op) (yonedaHomEquiv X' Z b)
    have h₂ : (map f).map (Ind.yoneda.map a) ≫ (mapIso f).hom.app X' =
        (mapIso f).hom.app X ≫ Ind.yoneda.map (f.map a) := (mapIso f).hom.naturality a
    have h₃ := yonedaHomEquiv_symm_comp (f.map a) (e.hom.app (op X') (yonedaHomEquiv X' Z b))
    simp only [types_comp_apply] at h₁
    simp [yonedaHomEquiv_comp]
    rw [reassoc_of% h₂, h₃]

/-- The ind-adjoint of `f`: the right adjoint of `Ind(f)`. -/
noncomputable def indAdjoint (hf : f.HasIndAdjoint) : Ind D ⥤ Ind C :=
  have := (map_isLeftAdjoint_iff f).2 hf
  (map f).rightAdjoint

/-- The ind-adjoint is right adjoint to `Ind(f)`. -/
noncomputable def indAdjunction (hf : f.HasIndAdjoint) : map f ⊣ indAdjoint f hf :=
  have := (map_isLeftAdjoint_iff f).2 hf
  Adjunction.ofIsLeftAdjoint (map f)

/-- The right adjoint of `Ind(f)` commutes with filtered colimits. -/
instance preservesFilteredColimits_indAdjoint (hf : f.HasIndAdjoint) :
    PreservesFilteredColimitsOfSize.{v, v} (indAdjoint f hf) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    refine isColimitOfReflects (Ind.inclusion C) (evaluationJointlyReflectsColimits _ fun X ↦ ?_)
    let e : (indAdjoint f hf ⋙ Ind.inclusion C) ⋙ (evaluation Cᵒᵖ (Type v)).obj X ≅
        CategoryTheory.coyoneda.obj (op ((map f).obj (Ind.yoneda.obj X.unop))) :=
      Functor.isoWhiskerLeft (indAdjoint f hf) (coyonedaIso X.unop).symm ≪≫
        ((indAdjunction f hf).compCoyonedaIso.app (op (Ind.yoneda.obj X.unop))).symm
    have : PreservesColimitsOfShape J
        ((indAdjoint f hf ⋙ Ind.inclusion C) ⋙ (evaluation Cᵒᵖ (Type v)).obj X) :=
      preservesColimitsOfShape_of_natIso e.symm
    exact isColimitOfPreserves
      ((indAdjoint f hf ⋙ Ind.inclusion C) ⋙ (evaluation Cᵒᵖ (Type v)).obj X) hc⟩⟩⟩

/-- If `f` has a right adjoint `g`, it admits an ind-adjoint. -/
theorem hasIndAdjoint_of_isLeftAdjoint [f.IsLeftAdjoint] : f.HasIndAdjoint := fun Y ↦
  IsIndObject.map ((Adjunction.ofIsLeftAdjoint f).compYonedaIso.app Y).hom
    (isIndObject_yoneda (f.rightAdjoint.obj Y))

theorem mapId_inv_app_yoneda (X : C) :
    (mapId (C := C)).inv.app (Ind.yoneda.obj X) = (mapIso (𝟭 C)).inv.app X :=
  natTransEquiv_symm_app_yoneda _ _ _ X

theorem mapId_hom_app_yoneda (X : C) :
    (mapId (C := C)).hom.app (Ind.yoneda.obj X) = (mapIso (𝟭 C)).hom.app X :=
  natTransEquiv_symm_app_yoneda _ _ _ X

theorem mapNatTrans_app_yoneda {f g : C ⥤ D} (α : f ⟶ g) (X : C) :
    (mapNatTrans α).app (Ind.yoneda.obj X) =
      (mapIso f).hom.app X ≫ Ind.yoneda.map (α.app X) ≫ (mapIso g).inv.app X :=
  natTransEquiv_symm_app_yoneda _ _ _ X

theorem mapComp_hom_app_yoneda {D' : Type*} [Category.{v} D'] (f : C ⥤ D) (g : D ⥤ D') (X : C) :
    (mapComp f g).hom.app (Ind.yoneda.obj X) = (mapIso (f ⋙ g)).hom.app X ≫
      (mapIso g).inv.app (f.obj X) ≫ (map g).map ((mapIso f).inv.app X) :=
  (natTransEquiv_symm_app_yoneda _ _ _ X).trans (by simp)

theorem mapComp_inv_app_yoneda {D' : Type*} [Category.{v} D'] (f : C ⥤ D) (g : D ⥤ D') (X : C) :
    (mapComp f g).inv.app (Ind.yoneda.obj X) = (map g).map ((mapIso f).hom.app X) ≫
      (mapIso g).hom.app (f.obj X) ≫ (mapIso (f ⋙ g)).inv.app X :=
  (natTransEquiv_symm_app_yoneda _ _ _ X).trans (by simp)

theorem mapIso_id_inv_naturality {X Y : C} (a : X ⟶ Y) :
    (mapIso (𝟭 C)).inv.app X ≫ (map (𝟭 C)).map (Ind.yoneda.map a) =
      Ind.yoneda.map a ≫ (mapIso (𝟭 C)).inv.app Y :=
  ((mapIso (𝟭 C)).inv.naturality a).symm

/-- If `g` is right adjoint to `f`, then `Ind(g)` is right adjoint to `Ind(f)`. -/
noncomputable def mapAdjunction {f : C ⥤ D} {g : D ⥤ C} (adj : f ⊣ g) : map f ⊣ map g :=
  Adjunction.mkOfUnitCounit
    { unit := mapId.inv ≫ mapNatTrans adj.unit ≫ (mapComp f g).hom
      counit := (mapComp g f).inv ≫ mapNatTrans adj.counit ≫ mapId.hom
      left_triangle := (natTransEquiv _ _).injective (by
        ext X
        have h₁ := ((mapComp g f).inv ≫ mapNatTrans adj.counit ≫ mapId.hom).naturality
          ((mapIso f).inv.app X)
        have h₂ := (mapIso f).hom.naturality (adj.unit.app X)
        have h₃ := mapIso_id_inv_naturality (adj.counit.app (f.obj X))
        simp [mapId_inv_app_yoneda, mapId_hom_app_yoneda, mapNatTrans_app_yoneda,
          mapComp_hom_app_yoneda, mapComp_inv_app_yoneda] at h₁ h₂ ⊢
        rw [h₁, ← Functor.map_comp_assoc (map f) ((mapIso g).inv.app (f.obj X)),
          Iso.inv_hom_id_app]
        simp only [Functor.comp_obj, Functor.map_id, Category.id_comp]
        rw [reassoc_of% h₂, reassoc_of% h₃, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
          adj.left_triangle_components]
        simp)
      right_triangle := (natTransEquiv _ _).injective (by
        ext Y
        have h₁ := (mapId.inv ≫ mapNatTrans adj.unit ≫ (mapComp f g).hom).naturality
          ((mapIso g).hom.app Y)
        have h₂ := (mapIso g).inv.naturality (adj.counit.app Y)
        have h₃ := congrArg (map g).map (mapIso_id_inv_naturality (adj.counit.app Y))
        rw [Functor.map_comp, Functor.map_comp] at h₃
        simp [mapId_inv_app_yoneda, mapId_hom_app_yoneda, mapNatTrans_app_yoneda,
          mapComp_hom_app_yoneda, mapComp_inv_app_yoneda] at h₁ h₂ ⊢
        rw [← reassoc_of% h₁, reassoc_of% h₃,
          ← Functor.map_comp_assoc (map g) ((mapIso f).inv.app (g.obj Y)), Iso.inv_hom_id_app]
        simp only [Functor.comp_obj, Functor.map_id, Category.id_comp]
        rw [← reassoc_of% h₂, ← Functor.map_comp_assoc Ind.yoneda, adj.right_triangle_components,
          ← Functor.map_comp (map g) ((mapIso (𝟭 D)).inv.app Y), Iso.inv_hom_id_app]
        simp) }

/-- A functor that admits an ind-adjoint is right exact. -/
theorem preservesFiniteColimits_of_hasIndAdjoint (hf : f.HasIndAdjoint) :
    PreservesFiniteColimits f := by
  have := (map_isLeftAdjoint_iff f).2 hf
  have : PreservesColimitsOfSize.{0, 0} (map f) :=
    (Adjunction.ofIsLeftAdjoint (map f)).leftAdjoint_preservesColimits
  have h (J : Type) [SmallCategory J] [FinCategory J] :
      PreservesColimitsOfShape J (f ⋙ Ind.yoneda) :=
    preservesColimitsOfShape_of_natIso (mapIso f)
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_reflects_of_preserves f Ind.yoneda⟩

/-- A right exact functor from a small category with finite colimits admits an ind-adjoint. -/
theorem hasIndAdjoint_of_preservesFiniteColimits {C : Type v} [SmallCategory C]
    [HasFiniteColimits C] {D : Type u'} [Category.{v} D] (f : C ⥤ D) [PreservesFiniteColimits f] :
    f.HasIndAdjoint := fun Y ↦ by
  have : PreservesFiniteLimits f.op := preservesFiniteLimits_op f
  rw [isIndObject_iff_preservesFiniteLimits]
  exact ⟨fun J _ _ ↦ inferInstance⟩

end

end Ind

end CategoryTheory
