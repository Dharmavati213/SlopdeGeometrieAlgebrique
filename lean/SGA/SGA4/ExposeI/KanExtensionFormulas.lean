/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# SGA 4, Exposé I, 5.1–5.5: the functors `u_!`, `u^*` and `u_*`

Let `u : C → C'` be a functor, with `C` small. Between categories of presheaves, `u^*` is
composition with `u`; `u_!` is its left adjoint and `u_*` its right adjoint (mathlib: `u.op.lan`
and `u.op.ran`).

* 5.1: `u_!` and `u_*` exist for presheaves with values in any category `D` with colimits, limits.
* 5.4: formulas for `u_!` and `u_*` on presheaves of sets; `u_!` extends `u`.
* 5.5, 5.5.1, 5.5.2: if `v` is left adjoint to `u`, then `v^* = u_!` and `v_* = u^*`.

In SGA 5.4, `C'` need not be small. The same holds here.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section AnyValues

variable {C : Type w} [SmallCategory C] {C' : Type u} [Category.{w} C'] (f : C ⥤ C')
  (D : Type u') [Category.{v'} D]

/-- I.5.1, left adjoint: if `C` is small and `D` has small colimits, then `u^*` has a left adjoint
`u_!`. -/
theorem restriction_isRightAdjoint [HasColimitsOfSize.{w, w} D] :
    ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ D).obj f.op).IsRightAdjoint :=
  (f.op.lanAdjunction D).isRightAdjoint

/-- I.5.1, right adjoint: if `C` is small and `D` has small limits, then `u^*` has a right adjoint
`u_*`. -/
theorem restriction_isLeftAdjoint [HasLimitsOfSize.{w, w} D] :
    ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ D).obj f.op).IsLeftAdjoint :=
  (f.op.ranAdjunction D).isLeftAdjoint

variable {D}

/-- I.5.1.1: `u_! F (Y)` is the colimit of the `F(X)`, over the arrows `Y → u(X)`. -/
noncomputable def lanObjIsoColimit [HasColimitsOfSize.{w, w} D] (F : Cᵒᵖ ⥤ D) (Y : C'ᵒᵖ) :
    (f.op.lan.obj F).obj Y ≅ colimit (CostructuredArrow.proj f.op Y ⋙ F) :=
  f.op.leftKanExtensionObjIsoColimit F Y

/-- I.5.2: `u_!` is left exact, if `u` is left exact (mathlib: representably flat, which is the same
when `C` has finite limits) and if in `D` filtered colimits commute with finite limits. Here `D` is
a category of sets with more structure, as in mathlib's theorem. -/
theorem lan_preservesFiniteLimits_of_concrete {E : Type (w + 1)} [LargeCategory E]
    {FE : E → E → Type*} {CE : E → Type w} [∀ X Y, FunLike (FE X Y) (CE X) (CE Y)]
    [ConcreteCategory.{w} E FE] [HasLimits E] [HasColimits E] [ReflectsLimits (forget E)]
    [PreservesFilteredColimits (forget E)] [PreservesLimits (forget E)]
    {C : Type w} [SmallCategory C] {D : Type w} [SmallCategory D] (f : C ⥤ D)
    [RepresentablyFlat f] :
    PreservesFiniteLimits (f.op.lan : (Cᵒᵖ ⥤ E) ⥤ (Dᵒᵖ ⥤ E)) :=
  lan_preservesFiniteLimits_of_flat E f

end AnyValues

section Sets

variable {C : Type w} [SmallCategory C] {C' : Type u} [Category.{w} C'] (f : C ⥤ C')

/-- I.5.4 (1): `u^*` commutes with limits and colimits. -/
theorem restriction_preserves :
    PreservesLimitsOfSize.{w, w} ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op) ∧
      PreservesColimitsOfSize.{w, w} ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op) :=
  ⟨(f.op.lanAdjunction (Type w)).rightAdjoint_preservesLimits,
    (f.op.ranAdjunction (Type w)).leftAdjoint_preservesColimits⟩

/-- I.5.4 (2): `u_*` commutes with limits. -/
theorem ran_preservesLimits :
    PreservesLimitsOfSize.{w, w} (f.op.ran : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) :=
  (f.op.ranAdjunction (Type w)).rightAdjoint_preservesLimits

/-- I.5.4 (2): `u_* F (Y) = Hom(u^*(Y), F)`. -/
noncomputable def ranObjEquiv (F : Cᵒᵖ ⥤ Type w) (Y : C') :
    (f.op.ran.obj F).obj (op Y) ≃ (f.op ⋙ yoneda.obj Y ⟶ F) :=
  yonedaEquiv.symm.trans ((f.op.ranAdjunction (Type w)).homEquiv (yoneda.obj Y) F).symm

/-- I.5.4 (3): `u_!` commutes with colimits. -/
theorem lan_preservesColimits :
    PreservesColimitsOfSize.{w, w} (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) :=
  (f.op.lanAdjunction (Type w)).leftAdjoint_preservesColimits

/-- I.5.4 (3): `u_!` extends `u`: on the presheaf of `X` it gives the presheaf of `u(X)`. (SGA
chooses `u_!` so that this isomorphism is an equality.) -/
noncomputable def yonedaCompLanIso :
    yoneda ⋙ (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) ≅ f ⋙ yoneda :=
  NatIso.ofComponents
    (fun X => Functor.leftKanExtensionUnique (f.op.lan.obj (yoneda.obj X))
      (f.op.lanUnit.app (yoneda.obj X)) (yoneda.obj (f.obj X)) (yonedaMap f X))
    (fun {X Y} g => by
      apply Functor.hom_ext_of_isLeftKanExtension (f.op.lan.obj (yoneda.obj X))
        (f.op.lanUnit.app (yoneda.obj X))
      have h := f.op.lanUnit.naturality (yoneda.map g)
      have hX : ∀ Z : C, f.op.lanUnit.app (yoneda.obj Z) ≫ Functor.whiskerLeft f.op
          (Functor.leftKanExtensionUnique (f.op.lan.obj (yoneda.obj Z))
            (f.op.lanUnit.app (yoneda.obj Z)) (yoneda.obj (f.obj Z)) (yonedaMap f Z)).hom =
          yonedaMap f Z := fun Z => by
        simp [Functor.leftKanExtensionUnique, Functor.leftKanExtensionUniqueOfIso]
      have e₁ : f.op.lanUnit.app (yoneda.obj X) ≫ Functor.whiskerLeft f.op
          (f.op.lan.map (yoneda.map g)) = yoneda.map g ≫ f.op.lanUnit.app (yoneda.obj Y) := h.symm
      have e₂ : yonedaMap f X ≫ Functor.whiskerLeft f.op (yoneda.map (f.map g)) =
          yoneda.map g ≫ yonedaMap f Y := by
        ext Z t
        exact (f.map_comp t g).symm
      dsimp only [Functor.comp_obj, Functor.comp_map]
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, reassoc_of% e₁, hX,
        reassoc_of% (hX X), e₂])

/-- I.5.4 (3): `u_! F` is the colimit of the presheaves of the `u(X)`, over the pairs of an object
`X` and a section of `F` on `X`. -/
theorem nonempty_lanObjIsoColimit (F : Cᵒᵖ ⥤ Type w) :
    Nonempty (f.op.lan.obj F ≅ colimit (CostructuredArrow.proj yoneda F ⋙ f ⋙ yoneda)) := by
  have := lan_preservesColimits f
  have h := isColimitOfPreserves (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w))
    (Presheaf.isColimitTautologicalCocone F)
  let e : (CostructuredArrow.proj yoneda F ⋙ yoneda) ⋙
      (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) ≅
      CostructuredArrow.proj yoneda F ⋙ f ⋙ yoneda :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (yonedaCompLanIso f)
  exact ⟨(h.coconePointsIsoOfNatIso (colimit.isColimit _) e)⟩

end Sets

section Adjoint

variable {C : Type w} [SmallCategory C] {C' : Type w} [SmallCategory C'] {f : C ⥤ C'} {v : C' ⥤ C}

/-- I.5.5: if `v` is left adjoint to `u`, then `v^* = u_!` (as functors from presheaves on `C` to
presheaves on `C'`). -/
noncomputable def restrictionIsoLan (adj : v ⊣ f) :
    (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (Type w)).obj v.op ≅ f.op.lan :=
  Adjunction.leftAdjointUniq (adj.op.whiskerLeft (Type w)) (f.op.lanAdjunction (Type w))

/-- I.5.5: if `v` is left adjoint to `u`, then `v_* = u^*` (as functors from presheaves on `C'` to
presheaves on `C`). -/
noncomputable def ranIsoRestriction (adj : v ⊣ f) :
    v.op.ran ≅ (Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op :=
  Adjunction.rightAdjointUniq (v.op.ranAdjunction (Type w)) (adj.op.whiskerLeft (Type w))

/-- I.5.5, compatibility: the isomorphism `v^* = u_!` carries the unit `id → u^* v^*` to the unit
`id → u^* u_!`. -/
theorem unit_restrictionIsoLan (adj : v ⊣ f) (F : Cᵒᵖ ⥤ Type w) :
    (adj.op.whiskerLeft (Type w)).unit.app F ≫
      Functor.whiskerLeft f.op ((restrictionIsoLan adj).hom.app F) =
      (f.op.lanAdjunction (Type w)).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app (adj.op.whiskerLeft (Type w)) _ F

/-- I.5.5.1: if `u` has a left adjoint, then `u_!` commutes with limits. -/
theorem lan_preservesLimits_of_isRightAdjoint [f.IsRightAdjoint] :
    PreservesLimitsOfSize.{w, w} (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) :=
  have : PreservesLimitsOfSize.{w, w} ((Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (Type w)).obj
      f.leftAdjoint.op) :=
    (f.leftAdjoint.op.lanAdjunction (Type w)).rightAdjoint_preservesLimits
  preservesLimits_of_natIso (restrictionIsoLan (Adjunction.ofIsRightAdjoint f))

/-- I.5.5.2: if `v` is left adjoint to `u`, then `v_!`, `v^* = u_!`, `v_* = u^*`, `u_*` is a
sequence of four functors, each left adjoint to the next. -/
noncomputable def adjunctionOfAdjoint (adj : v ⊣ f) :
    (v.op.lan ⊣ (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w))) ×
      ((f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) ⊣ v.op.ran) ×
      ((v.op.ran : (C'ᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) ⊣ f.op.ran) :=
  ⟨(v.op.lanAdjunction (Type w)).ofNatIsoRight (restrictionIsoLan adj),
    (f.op.lanAdjunction (Type w)).ofNatIsoRight (ranIsoRestriction adj).symm,
    (f.op.ranAdjunction (Type w)).ofNatIsoLeft (ranIsoRestriction adj).symm⟩

end Adjoint

end SGA.SGA4.ExposeI
