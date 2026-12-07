/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperSmoothRegularGroup

/-!
# Fundamental groups: how the maps compose

Let `g₁ : T ⟶ S` and `g₂ : S ⟶ R`. The image of a geometric point `y` of `T` in `R` has two names, `y ≫ (g₁ ≫ g₂)` and `(y ≫ g₁) ≫ g₂`.

* `FundamentalGroup.map_comp_map`: the composite of the maps of fundamental groups is the map of the composite, up to this change of name.
* `FundamentalGroup.map_comp_map_of_square`: the same for a commutative square.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {Ω : Type u} [Field Ω] {T S S' R : Scheme.{u}}

/-- The change of name of a base point. -/
noncomputable abbrev nameChange {x x' : Spec (.of Ω) ⟶ S} (h : x = x') : FundamentalGroup x ≃* FundamentalGroup x' :=
  (ExposeV.FEt.fiberCongr Ω h).conjAut

lemma nameChange_refl (x : Spec (.of Ω) ⟶ S) (σ : FundamentalGroup x) : nameChange (rfl : x = x) σ = σ := by
  simp only [nameChange, ExposeV.FEt.fiberCongr, eqToIso_refl, Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans]
  exact Iso.trans_refl σ

lemma nameChange_trans {x x' x'' : Spec (.of Ω) ⟶ S} (h : x = x') (h' : x' = x'') (σ : FundamentalGroup x) :
    nameChange h' (nameChange h σ) = nameChange (h.trans h') σ := by
  subst h h'
  rw [nameChange_refl, nameChange_refl]

lemma map_nameChange (f : S ⟶ R) {x x' : Spec (.of Ω) ⟶ S} (h : x = x') (σ : FundamentalGroup x) :
    FundamentalGroup.map f x' (nameChange h σ) = nameChange (congrArg (· ≫ f) h) (FundamentalGroup.map f x σ) :=
  DFunLike.congr_fun (FundamentalGroup.map_comp_conjAut_fiberCongr f h) σ

/-- The maps for two equal morphisms. -/
lemma map_congr {f f' : S ⟶ R} (h : f = f') (x : Spec (.of Ω) ⟶ S) (σ : FundamentalGroup x) :
    FundamentalGroup.map f' x σ = nameChange (congrArg (x ≫ ·) h) (FundamentalGroup.map f x σ) := by
  subst h
  rw [nameChange_refl]

/-- The composite of the maps of fundamental groups is the map of the composite, up to the change of name of the base point. -/
theorem FundamentalGroup.map_comp_map (g₁ : T ⟶ S) (g₂ : S ⟶ R) (y : Spec (.of Ω) ⟶ T) (σ : FundamentalGroup y) :
    FundamentalGroup.map g₂ (y ≫ g₁) (FundamentalGroup.map g₁ y σ) = nameChange (Category.assoc y g₁ g₂).symm (FundamentalGroup.map (g₁ ≫ g₂) y σ) := by
  let ρ : ExposeV.FEt.pullback (g₁ ≫ g₂) ≅ ExposeV.FEt.pullback g₂ ⋙ ExposeV.FEt.pullback g₁ := MorphismProperty.Over.pullbackComp g₁ g₂ (g₁ ≫ g₂) rfl
  let E₀ : (ExposeV.FEt.pullback g₂ ⋙ ExposeV.FEt.pullback g₁) ⋙ ExposeV.FEt.fiber Ω y ≅ ExposeV.FEt.fiber Ω ((y ≫ g₁) ≫ g₂) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (fiberPullbackIso g₁ y) ≪≫ fiberPullbackIso g₂ (y ≫ g₁)
  let e := fiberPullbackIso (g₁ ≫ g₂) y
  let φ : ExposeV.FEt.fiber Ω (y ≫ g₁ ≫ g₂) ≅ ExposeV.FEt.fiber Ω ((y ≫ g₁) ≫ g₂) := e.symm ≪≫ Functor.isoWhiskerRight ρ _ ≪≫ E₀
  have h₁ : (FundamentalGroup.map g₂ (y ≫ g₁)).comp (FundamentalGroup.map g₁ y) = φ.conjAut.toMonoidHom.comp (FundamentalGroup.map (g₁ ≫ g₂) y) := by
    rw [FundamentalGroup.map_eq_autHom (g₁ ≫ g₂) y, ← autHom_trans, Iso.self_symm_id_assoc, autHom_congr, FundamentalGroup.map_eq_autHom,
      FundamentalGroup.map_eq_autHom, autHom_comp]
  have h₂ : φ = ExposeV.FEt.fiberCongr Ω (Category.assoc y g₁ g₂).symm := by
    refine Iso.ext (NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ExposeV.FEt.fiber_ext_point Ω ?_))
    let z := e.inv.app X x
    have hz : e.hom.app X z = x := congr($(e.inv_hom_id_app X) x)
    have hx : ExposeV.FEt.fiberPoint Ω x = ExposeV.FEt.fiberPoint Ω z ≫ ExposeV.FEt.proj (g₁ ≫ g₂) X := by
      rw [← hz]
      exact ExposeV.FEt.fiberPoint_pullbackFiberIso Ω (g₁ ≫ g₂) y X z
    let z' := (ExposeV.FEt.fiber Ω y).map (ρ.hom.app X) z
    have hz' : ExposeV.FEt.fiberPoint Ω z' = ExposeV.FEt.fiberPoint Ω z ≫ (ρ.hom.app X).left := ExposeV.FEt.fiberPoint_map Ω (ρ.hom.app X) z
    have h₃ : ExposeV.FEt.fiberPoint Ω (φ.hom.app X x) =
        (ExposeV.FEt.fiberPoint Ω z' ≫ ExposeV.FEt.proj g₁ ((ExposeV.FEt.pullback g₂).obj X)) ≫ ExposeV.FEt.proj g₂ X :=
      (ExposeV.FEt.fiberPoint_pullbackFiberIso Ω g₂ (y ≫ g₁) X _).trans
        (congrArg (· ≫ ExposeV.FEt.proj g₂ X) (ExposeV.FEt.fiberPoint_pullbackFiberIso Ω g₁ y _ z'))
    have h₄ : (ρ.hom.app X).left ≫ ExposeV.FEt.proj g₁ ((ExposeV.FEt.pullback g₂).obj X) ≫ ExposeV.FEt.proj g₂ X = ExposeV.FEt.proj (g₁ ≫ g₂) X :=
      MorphismProperty.Over.pullbackComp_left_fst_fst g₁ g₂ X
    rw [h₃, hz', Category.assoc, Category.assoc, h₄, ExposeV.FEt.fiberPoint_fiberCongr, hx]
  rw [h₂] at h₁
  exact DFunLike.congr_fun h₁ σ

/-- The maps of fundamental groups for a commutative square. -/
theorem FundamentalGroup.map_comp_map_of_square {g₁ : T ⟶ S} {g₂ : S ⟶ R} {h₁ : T ⟶ S'} {h₂ : S' ⟶ R} (w : g₁ ≫ g₂ = h₁ ≫ h₂) (y : Spec (.of Ω) ⟶ T)
    (σ : FundamentalGroup y) : FundamentalGroup.map g₂ (y ≫ g₁) (FundamentalGroup.map g₁ y σ) =
      nameChange (by rw [Category.assoc, Category.assoc, w]) (FundamentalGroup.map h₂ (y ≫ h₁) (FundamentalGroup.map h₁ y σ)) := by
  rw [FundamentalGroup.map_comp_map, FundamentalGroup.map_comp_map, nameChange_trans, map_congr w.symm, nameChange_trans]

end SGA.SGA1.ExposeXIII
