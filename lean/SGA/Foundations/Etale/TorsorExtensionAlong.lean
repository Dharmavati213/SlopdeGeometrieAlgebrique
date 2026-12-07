/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageLift

/-!
# Equivariant maps defined along a functor

* `Torsor.exists_equivariant_extension_along`: let `u : C ⥤ D` be a functor between sites and `P` a torsor on `D` such that
  `D` is covered by objects over some `u(T)` on which `P` has a section. An equivariant map from `P` to a sheaf with an action is
  determined by its values over the objects `u(T)`, and any natural equivariant family of such values extends.
-/

universe w v u v' u'

open CategoryTheory Opposite

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} (u : C ⥤ D)
  {G : Dᵒᵖ ⥤ GrpCat.{w}} (P : Torsor K G) {A : Dᵒᵖ ⥤ Type w} (hA : Presieve.IsSheaf K A)
  (act : ∀ U : D, G.obj (op U) → A.obj (op U) → A.obj (op U))
  (act_mul : ∀ (U : D) (g g' : G.obj (op U)) (a : A.obj (op U)), act U (g * g') a = act U g (act U g' a))
  (act_map : ∀ {U V : D} (f : V ⟶ U) (g : G.obj (op U)) (a : A.obj (op U)),
    A.map f.op (act U g a) = act V (G.map f.op g) (A.map f.op a))
  (θ : ∀ T : C, P.obj.obj (op (u.obj T)) → A.obj (op (u.obj T)))
  (hθ : ∀ {T T' : C} (f : T' ⟶ T) (x : P.obj.obj (op (u.obj T))),
    A.map (u.map f).op (θ T x) = θ T' (P.obj.map (u.map f).op x))
  (hθs : ∀ (T : C) (g : G.obj (op (u.obj T))) (x : P.obj.obj (op (u.obj T))), θ T (g • x) = act _ g (θ T x))
  (hprod : ∀ {W : D} {T₁ T₂ : C} (v₁ : W ⟶ u.obj T₁) (v₂ : W ⟶ u.obj T₂),
    ∃ (T : C) (p₁ : T ⟶ T₁) (p₂ : T ⟶ T₂) (v : W ⟶ u.obj T), v ≫ u.map p₁ = v₁ ∧ v ≫ u.map p₂ = v₂)
  (hloc : ∀ W : D, ∃ S ∈ K W, ∀ ⦃Z : D⦄ (z : Z ⟶ W), S z →
    ∃ T : C, Nonempty (Z ⟶ u.obj T) ∧ Nonempty (P.obj.obj (op (u.obj T))))

/-- The sections of `P` that come from an object `u(T)`, with the corresponding values. -/
def alongPresheaf : Dᵒᵖ ⥤ Type w where
  obj W := {y : P.obj.obj W × A.obj W // ∃ (T : C) (v : W.unop ⟶ u.obj T) (q : P.obj.obj (op (u.obj T))),
    y.1 = P.obj.map v.op q ∧ y.2 = A.map v.op (θ T q)}
  map {W W'} f := ↾fun y ↦ ⟨(P.obj.map f y.1.1, A.map f y.1.2), by
    obtain ⟨T, v, q, h₁, h₂⟩ := y.2
    refine ⟨T, f.unop ≫ v, q, ?_, ?_⟩
    · rw [h₁, op_comp, Functor.map_comp_apply]
      rfl
    · rw [h₂, op_comp, Functor.map_comp_apply]
      rfl⟩
  map_id W := ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (P.obj.map_id W) y.1.1) (ConcreteCategory.congr_hom (A.map_id W) y.1.2))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom (P.obj.map_comp f g) y.1.1) (ConcreteCategory.congr_hom (A.map_comp f g) y.1.2))

include hA act_mul act_map hθ hθs hprod hloc in
/-- A natural equivariant family of values over the objects `u(T)` extends to an equivariant map. -/
theorem exists_equivariant_extension_along : ∃ Θ : P.obj ⟶ A,
    (∀ (T : C) (x : P.obj.obj (op (u.obj T))), Θ.app _ x = θ T x) ∧
      ∀ (U : D) (g : G.obj (op U)) (p : P.obj.obj (op U)), Θ.app _ (g • p) = act U g (Θ.app _ p) := by
  let B := alongPresheaf u P θ
  let ι : B ⟶ P.obj := { app := fun W ↦ ↾fun y ↦ y.1.1, naturality := fun W W' f ↦ rfl }
  let τ : B ⟶ A := { app := fun W ↦ ↾fun y ↦ y.1.2, naturality := fun W W' f ↦ rfl }
  obtain ⟨Θ, h₁, h₂⟩ := P.exists_equivariant_extension hA act act_mul act_map ι τ (fun W ↦ by
    obtain ⟨S, hS, h⟩ := hloc W
    refine ⟨S, hS, fun Z z hz ↦ ?_⟩
    obtain ⟨T, ⟨v⟩, ⟨q⟩⟩ := h z hz
    exact ⟨⟨(P.obj.map v.op q, A.map v.op (θ T q)), T, v, q, rfl, rfl⟩⟩) (by
    rintro W g ⟨⟨x, a⟩, T₁, v₁, q₁, hx, ha⟩ ⟨⟨y, b⟩, T₂, v₂, q₂, hy, hb⟩ (h : y = g • x)
    change b = act W g a
    dsimp only at hx ha hy hb
    obtain ⟨T, p₁, p₂, v, rfl, rfl⟩ := hprod v₁ v₂
    have hx' : x = P.obj.map v.op (P.obj.map (u.map p₁).op q₁) := by rw [hx, op_comp, Functor.map_comp_apply]
    have hy' : y = P.obj.map v.op (P.obj.map (u.map p₂).op q₂) := by rw [hy, op_comp, Functor.map_comp_apply]
    have ha' : a = A.map v.op (θ T (P.obj.map (u.map p₁).op q₁)) := by rw [ha, op_comp, Functor.map_comp_apply, hθ]
    have hb' : b = A.map v.op (θ T (P.obj.map (u.map p₂).op q₂)) := by rw [hb, op_comp, Functor.map_comp_apply, hθ]
    let c := P.diff (P.obj.map (u.map p₁).op q₁) (P.obj.map (u.map p₂).op q₂)
    have hc : c • P.obj.map (u.map p₁).op q₁ = P.obj.map (u.map p₂).op q₂ := P.diff_smul _ _
    have hg : G.map v.op c = g := by
      apply P.smul_left_injective x
      change G.map v.op c • x = g • x
      rw [← h, hy', ← hc, P.map_smul', ← hx']
    rw [hb', ← hc, hθs, act_map, hg, ← ha'])
  exact ⟨Θ, fun T x ↦ h₁ (u.obj T) ⟨(x, θ T x), T, 𝟙 _, x, by simp, by simp⟩, h₂⟩

end CategoryTheory.Torsor
