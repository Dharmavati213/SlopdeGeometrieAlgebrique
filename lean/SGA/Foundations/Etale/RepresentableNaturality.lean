/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Representable

/-!
# The inverse image of a represented sheaf, as a functor

The inverse image along `f : X ⟶ Y` of the sheaf represented by an étale `Y`-scheme `W` is represented by
`X ×_Y W` (`Scheme.etalePullbackYonedaIso`). Here: this isomorphism is compatible with the morphisms of étale
`Y`-schemes (`Scheme.etalePullbackYonedaIso_hom_naturality`).
-/

universe v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C D : Type*} [Category.{v} C] [Category.{v} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} [J.Subcanonical] [K.Subcanonical] {u : C ⥤ D}
  [u.IsContinuous J K] {L : Sheaf J (Type v) ⥤ Sheaf K (Type v)}

lemma yonedaObjLeftAdjointIso_hom_eq (adj : L ⊣ u.sheafPushforwardContinuous (Type v) J K) (c : C) :
    (yonedaObjLeftAdjointIso adj c).hom =
      (adj.homEquiv _ _).symm (J.yonedaEquiv.symm (K.yonedaEquiv (𝟙 (K.yoneda.obj (u.obj c))))) :=
  rfl

lemma yonedaObjLeftAdjointIso_naturality (adj : L ⊣ u.sheafPushforwardContinuous (Type v) J K)
    {c d : C} (a : c ⟶ d) :
    L.map (J.yoneda.map a) ≫ (yonedaObjLeftAdjointIso adj d).hom =
      (yonedaObjLeftAdjointIso adj c).hom ≫ K.yoneda.map (u.map a) := by
  rw [yonedaObjLeftAdjointIso_hom_eq, yonedaObjLeftAdjointIso_hom_eq, ← adj.homEquiv_naturality_left_symm,
    ← adj.homEquiv_naturality_right_symm]
  congr 1
  let x (e : C) : ((u.sheafPushforwardContinuous (Type v) J K).obj (K.yoneda.obj (u.obj e))).obj.obj (op e) :=
    K.yonedaEquiv (𝟙 (K.yoneda.obj (u.obj e)))
  have key : ((u.sheafPushforwardContinuous (Type v) J K).obj (K.yoneda.obj (u.obj d))).obj.map a.op (x d) =
      ((u.sheafPushforwardContinuous (Type v) J K).map (K.yoneda.map (u.map a))).hom.app (op c) (x c) :=
    (Category.comp_id (u.map a)).trans (Category.id_comp (u.map a)).symm
  exact ((J.yonedaEquiv_symm_naturality_left a _ (x d)).trans (congrArg J.yonedaEquiv.symm key)).trans
    (J.yonedaEquiv_symm_naturality_right c _ (x c)).symm

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The isomorphism `f^* h_W ≅ h_{X ×_Y W}` is compatible with the morphisms `W ⟶ W'`. -/
@[reassoc]
lemma etalePullbackYonedaIso_hom_naturality {W W' : Y.Etale} (a : W ⟶ W') :
    (etalePullback f).map ((etaleYoneda Y).map a) ≫ (etalePullbackYonedaIso f W').hom =
      (etalePullbackYonedaIso f W).hom ≫ (etaleYoneda X).map ((Etale.pullback f).map a) :=
  GrothendieckTopology.yonedaObjLeftAdjointIso_naturality (etaleAdjunction f) a

/-- For `A` and `B` represented by étale `Y`-schemes `W` and `W'`, the inverse image along `f` is bijective on
the morphisms `A ⟶ B` if base change is bijective on the morphisms `W ⟶ W'`. -/
lemma bijective_etalePullback_map {W W' : Y.Etale} {A B : Sheaf Y.smallEtaleTopology (Type u)}
    (iA : (etaleYoneda Y).obj W ≅ A) (iB : (etaleYoneda Y).obj W' ≅ B)
    (h : Function.Bijective ((Etale.pullback f).map : (W ⟶ W') → _)) :
    Function.Bijective ((etalePullback f).map : (A ⟶ B) → _) := by
  let α : (W ⟶ W') → (A ⟶ B) := fun a ↦ iA.inv ≫ (etaleYoneda Y).map a ≫ iB.hom
  have hα : Function.Bijective α := by
    have h₁ : Function.Bijective ((etaleYoneda Y).map : (W ⟶ W') → _) :=
      (etaleYonedaFullyFaithful Y).map_bijective W W'
    have h₂ : Function.Bijective fun b : (etaleYoneda Y).obj W ⟶ (etaleYoneda Y).obj W' ↦
        iA.inv ≫ b ≫ iB.hom := (iA.homCongr iB).bijective
    exact h₂.comp h₁
  let jA := (etalePullback f).mapIso iA
  let jB := (etalePullback f).mapIso iB
  let β : ((Etale.pullback f).obj W ⟶ (Etale.pullback f).obj W') →
      ((etalePullback f).obj A ⟶ (etalePullback f).obj B) := fun b ↦
    jA.inv ≫ ((etalePullbackYonedaIso f W).hom ≫ (etaleYoneda X).map b ≫
      (etalePullbackYonedaIso f W').inv) ≫ jB.hom
  have hβ : Function.Bijective β := by
    have h₁ : Function.Bijective ((etaleYoneda X).map :
        ((Etale.pullback f).obj W ⟶ (Etale.pullback f).obj W') → _) :=
      (etaleYonedaFullyFaithful X).map_bijective _ _
    have h₂ := ((etalePullbackYonedaIso f W).symm.homCongr (etalePullbackYonedaIso f W').symm).bijective
    have h₃ := (jA.homCongr jB).bijective
    exact (h₃.comp h₂).comp h₁
  have hcomm : ((etalePullback f).map : (A ⟶ B) → _) ∘ α = β ∘ (Etale.pullback f).map := by
    funext a
    simp only [Function.comp_apply, α, β, jA, jB, Functor.map_comp, Functor.mapIso_inv, Functor.mapIso_hom]
    rw [← etalePullbackYonedaIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have h₄ : Function.Bijective (((etalePullback f).map : (A ⟶ B) → _) ∘ α) := hcomm ▸ hβ.comp h
  exact (Function.Bijective.of_comp_iff _ hα).mp h₄

end AlgebraicGeometry.Scheme
