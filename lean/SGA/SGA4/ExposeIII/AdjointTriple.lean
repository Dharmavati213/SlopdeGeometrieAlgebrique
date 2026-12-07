/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Sites.Subcanonical
import SGA.SGA4.ExposeIII.Functoriality
import StacksFrontier.CategoryTheory.Sites.Localization.PushforwardAdjunction

/-!
# SGA 4, Exposé III, 2.5 and 2.6: adjoint functors between sites

* 2.5, last part: if `v` is left adjoint to `u`, `v` is cocontinuous and `u` is continuous, then
  `v_* = u_s` (`pushforwardCocontinuousIso`).
* 2.6: let `u` be continuous and cocontinuous, so that `u^*` has a left adjoint `u_!` and a right
  adjoint `u_*`. Then `u_!` is fully faithful if and only if `u_*` is
  (`fullyFaithful_lowerShriek_iff`). If `u` is fully faithful, both are
  (`fullyFaithfulLowerShriek`). Conversely, if `u_!` is fully faithful and the two topologies are
  subcanonical, then `u` is fully faithful (`fullyFaithful_of_lowerShriek`).
-/

universe w w' v v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- III.2.5, last part: let `v : C → D` be left adjoint to `u : D → C`, with `v` cocontinuous and
`u` continuous. Then the direct image along `v` is the functor `F ↦ F ∘ u`. -/
noncomputable def pushforwardCocontinuousIso (A : Type w) [Category.{w'} A] {v : C ⥤ D} {u : D ⥤ C}
    (adj : v ⊣ u) [v.IsCocontinuous J K] [u.IsContinuous K J]
    [∀ F : Cᵒᵖ ⥤ A, v.op.HasPointwiseRightKanExtension F] :
    v.sheafPushforwardCocontinuous A J K ≅ u.sheafPushforwardContinuous A K J :=
  adj.sheafPushforwardCocontinuousIso A

section Triple

variable (A : Type w) [Category.{w'} A] (u : C ⥤ D) [u.IsContinuous J K] [u.IsCocontinuous J K]
  [HasWeakSheafify K A] [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]

/-- III.2.6: the functors `u_!`, `u^*` and `u_*`, each left adjoint to the next. -/
noncomputable def lowerShriekTriple :
    Adjunction.Triple (Functor.sheafPullbackConstruction.sheafPullback u A J K)
      (u.sheafPushforwardContinuous A J K) (u.sheafPushforwardCocontinuous A J K) where
  adj₁ := u.sheafAdjunctionLowerShriek A J K
  adj₂ := u.sheafAdjunctionCocontinuous A J K

/-- III.2.6: `u_!` is fully faithful if and only if `u_*` is. -/
noncomputable def fullyFaithful_lowerShriek_iff :
    (Functor.sheafPullbackConstruction.sheafPullback u A J K).FullyFaithful ≃
      (u.sheafPushforwardCocontinuous A J K).FullyFaithful :=
  (lowerShriekTriple J K A u).fullyFaithfulEquiv

/-- III.2.6: if `u` is fully faithful, then `u_!` is fully faithful. -/
noncomputable def fullyFaithfulLowerShriek [u.Full] [u.Faithful] :
    (Functor.sheafPullbackConstruction.sheafPullback u A J K).FullyFaithful := by
  have h : IsIso (lowerShriekTriple J K A u).adj₂.counit :=
    isIso_sheafAdjunctionCocontinuous_counit J K u
  have h' : IsIso (lowerShriekTriple J K A u).adj₁.unit :=
    (lowerShriekTriple J K A u).isIso_unit_iff_isIso_counit.2 h
  exact (lowerShriekTriple J K A u).adj₁.fullyFaithfulLOfIsIsoUnit

end Triple

section Converse

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [J.Subcanonical] [K.Subcanonical]
  {u : C ⥤ D} [u.IsContinuous J K] {L : Sheaf J (Type v) ⥤ Sheaf K (Type v)}

/-- The map from the sheaf of `Y` to `(sheaf of u Y) ∘ u` which sends `f` to `u f`. -/
noncomputable def yonedaComparison (u : C ⥤ D) [u.IsContinuous J K] (Y : C) :
    J.yoneda.obj Y ⟶ (u.sheafPushforwardContinuous (Type v) J K).obj (K.yoneda.obj (u.obj Y)) :=
  J.yonedaEquiv.symm (K.yonedaEquiv (𝟙 (K.yoneda.obj (u.obj Y))))

theorem yonedaComparison_app {X : C} (Y : C) (f : X ⟶ Y) :
    ((sheafToPresheaf J (Type v)).map (yonedaComparison (J := J) (K := K) u Y)).app (op X) f =
      u.map f := by
  have h : K.yonedaEquiv (𝟙 (K.yoneda.obj (u.obj Y))) = 𝟙 (u.obj Y) := rfl
  change u.map f ≫ K.yonedaEquiv (𝟙 (K.yoneda.obj (u.obj Y))) = u.map f
  rw [h]
  exact Category.comp_id _

theorem isIso_homEquiv_symm_yonedaComparison
    (adj : L ⊣ u.sheafPushforwardContinuous (Type v) J K) (Y : C) :
    IsIso ((adj.homEquiv _ _).symm (yonedaComparison (J := J) (K := K) u Y)) := by
  refine isIso_of_coyoneda_map_bijective _ fun G => ?_
  let e : (K.yoneda.obj (u.obj Y) ⟶ G) ≃ (L.obj (J.yoneda.obj Y) ⟶ G) :=
    K.yonedaEquiv.trans ((J.yonedaEquiv (F := (u.sheafPushforwardContinuous (Type v) J K).obj G)
      (X := Y)).symm.trans (adj.homEquiv _ _).symm)
  have he : ∀ g, e g = (adj.homEquiv _ _).symm (yonedaComparison (J := J) (K := K) u Y) ≫ g := by
    intro g
    apply (adj.homEquiv _ _).injective
    rw [← adj.homEquiv_naturality_right_symm, Equiv.apply_symm_apply]
    apply J.yonedaEquiv.injective
    rw [J.yonedaEquiv_comp]
    change J.yonedaEquiv ((adj.homEquiv _ _) (e g)) = _
    have h1 : (adj.homEquiv _ _) (e g) = J.yonedaEquiv.symm (K.yonedaEquiv g) :=
      Equiv.apply_symm_apply _ _
    rw [h1]
    have h2 : J.yonedaEquiv (yonedaComparison (J := J) (K := K) u Y) =
        K.yonedaEquiv (𝟙 (K.yoneda.obj (u.obj Y))) := Equiv.apply_symm_apply _ _
    rw [h2]
    have h3 := K.yonedaEquiv_comp (𝟙 (K.yoneda.obj (u.obj Y))) g
    rw [Category.id_comp] at h3
    exact (Equiv.apply_symm_apply (J.yonedaEquiv (X := Y)
      (F := (u.sheafPushforwardContinuous (Type v) J K).obj G)) (K.yonedaEquiv g)).trans h3
  have : (fun g => (adj.homEquiv _ _).symm (yonedaComparison (J := J) (K := K) u Y) ≫ g) = e :=
    funext fun g => (he g).symm
  rw [this]
  exact e.bijective

/-- III.2.6, converse: if the topologies are subcanonical and a left adjoint `u_!` of `u^*` (sheaves
of sets) is fully faithful, then `u` is fully faithful. -/
theorem fullyFaithful_of_lowerShriek (adj : L ⊣ u.sheafPushforwardContinuous (Type v) J K)
    (hL : L.FullyFaithful) : Nonempty u.FullyFaithful := by
  have := hL.full
  have := hL.faithful
  have hbij : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => u.map f) := by
    intro X Y
    have h1 := isIso_homEquiv_symm_yonedaComparison adj Y
    have h2 : IsIso (yonedaComparison (J := J) (K := K) u Y) := by
      have h3 : yonedaComparison (J := J) (K := K) u Y =
          adj.unit.app _ ≫ (u.sheafPushforwardContinuous (Type v) J K).map
            ((adj.homEquiv _ _).symm (yonedaComparison (J := J) (K := K) u Y)) := by
        exact (Equiv.apply_symm_apply (adj.homEquiv _ _) _).symm.trans (adj.homEquiv_unit _ _ _)
      rw [h3]
      infer_instance
    have h4 : IsIso (((sheafToPresheaf J (Type v)).map
        (yonedaComparison (J := J) (K := K) u Y)).app (op X)) := inferInstance
    have h5 := ConcreteCategory.bijective_of_isIso (((sheafToPresheaf J (Type v)).map
        (yonedaComparison (J := J) (K := K) u Y)).app (op X))
    have h6 : (fun f : X ⟶ Y => u.map f) = ((sheafToPresheaf J (Type v)).map
        (yonedaComparison (J := J) (K := K) u Y)).app (op X) :=
      funext fun f => (yonedaComparison_app Y f).symm
    rw [h6]
    exact h5
  exact ⟨{ preimage := fun {X Y} g => ((hbij X Y).2 g).choose
           map_preimage := fun {X Y} g => ((hbij X Y).2 g).choose_spec
           preimage_map := fun {X Y} f => (hbij X Y).1 ((hbij X Y).2 (u.map f)).choose_spec }⟩

end Converse

end SGA.SGA4.ExposeIII
