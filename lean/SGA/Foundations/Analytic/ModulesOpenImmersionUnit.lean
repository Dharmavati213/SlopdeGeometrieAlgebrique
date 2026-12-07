/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChange
import SGA.Foundations.Analytic.ModulesGenerator
import SGA.Foundations.Analytic.ModulesHomPullback

/-!
# Inverse images of modules along an open immersion

Let `j : X ⟶ Y` be an open immersion of locally ringed spaces and `M` an `𝒪_Y`-module. The map `M ⟶ j_* j^* M` is
bijective on sections over the open sets contained in the image of `j`
(`bijective_unitSections_of_isOpenImmersion`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace ModuleCat.ExtendScalars

open TensorProduct ChangeOfRings

/-- For a bijective map of rings `f : R → S`, the map `m ↦ 1 ⊗ m` from `M` to `S ⊗ M` is bijective. -/
lemma bijective_one_tmul_of_bijective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Bijective f) (M : ModuleCat.{u} R) :
    Function.Bijective fun m : M ↦ ((1 : S) ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  let e : S ≃ₗ[R] R := (LinearEquiv.ofBijective (Algebra.linearMap R S) hf).symm
  let E : S ⊗[R] M ≃ₗ[R] M := (TensorProduct.congr e (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)
  have h (m : M) : E ((1 : S) ⊗ₜ[R] m) = m := by
    have he : e 1 = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact (map_one (algebraMap R S)).symm
    change TensorProduct.lid R M (e 1 ⊗ₜ[R] m) = m
    rw [he, TensorProduct.lid_tmul, one_smul]
  constructor
  · intro m m' hm
    exact (h m).symm.trans ((congrArg E hm).trans (h m'))
  · intro t
    refine ⟨E t, E.injective ?_⟩
    exact h (E t)

end ModuleCat.ExtendScalars

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}} (j : X ⟶ Y) [LocallyRingedSpace.IsOpenImmersion j] (M : Y.Modules)

/-- The unit `M ⟶ j_* j^* M`, as a map of sheaves of abelian groups. -/
abbrev unitAb : M.toAbSheaf ⟶ ((pushforward j).obj ((pullback j).obj M)).toAbSheaf :=
  (SheafOfModules.toSheaf Y.ringCatSheaf).map ((pullbackPushforwardAdjunction j).unit.app M)

lemma isOpenEmbedding_base : IsOpenEmbedding j.base :=
  (inferInstance : LocallyRingedSpace.IsOpenImmersion j).base_open

open TensorProduct ChangeOfRings in
/-- On stalks at the points of the image of `j`, the unit is bijective. -/
lemma bijective_stalk_unitAb (x : X) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j.base x)).map (unitAb j M).hom) := by
  let N := (pullback j).obj M
  let σ := TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} j.base N.presheaf x
  have hσ : IsIso σ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    AddCommGrpCat.{u} (isOpenEmbedding_base j).isInducing N.presheaf x
  let T := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j.base x)).map (unitAb j M).hom
  let E := pullbackStalkModuleIso x j M
  have hring : Function.Bijective (j.stalkMap x).hom := ConcreteCategory.bijective_of_isIso (j.stalkMap x)
  have hone := ModuleCat.ExtendScalars.bijective_one_tmul_of_bijective (j.stalkMap x).hom hring
    ((stalkFunctor (j.base x)).obj M)
  have key (t : M.presheaf.stalk (j.base x)) : E.hom (σ (T t)) =
      ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (j.base x), (j.stalkMap x).hom]
        (t : (stalkFunctor (j.base x)).obj M)) := by
    obtain ⟨V, hV, m, rfl⟩ := M.presheaf.exists_germ_eq t
    have h₁ : T (M.presheaf.germ V (j.base x) hV m) =
        ((pushforward j).obj N).presheaf.germ V (j.base x) hV (unitSections j M V m) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply V (j.base x) hV (unitAb j M).hom m
    have h₂ : σ (((pushforward j).obj N).presheaf.germ V (j.base x) hV (unitSections j M V m)) =
        N.presheaf.germ ((Opens.map j.base).obj V) x hV (unitSections j M V m) :=
      TopCat.Presheaf.stalkPushforward_germ_apply _ _ _ _ _ _ _
    rw [h₁, h₂]
    exact (pullbackStalkModuleIso_hom_germ_unitSections j M x V hV m).trans
      (ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _)
  have hfun : (fun t ↦ E.hom (σ (T t))) = fun t : (stalkFunctor (j.base x)).obj M ↦
      ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (j.base x), (j.stalkMap x).hom] t) := funext key
  have hcomp : Function.Bijective (fun t ↦ E.hom (σ (T t))) := hfun ▸ hone
  have hE : Function.Bijective E.hom := E.toLinearEquiv.bijective
  have hσ' : Function.Bijective σ := ConcreteCategory.bijective_of_isIso σ
  have h₁ : Function.Bijective (σ ∘ T) := (Function.Bijective.of_comp_iff' hE (σ ∘ T)).mp hcomp
  exact (Function.Bijective.of_comp_iff' hσ' T).mp h₁

/-- The unit `M ⟶ j_* j^* M` is bijective on sections over the open sets contained in the image of `j`. -/
theorem bijective_unitSections_of_isOpenImmersion (V : Opens Y) (hV : (V : Set Y) ⊆ Set.range j.base) :
    Function.Bijective (unitSections j M V) := by
  have h (y : Y) (hy : y ∈ V) :
      Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (unitAb j M).hom) := by
    obtain ⟨x, rfl⟩ := hV hy
    exact bijective_stalk_unitAb j M x
  exact ⟨TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective (F := M.toAbSheaf) (unitAb j M).hom V
      fun y hy ↦ (h y hy).1,
    TopCat.Presheaf.app_surjective_of_stalkFunctor_map_bijective (F := M.toAbSheaf) (unitAb j M) V h⟩

end AlgebraicGeometry.LocallyRingedSpace.Modules
