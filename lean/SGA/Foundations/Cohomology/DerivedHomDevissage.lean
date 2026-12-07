/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.TruncatedLeray
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Finiteness of `Hom` in the derived category, by truncation

Let `A` be a noetherian ring and `W` an object of `D(A)`. If `Y` is a bounded object of `D(A)` and
`Hom(Hʲ(Y)[0], W[j])` is a finite `A`-module for every `j`, then `Hom(Y, W)` is a finite
`A`-module (`DerivedCategory.finite_hom_of_bounded`). Only the exactness of `Hom(-, W)` in the
middle is used, along the truncation triangles of `Y`.
-/

universe u

open CategoryTheory Limits Pretriangulated Stacks.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard

namespace DerivedCategory

variable {A : Type u} [CommRing A]

/-- `Hom(-, W)` is exact in the middle: if the outer terms are finite, so is the middle one. -/
theorem finite_hom_of_distinguished [IsNoetherianRing A]
    (T : Triangle (DerivedCategory (ModuleCat.{u} A))) (hT : T ∈ distTriang _)
    (W : DerivedCategory (ModuleCat.{u} A)) (h₁ : Module.Finite A (T.obj₁ ⟶ W))
    (h₃ : Module.Finite A (T.obj₃ ⟶ W)) : Module.Finite A (T.obj₂ ⟶ W) := by
  let f : (T.obj₃ ⟶ W) →ₗ[A] (T.obj₂ ⟶ W) := Linear.leftComp A W T.mor₂
  let g : (T.obj₂ ⟶ W) →ₗ[A] (T.obj₁ ⟶ W) := Linear.leftComp A W T.mor₁
  have hfg : LinearMap.range f = LinearMap.ker g := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change T.mor₁ ≫ T.mor₂ ≫ y = 0
      rw [← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]
    · intro hx
      obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ T hT x hx
      exact ⟨y, hy.symm⟩
  have : IsNoetherian A (T.obj₂ ⟶ W) := isNoetherian_of_range_eq_ker f g hfg
  infer_instance

/-- Finiteness of `Hom` is invariant under isomorphism of the source. -/
theorem finite_hom_of_iso {X Y W : DerivedCategory (ModuleCat.{u} A)} (e : X ≅ Y)
    (h : Module.Finite A (Y ⟶ W)) : Module.Finite A (X ⟶ W) := by
  refine Module.Finite.of_surjective (Linear.leftComp A W e.hom) fun x => ⟨e.inv ≫ x, ?_⟩
  change e.hom ≫ e.inv ≫ x = x
  simp

/-- `Hom(M[-j], W)` is finite if `Hom(M[0], W[j])` is. -/
theorem finite_hom_singleFunctor (M : ModuleCat.{u} A) (W : DerivedCategory (ModuleCat.{u} A))
    (j : ℤ) (h : Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj M ⟶ W⟦j⟧)) :
    Module.Finite A ((singleFunctor (ModuleCat.{u} A) j).obj M ⟶ W) := by
  have e : ((singleFunctor (ModuleCat.{u} A) j).obj M)⟦j⟧ ≅
      (singleFunctor (ModuleCat.{u} A) 0).obj M :=
    ((singleFunctors (ModuleCat.{u} A)).shiftIso j 0 j (by omega)).app M
  have h' := finite_hom_of_iso e h
  let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) j
  let φ : ((singleFunctor (ModuleCat.{u} A) j).obj M ⟶ W) →ₗ[A]
      (((singleFunctor (ModuleCat.{u} A) j).obj M)⟦j⟧ ⟶ W⟦j⟧) :=
    { toFun := fun x => F.map x
      map_add' := fun x y => F.map_add
      map_smul' := fun r x => F.map_smul r x }
  have hinj : Function.Injective φ := fun x y hxy => F.map_injective hxy
  exact Module.Finite.of_surjective
    (LinearEquiv.ofBijective φ ⟨hinj, fun y => ⟨F.preimage y, F.map_preimage y⟩⟩).symm.toLinearMap
    (LinearEquiv.surjective _)

/-- **Finiteness of `Hom` by truncation.** Let `A` be noetherian, `Y` in degrees `[a, a + k]`. If
`Hom(Hʲ(Y)[0], W[j])` is finite for every `j`, then `Hom(Y, W)` is finite. -/
theorem finite_hom_of_bounded [IsNoetherianRing A] (W : DerivedCategory (ModuleCat.{u} A)) :
    ∀ (k : ℕ) (a : ℤ) (Y : DerivedCategory (ModuleCat.{u} A)),
      (∀ j : ℤ, Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj
        ((homologyFunctor (ModuleCat.{u} A) j).obj Y) ⟶ W⟦j⟧)) →
      Y.IsGE a → Y.IsLE (a + (k : ℤ)) → Module.Finite A (Y ⟶ W) := by
  -- finiteness for a zero or isomorphic cohomology module
  have hzero : ∀ (M : ModuleCat.{u} A) (j : ℤ), IsZero M →
      Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj M ⟶ W⟦j⟧) := by
    intro M j hM
    have : Subsingleton ((singleFunctor (ModuleCat.{u} A) 0).obj M ⟶ W⟦j⟧) :=
      ⟨fun x y => ((singleFunctor (ModuleCat.{u} A) 0).map_isZero hM).eq_of_src x y⟩
    infer_instance
  have hiso : ∀ {M N : ModuleCat.{u} A} (j : ℤ), (M ≅ N) →
      Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj N ⟶ W⟦j⟧) →
      Module.Finite A ((singleFunctor (ModuleCat.{u} A) 0).obj M ⟶ W⟦j⟧) :=
    fun j e h => finite_hom_of_iso ((singleFunctor (ModuleCat.{u} A) 0).mapIso e) h
  intro k
  induction k with
  | zero =>
    intro a Y hY hGE hLE
    have hLE' : Y.IsLE a :=
      TStructure.t.isLE_of_le Y (a + ((0 : ℕ) : ℤ)) a (by omega)
    obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a
    refine finite_hom_of_iso e (finite_hom_singleFunctor M W a (hiso a ?_ (hY a)))
    exact ((homologyFunctor (ModuleCat.{u} A) a).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) a).app M).symm
  | succ k ih =>
    intro a Y hY hGE hLE
    have hT : (TStructure.t.triangleLEGE a (a + 1) rfl).obj Y ∈
        distTriang (DerivedCategory (ModuleCat.{u} A)) :=
      TStructure.t.triangleLEGE_distinguished a (a + 1) rfl Y
    have h₁ : Module.Finite A ((TStructure.t.truncLE a).obj Y ⟶ W) := by
      refine ih a _ (fun j => ?_) inferInstance
        (TStructure.t.isLE_of_le _ a (a + (k : ℤ)) (by omega))
      by_cases hj : j ≤ a
      · have := AlgebraicGeometry.isIso_homology_truncLE Y a j hj
        exact hiso j (asIso ((homologyFunctor (ModuleCat.{u} A) j).map
          ((TStructure.t.truncLEι a).app Y))) (hY j)
      · exact hzero _ j (isZero_of_isLE ((TStructure.t.truncLE a).obj Y) a j (by omega))
    have h₃ : Module.Finite A ((TStructure.t.truncGE (a + 1)).obj Y ⟶ W) := by
      have hb : ((TStructure.t.truncGE (a + 1)).obj Y).IsLE (a + 1 + (k : ℤ)) :=
        TStructure.t.isLE_of_le _ (a + ((k + 1 : ℕ) : ℤ)) (a + 1 + (k : ℤ)) (by push_cast; omega)
      refine ih (a + 1) _ (fun j => ?_) inferInstance hb
      by_cases hj : a + 1 ≤ j
      · have := AlgebraicGeometry.isIso_homology_truncGE Y (a + 1) j hj
        exact hiso j (asIso ((homologyFunctor (ModuleCat.{u} A) j).map
          ((TStructure.t.truncGEπ (a + 1)).app Y))).symm (hY j)
      · exact hzero _ j (isZero_of_isGE ((TStructure.t.truncGE (a + 1)).obj Y) (a + 1) j (by omega))
    exact finite_hom_of_distinguished _ hT W h₁ h₃

end DerivedCategory
