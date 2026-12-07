/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# SGA 4 V 7.1.2 (1): two skeletons or two coskeletons in a row

Let `C` be a category with small limits and colimits, for example a topos. For simplicial objects of `C`:

* `isIso_sk_map_counit`: the map `sk_n sk_m → sk_n` is an isomorphism if `n ≤ m`.
* `isIso_cosk_map_unit`: the map `cosk_n → cosk_n cosk_m` is an isomorphism if `n ≤ m`.
* `isIso_unit_cosk`: the map `cosk_m → cosk_n cosk_m` is an isomorphism if `m ≤ n`.

For coskeletons, SGA prints: `cosk_n → cosk_n cosk_m` is an isomorphism if `n ≥ m`. This is a misprint. The last two points are the two ways to read it.
The first sentence of 7.1.2 (`sk_n → id` is a monomorphism) and 7.1.2 (2) are not here.
-/

universe v u

open CategoryTheory Limits CategoryTheory.SimplicialObject

namespace SGA.SGA4.ExposeV

section Adjunction

variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)

/-- If the counit of an adjunction is an isomorphism, then `L` turns the unit into an isomorphism. -/
theorem isIso_map_unit [IsIso adj.counit] (X : A) : IsIso (L.map (adj.unit.app X)) :=
  isIso_of_comp_hom_eq_id (adj.counit.app (L.obj X)) (adj.left_triangle_components X)

/-- If the unit of an adjunction is an isomorphism, then `R` turns the counit into an isomorphism. -/
theorem isIso_map_counit [IsIso adj.unit] (Y : B) : IsIso (R.map (adj.counit.app Y)) :=
  isIso_of_hom_comp_eq_id (adj.unit.app (R.obj Y)) (adj.right_triangle_components Y)

include adj in
/-- If `L` turns `f : Z → Z'` into an isomorphism, then every arrow from `Z` to an object `R(Y)` extends in one way to `Z'`. -/
theorem bijective_precomp_of_isIso_map {Z Z' : A} (f : Z ⟶ Z') [IsIso (L.map f)] (Y : B) :
    Function.Bijective (fun g : Z' ⟶ R.obj Y => f ≫ g) := by
  refine ⟨fun a b hab => ?_, fun g => ⟨adj.homEquiv _ _ (inv (L.map f) ≫ (adj.homEquiv _ _).symm g), ?_⟩⟩
  · refine (adj.homEquiv _ _).symm.injective ((cancel_epi (L.map f)).1 ?_)
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm]
    exact congrArg _ hab
  · change f ≫ _ = g
    rw [← adj.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]

end Adjunction

section Simplicial

variable {C : Type u} [Category.{v} C]

/-- V.7.1.2 (1), coskeletons: after truncation in degrees `≤ n`, the map `X → cosk_m X` is an isomorphism if `n ≤ m`. -/
theorem isIso_truncation_map_unit [HasLimitsOfSize.{0, 0} C] {n m : ℕ} (h : n ≤ m) (X : SimplicialObject C) :
    IsIso ((truncation n).map ((coskAdj m).unit.app X)) := by
  have h₁ : IsIso ((truncation m).map ((coskAdj (C := C) m).unit.app X)) := isIso_map_unit (coskAdj m) X
  exact inferInstanceAs (IsIso ((Truncated.trunc C m n h).map ((truncation m).map ((coskAdj m).unit.app X))))

/-- V.7.1.2 (1), skeletons: after truncation in degrees `≤ n`, the map `sk_m X → X` is an isomorphism if `n ≤ m`. -/
theorem isIso_truncation_map_counit [HasColimitsOfSize.{0, 0} C] {n m : ℕ} (h : n ≤ m) (X : SimplicialObject C) :
    IsIso ((truncation n).map ((skAdj m).counit.app X)) := by
  have h₁ : IsIso ((truncation m).map ((skAdj (C := C) m).counit.app X)) := isIso_map_counit (skAdj m) X
  exact inferInstanceAs (IsIso ((Truncated.trunc C m n h).map ((truncation m).map ((skAdj m).counit.app X))))

/-- V.7.1.2 (1): the map `sk_n sk_m X → sk_n X` is an isomorphism if `n ≤ m`. -/
theorem isIso_sk_map_counit [HasColimitsOfSize.{0, 0} C] {n m : ℕ} (h : n ≤ m) (X : SimplicialObject C) :
    IsIso ((sk n).map ((skAdj m).counit.app X)) := by
  have := isIso_truncation_map_counit h X
  exact inferInstanceAs (IsIso ((Truncated.sk n).map ((truncation n).map ((skAdj m).counit.app X))))

/-- V.7.1.2 (1): the map `cosk_n X → cosk_n cosk_m X` is an isomorphism if `n ≤ m`. -/
theorem isIso_cosk_map_unit [HasLimitsOfSize.{0, 0} C] {n m : ℕ} (h : n ≤ m) (X : SimplicialObject C) :
    IsIso ((cosk n).map ((coskAdj m).unit.app X)) := by
  have := isIso_truncation_map_unit h X
  exact inferInstanceAs (IsIso ((Truncated.cosk n).map ((truncation n).map ((coskAdj m).unit.app X))))

/-- V.7.1.2 (1): the map `cosk_m X → cosk_n cosk_m X` is an isomorphism if `m ≤ n`. -/
theorem isIso_unit_cosk [HasLimitsOfSize.{0, 0} C] {n m : ℕ} (h : m ≤ n) (X : SimplicialObject C) :
    IsIso ((coskAdj n).unit.app ((cosk m).obj X)) := by
  let η := (coskAdj n).unit.app ((cosk m).obj X)
  have h₁ : IsIso ((truncation m).map η) := isIso_truncation_map_unit h _
  have h₂ : IsIso ((truncation n).map η) := isIso_truncation_map_unit le_rfl _
  obtain ⟨r, hr⟩ := (bijective_precomp_of_isIso_map (coskAdj (C := C) m) η ((truncation m).obj X)).2 (𝟙 ((cosk m).obj X))
  change η ≫ r = 𝟙 _ at hr
  have hr' : r ≫ η = 𝟙 _ := (bijective_precomp_of_isIso_map (coskAdj (C := C) n) η ((truncation n).obj ((cosk m).obj X))).1 (by
    change η ≫ r ≫ η = η ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
  exact ⟨r, hr, hr'⟩

end Simplicial

end SGA.SGA4.ExposeV
