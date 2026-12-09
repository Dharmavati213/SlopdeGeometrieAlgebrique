/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Triangulated.KilledObjects

/-!
# The coreflection onto the objects killed by `L` is unique

Let `L ⊣ R` be an adjunction of triangulated functors such that `L` of each unit is an isomorphism, and `Γ` the
coreflector onto the objects killed by `L` (`Functor.killedCoreflector`). If `A ⟶ X ⟶ B ⟶ A[1]` is a
distinguished triangle with `L A = 0` and `B ≅ R M` for some `M`, then `A ≅ Γ X`.

For cohomology with supports this says: `RΓ_Y X` is the only object killed by restriction to the open
complement that fits into a triangle `RΓ_Y X ⟶ X ⟶ Rι_* M ⟶`.

* `Functor.bijective_comp_mor₁_of_killedObjects`: composition with `A ⟶ X` is bijective on maps from objects
  killed by `L`.
* `Functor.nonempty_iso_killedCoreflector_of_distTriang`: `A ≅ Γ X`.
-/

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (hL : ∀ X : C, IsIso (L.map (adj.unit.app X)))

omit [HasZeroObject D] [Pretriangulated D] in
include adj in
/-- For a distinguished triangle `A ⟶ X ⟶ B ⟶ A[1]` with `B ≅ R M`, composition with `A ⟶ X` is bijective on
maps from an object killed by `L`. -/
lemma bijective_comp_mor₁_of_killedObjects [L.CommShift ℤ] (T : Triangle C) (hT : T ∈ distTriang C) (M : D)
    (e : T.obj₃ ≅ R.obj M) {Y : C} (hY : L.killedObjects Y) :
    Function.Bijective (fun φ : Y ⟶ T.obj₁ ↦ φ ≫ T.mor₁) := by
  refine ⟨fun φ ψ h ↦ ?_, fun ψ ↦ ?_⟩
  · rw [← sub_eq_zero]
    have h' : (φ - ψ) ≫ T.mor₁ = 0 := by
      simp only [Preadditive.sub_comp]
      exact sub_eq_zero.2 h
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (φ - ψ) h'
    have hg₀ : g = 0 := by
      have h₀ := killedObjects_hom_eq_zero adj hY M (-1) (g ≫ (shiftFunctor C (-1 : ℤ)).map e.hom)
      exact (cancel_mono ((shiftFunctor C (-1 : ℤ)).map e.hom)).1 (h₀.trans zero_comp.symm)
    rw [hg, hg₀]
    exact zero_comp
  · have h₀ : ψ ≫ T.mor₂ = 0 := by
      rw [← cancel_mono e.hom, zero_comp, assoc]
      exact killedObjects_hom_eq_zero_of_shift_zero adj hY M _
    obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT ψ h₀
    exact ⟨φ, hφ.symm⟩

variable [L.CommShift ℤ] [L.IsTriangulated]

/-- **Uniqueness of the coreflection.** If `A ⟶ X ⟶ B ⟶ A[1]` is distinguished, `L A = 0` and `B ≅ R M`, then
`A ≅ Γ X`. -/
lemma nonempty_iso_killedCoreflector_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C)
    (hA : L.killedObjects T.obj₁) (M : D) (e : T.obj₃ ≅ R.obj M) :
    Nonempty (T.obj₁ ≅ L.killedObjects.ι.obj ((killedCoreflector adj hL).obj T.obj₂)) := by
  have hB : L.killedObjects (killedTriangle adj T.obj₂).obj₁ :=
    killedObjects_killedTriangle_obj₁ adj hL T.obj₂
  have ha (Y : C) (hY : L.killedObjects Y) := bijective_comp_mor₁_of_killedObjects adj T hT M e hY
  have hb (Y : C) (hY : L.killedObjects Y) := bijective_comp_killedCounit adj hY T.obj₂
  obtain ⟨φ, hφ⟩ := (hb _ hA).2 T.mor₁
  obtain ⟨ψ, hψ⟩ := (ha _ hB).2 (killedCounit adj T.obj₂)
  dsimp only at hφ hψ
  have h₁ : φ ≫ ψ = 𝟙 _ := (ha _ hA).1 (by
    change (φ ≫ ψ) ≫ T.mor₁ = 𝟙 _ ≫ T.mor₁
    rw [Category.assoc, hψ, hφ, Category.id_comp])
  have h₂ : ψ ≫ φ = 𝟙 _ := (hb _ hB).1 (by
    change (ψ ≫ φ) ≫ killedCounit adj T.obj₂ = 𝟙 _ ≫ killedCounit adj T.obj₂
    rw [Category.assoc, hφ, hψ, Category.id_comp])
  exact ⟨⟨φ, ψ, h₁, h₂⟩⟩

end CategoryTheory.Functor
