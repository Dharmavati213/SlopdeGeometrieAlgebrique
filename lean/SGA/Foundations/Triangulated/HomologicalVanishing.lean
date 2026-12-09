/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Vanishing of a homological functor on the first vertex of a triangle

Let `H` be a homological functor with a shift sequence (for instance `Hom(E, -)`), and `A ⟶ B ⟶ C ⟶ A[1]` a
distinguished triangle. Then `H^i(A) = 0` for all `i < n` if and only if `H^i(B) ⟶ H^i(C)` is bijective for
`i < n - 1` and injective for `i = n - 1`. This is the argument of SGA 2 XIV.4.1, read off the long exact
sequence.

* `Functor.forall_isZero_shift_obj_mor₁_iff`: for any homological functor with a shift sequence.
* `Pretriangulated.forall_subsingleton_hom_shift_mor₁_iff`: for `Hom(E, -)`, with groups of morphisms.
-/

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Functor

variable {A : Type*} [Category* A] [Abelian A] (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]

/-- For a homological functor `F` with a shift sequence and a distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]`:
`F^i(A) = 0` for all `i < n` if and only if `F^i(B) ⟶ F^i(C)` is bijective for `i < n - 1` and injective for
`i = n - 1`. -/
theorem forall_isZero_shift_obj_mor₁_iff (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) :
    (∀ i < n, IsZero ((F.shift i).obj T.obj₁)) ↔
      (∀ i < n - 1, IsIso ((F.shift i).map T.mor₂)) ∧ Mono ((F.shift (n - 1)).map T.mor₂) := by
  have mono_iff (i : ℤ) : Mono ((F.shift i).map T.mor₂) ↔ (F.shift i).map T.mor₁ = 0 :=
    F.homologySequence_mono_shift_map_mor₂_iff T hT i
  have epi_iff (i j : ℤ) (hij : i + 1 = j) : Epi ((F.shift i).map T.mor₂) ↔
      F.homologySequenceδ T i j hij = 0 :=
    F.homologySequence_epi_shift_map_mor₂_iff T hT i j hij
  constructor
  · intro h
    have hmono (i : ℤ) (hi : i < n) : Mono ((F.shift i).map T.mor₂) :=
      (mono_iff i).2 ((h i hi).eq_of_src _ _)
    refine ⟨fun i hi ↦ ?_, hmono _ (by lia)⟩
    have : Mono ((F.shift i).map T.mor₂) := hmono i (by lia)
    have : Epi ((F.shift i).map T.mor₂) := (epi_iff i (i + 1) rfl).2 ((h _ (by lia)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  · rintro ⟨hiso, hmono⟩ i hi
    have h₁ : (F.shift i).map T.mor₁ = 0 := by
      rcases lt_or_eq_of_le (show i ≤ n - 1 by lia) with h | h
      · have := hiso i h
        exact (mono_iff i).1 inferInstance
      · subst h
        exact (mono_iff _).1 hmono
    have h₂ : F.homologySequenceδ T (i - 1) i (by lia) = 0 := by
      have := hiso (i - 1) (by lia)
      exact (epi_iff (i - 1) i (by lia)).1 inferInstance
    exact (F.homologySequence_exact₁ T hT (i - 1) i (by lia)).isZero_of_both_zeros h₂ h₁

end Functor

namespace Pretriangulated

/-- For an object `E` and a distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]`: `Hom(E, A[i]) = 0` for all `i < n` if
and only if composition with `B[i] ⟶ C[i]` is bijective on `Hom(E, B[i])` for `i < n - 1` and injective for
`i = n - 1`. -/
theorem forall_subsingleton_hom_shift_mor₁_iff (E : C) (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) :
    (∀ i < n, Subsingleton (E ⟶ T.obj₁⟦i⟧)) ↔
      (∀ i < n - 1, Function.Bijective (fun x : E ⟶ T.obj₂⟦i⟧ ↦ x ≫ T.mor₂⟦i⟧')) ∧
        Function.Injective (fun x : E ⟶ T.obj₂⟦n - 1⟧ ↦ x ≫ T.mor₂⟦n - 1⟧') := by
  have key := (preadditiveCoyoneda.obj (Opposite.op E)).forall_isZero_shift_obj_mor₁_iff T hT n
  simp only [AddCommGrpCat.isZero_iff_subsingleton, AddCommGrpCat.mono_iff_injective,
    ConcreteCategory.isIso_iff_bijective] at key
  exact key

end Pretriangulated

end CategoryTheory
