/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# SGA 4 Vbis 2.1.1: the constant functor `ε^*` and its right adjoint

For a category `D` and a category `C` (SGA: the modules over a ringed topos `S`), the functor
`ε^* : C ⥤ (D ⥤ C)` sending `F` to the constant functor has the limit functor as right adjoint
(`constLimAdjunction`, mathlib `constLimAdj`), and it is fully faithful if and only if `D` is
connected.

* "if": `const_full_faithful_of_isConnected`;
* "only if": `isConnected_of_const_full_faithful`, as soon as some object of `C` has two distinct
  endomorphisms; for a preadditive `C`, as soon as `C` has a nonzero object
  (`isConnected_iff_const_full_faithful`). SGA's "if and only if" needs this: if every module is
  zero (`S` empty or `𝒪_S = 0`), `ε^*` is fully faithful for every `D`.
-/

namespace SGA.SGA4.ExposeVbis

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

variable (D : Type u₁) [Category.{v₁} D] (C : Type u₂) [Category.{v₂} C]

/-- Vbis.2.1.1: `ε^*`, the constant functor, is left adjoint to `ε_* = lim`. -/
noncomputable def constLimAdjunction [HasLimitsOfShape D C] :
    (Functor.const D : C ⥤ D ⥤ C) ⊣ lim :=
  constLimAdj

/-- Vbis.2.1.1, "if": for `D` connected, the constant functor `C ⥤ (D ⥤ C)` is fully faithful. -/
theorem const_full_faithful_of_isConnected [IsConnected D] :
    (Functor.const D : C ⥤ D ⥤ C).Full ∧ (Functor.const D : C ⥤ D ⥤ C).Faithful :=
  ⟨inferInstance, ⟨fun {_ _} _ _ h ↦ by
    simpa using congr_arg (fun t ↦ NatTrans.app t (Classical.arbitrary D)) h⟩⟩

variable {D C}

/-- Vbis.2.1.1, "only if": if the constant functor `C ⥤ (D ⥤ C)` is fully faithful and some
object of `C` has two distinct endomorphisms, then `D` is connected. -/
theorem isConnected_of_const_full_faithful {X : C} {f g : X ⟶ X} (hfg : f ≠ g)
    [(Functor.const D : C ⥤ D ⥤ C).Full] [(Functor.const D : C ⥤ D ⥤ C).Faithful] :
    IsConnected D := by
  have : Nonempty D := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hfg ((Functor.const D).map_injective (NatTrans.ext (funext fun j ↦ (IsEmpty.false j).elim)))
  refine IsConnected.of_constant_of_preserves_morphisms (fun {α} F hF j j' ↦ ?_)
  classical
  by_contra hjj
  let τ : (Functor.const D).obj X ⟶ (Functor.const D).obj X :=
    { app k := if F k = F j then f else g
      naturality k k' a := by
        simp only [Functor.const_obj_map, hF a]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  obtain ⟨h, hh⟩ := (Functor.const D).map_surjective τ
  have h1 : h = f := by
    simpa [τ] using congr_arg (fun t ↦ NatTrans.app t j) hh
  have h2 : h = g := by
    have h3 : ¬ F j' = F j := fun e ↦ hjj e.symm
    simpa [τ, h3] using congr_arg (fun t ↦ NatTrans.app t j') hh
  exact hfg (h1.symm.trans h2)

/-- **Vbis.2.1.1**: for a preadditive category `C` with a nonzero object (for example the modules
over a ringed topos with `𝒪_S ≠ 0`), the constant functor `C ⥤ (D ⥤ C)` is fully faithful if and
only if `D` is connected. -/
theorem isConnected_iff_const_full_faithful [Preadditive C] {X : C} (hX : ¬ IsZero X) :
    IsConnected D ↔
      (Functor.const D : C ⥤ D ⥤ C).Full ∧ (Functor.const D : C ⥤ D ⥤ C).Faithful := by
  refine ⟨fun _ ↦ const_full_faithful_of_isConnected D C, fun ⟨_, _⟩ ↦ ?_⟩
  exact isConnected_of_const_full_faithful (f := 𝟙 X) (g := 0)
    (fun h ↦ hX ((IsZero.iff_id_eq_zero X).mpr h))

end SGA.SGA4.ExposeVbis
