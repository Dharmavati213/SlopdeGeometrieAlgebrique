/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.IndObjects

/-!
# SGA 4 V 8.1.9: cofiltered categories have cofinal cofiltered ordered sets

The dual of I 8.1.6 (`ExposeI.exists_directed_final`, mathlib `IsFiltered.exists_directed`),
obtained by passing to `Lᵒᵖ` and to the order dual. "Cofinal" for a functor into a cofiltered
category is mathlib's `Functor.Initial`.
-/

universe w

open CategoryTheory

namespace SGA.SGA4.ExposeV

/-- **V.8.1.9**: for every small cofiltered category `L` there are a nonempty cofiltered (codirected)
ordered set `E` and a cofinal (initial) functor `E ⥤ L`. -/
theorem exists_codirected_initial (L : Type w) [SmallCategory L] [IsCofiltered L] :
    ∃ (E : Type w) (_ : PartialOrder E) (_ : IsDirected E (· ≥ ·)) (_ : Nonempty E)
      (φ : E ⥤ L), φ.Initial := by
  obtain ⟨α, _, _, hne, φ, _⟩ := SGA.SGA4.ExposeI.exists_directed_final Lᵒᵖ
  refine ⟨αᵒᵈ, inferInstance, ⟨fun a b ↦ ?_⟩, ?_, (orderDualEquivalence α).functor ⋙ φ.leftOp, ?_⟩
  · obtain ⟨c, hc⟩ := directed_of (· ≤ ·) (OrderDual.ofDual a) (OrderDual.ofDual b)
    exact ⟨OrderDual.toDual c, hc⟩
  · obtain ⟨a⟩ := hne
    exact ⟨OrderDual.toDual a⟩
  · infer_instance

end SGA.SGA4.ExposeV
