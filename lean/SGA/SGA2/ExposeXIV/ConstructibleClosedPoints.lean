/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Constructible

/-!
# SGA 2, Exposé XIV, 4.9.1

`finite_of_isConstructible_of_isClosed_singleton`: in a noetherian scheme, a constructible set that consists of closed points is
finite.
-/

universe u

open TopologicalSpace Topology AlgebraicGeometry

namespace SGA.SGA2.ExposeXIV

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- Near the generic point of an irreducible closed set `Z`, a constructible set contains all of `Z` or nothing of `Z`. -/
theorem exists_isOpen_inter_subset_or_disjoint {E : Set X} (hE : IsConstructible E) {Z : Set X} {η : X}
    (hη : IsGenericPoint η Z) :
    (∃ U : Set X, IsOpen U ∧ η ∈ U ∧ U ∩ Z ⊆ E) ∨ (∃ U : Set X, IsOpen U ∧ η ∈ U ∧ U ∩ Z ⊆ Eᶜ) := by
  induction hE using IsConstructible.empty_union_induction with
  | open_retrocompact V hV _ =>
    by_cases h : η ∈ V
    · exact Or.inl ⟨V, hV, h, Set.inter_subset_left⟩
    · refine Or.inr ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun y hy hyV ↦ h ?_⟩
      exact ((isGenericPoint_iff_specializes.1 hη y).2 hy.2).mem_open hV hyV
  | union s _ t _ hs ht =>
    rcases hs with ⟨U, hU, hηU, h⟩ | ⟨U, hU, hηU, h⟩
    · exact Or.inl ⟨U, hU, hηU, h.trans Set.subset_union_left⟩
    · rcases ht with ⟨V, hV, hηV, h'⟩ | ⟨V, hV, hηV, h'⟩
      · exact Or.inl ⟨V, hV, hηV, h'.trans Set.subset_union_right⟩
      · refine Or.inr ⟨U ∩ V, hU.inter hV, ⟨hηU, hηV⟩, fun y hy hyst ↦ ?_⟩
        rcases hyst with hys | hyt
        · exact h ⟨hy.1.1, hy.2⟩ hys
        · exact h' ⟨hy.1.2, hy.2⟩ hyt
  | compl s _ hs =>
    rcases hs with ⟨U, hU, hηU, h⟩ | ⟨U, hU, hηU, h⟩
    · exact Or.inr ⟨U, hU, hηU, by rwa [compl_compl]⟩
    · exact Or.inl ⟨U, hU, hηU, h⟩

/-- In a noetherian space where irreducible closed sets have generic points, a constructible set that consists of closed points
is finite. -/
theorem finite_of_isConstructible [NoetherianSpace X] [QuasiSober X] {E : Set X} (hE : IsConstructible E)
    (h : ∀ x ∈ E, IsClosed ({x} : Set X)) : E.Finite := by
  have key : ∀ C : Closeds X, (E ∩ C).Finite := by
    intro C
    induction C using WellFoundedLT.induction with
    | ind C ih =>
      by_cases hirr : IsIrreducible (C : Set X)
      · let η := hirr.genericPoint
        have hη : IsGenericPoint η (C : Set X) := hirr.isGenericPoint_genericPoint C.isClosed
        have hηC : η ∈ (C : Set X) := hη.mem
        rcases exists_isOpen_inter_subset_or_disjoint hE hη with ⟨U, hU, hηU, hUE⟩ | ⟨U, hU, hηU, hUE⟩
        · have hcl : IsClosed ({η} : Set X) := h η (hUE ⟨hηU, hηC⟩)
          have hC : (C : Set X) = {η} := by rw [← hη.def, hcl.closure_eq]
          rw [hC]
          exact (Set.finite_singleton η).subset Set.inter_subset_right
        · let D : Closeds X := ⟨(C : Set X) \ U, C.isClosed.sdiff hU⟩
          have hD : D < C := by
            refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun heq ↦ ?_
            have : η ∈ (D : Set X) := heq ▸ hηC
            exact this.2 hηU
          refine (ih D hD).subset fun x hx ↦ ⟨hx.1, hx.2, fun hxU ↦ hUE ⟨hxU, hx.2⟩ hx.1⟩
      · by_cases hne : (C : Set X).Nonempty
        · have h2 : ¬ IsPreirreducible (C : Set X) := fun hp ↦ hirr ⟨hne, hp⟩
          rw [isPreirreducible_iff_isClosed_union_isClosed] at h2
          push Not at h2
          obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hsub, h₁, h₂⟩ := h2
          have hlt : ∀ Z : Set X, ∀ hZ : IsClosed Z, ¬ (C : Set X) ⊆ Z → (⟨(C : Set X) ∩ Z, C.isClosed.inter hZ⟩ : Closeds X) < C := by
            intro Z hZ hnot
            refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun heq ↦ hnot fun x hx ↦ ?_
            have hx' : x ∈ ((⟨(C : Set X) ∩ Z, C.isClosed.inter hZ⟩ : Closeds X) : Set X) := by
              rw [heq]
              exact hx
            exact hx'.2
          refine ((ih _ (hlt Z₁ hZ₁ h₁)).union (ih _ (hlt Z₂ hZ₂ h₂))).subset fun x hx ↦ ?_
          rcases hsub hx.2 with hx1 | hx2
          · exact Or.inl ⟨hx.1, hx.2, hx1⟩
          · exact Or.inr ⟨hx.1, hx.2, hx2⟩
        · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.inter_empty]
          exact Set.finite_empty
  have h1 := key ⊤
  rwa [Closeds.coe_top, Set.inter_univ] at h1

end Topology

/-- **XIV.4.9.1**: in a noetherian scheme, a constructible set that consists of closed points is finite. -/
theorem finite_of_isConstructible_of_isClosed_singleton (X : Scheme.{u}) [IsNoetherian X] {E : Set X}
    (hE : IsConstructible E) (h : ∀ x ∈ E, IsClosed ({x} : Set X)) : E.Finite :=
  finite_of_isConstructible hE h

end SGA.SGA2.ExposeXIV
