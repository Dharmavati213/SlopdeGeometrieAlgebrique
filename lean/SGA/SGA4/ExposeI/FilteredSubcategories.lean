/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.AccessibleFunctors
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# SGA 4, Exposé I, 9.13.1: filtered subcategories with few objects

Let `J` be a filtered category whose sets `Hom(j, j')` have at most `π ≥ ℵ₀` elements. The filtered
full subcategories of `J` with at most `π` objects, ordered by inclusion (`FilteredSubsets J π`),
form an ordered set large compared to `π` (`isLargeComparedTo_filteredSubsets`), with at most `c^π`
elements for `c ≥ #J, π` (`mk_filteredSubsets_le`). SGA leaves the proof to the reader.

The proof: a set `S` of objects is contained in its filtered hull (`filteredHull`), obtained by
adding, `ω` times, a vertex `max a b` for each pair of objects and `coeq f g` for each pair of
parallel arrows; for `#S ≤ π` the hull has at most `π` objects (`mk_filteredHull_le`). The same
construction, with conditions of finality added, is `filteredClosure` in `IndexedDiagrams`
(8.8.3.4).
-/

universe w

open CategoryTheory Limits Cardinal

namespace SGA.SGA4.ExposeI

variable {J : Type w} [SmallCategory J] [IsFiltered J]

/-- One step of the filtered hull of a set of objects: add a vertex `max a b` for each pair of
objects and a vertex `coeq f g` for each pair of parallel arrows. -/
noncomputable def filteredHullStep (S : Set J) : Set J :=
  S ∪ Set.range (fun p : S × S ↦ IsFiltered.max p.1.1 p.2.1) ∪
    Set.range (fun p : Σ (a b : S), (a.1 ⟶ b.1) × (a.1 ⟶ b.1) ↦ IsFiltered.coeq p.2.2.1 p.2.2.2)

/-- The filtered hull of a set of objects: the union of its iterated steps. -/
noncomputable def filteredHull (S : Set J) : Set J := ⋃ n, filteredHullStep^[n] S

theorem subset_filteredHullStep (S : Set J) : S ⊆ filteredHullStep S :=
  fun _ h ↦ Or.inl (Or.inl h)

theorem filteredHullStep_iterate_mono (S : Set J) {n m : ℕ} (h : n ≤ m) :
    filteredHullStep^[n] S ⊆ filteredHullStep^[m] S := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_filteredHullStep _)

theorem subset_filteredHull (S : Set J) : S ⊆ filteredHull S :=
  fun _ hx ↦ Set.mem_iUnion.2 ⟨0, hx⟩

theorem mk_filteredHullStep_le {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π)
    (hhom : ∀ a b : J, #(a ⟶ b) ≤ π) {S : Set J} (hS : #S ≤ π) :
    #(filteredHullStep S) ≤ π := by
  have h1 : #(S × S) ≤ π := by
    rw [← mul_def]; exact (mul_le_mul' hS hS).trans (mul_eq_self hπ).le
  have h2 : #(Σ (a b : S), (a.1 ⟶ b.1) × (a.1 ⟶ b.1)) ≤ π := by
    calc #(Σ (a b : S), (a.1 ⟶ b.1) × (a.1 ⟶ b.1))
        ≤ sum fun _ : S ↦ sum fun _ : S ↦ π := by
          rw [mk_sigma]
          refine sum_le_sum _ _ fun a ↦ ?_
          rw [mk_sigma]
          refine sum_le_sum _ _ fun b ↦ ?_
          rw [← mul_def]
          exact (mul_le_mul' (hhom _ _) (hhom _ _)).trans (mul_eq_self hπ).le
      _ = #S * (#S * π) := by simp only [sum_const', mul_comm]
      _ ≤ π * (π * π) := by gcongr
      _ = π := by rw [mul_eq_self hπ, mul_eq_self hπ]
  calc #(filteredHullStep S)
      ≤ #↥(S ∪ Set.range (fun p : S × S ↦ IsFiltered.max p.1.1 p.2.1)) +
          #↥(Set.range (fun p : Σ (a b : S), (a.1 ⟶ b.1) × (a.1 ⟶ b.1) ↦
            IsFiltered.coeq p.2.2.1 p.2.2.2)) := mk_union_le _ _
    _ ≤ (#S + #↥(Set.range (fun p : S × S ↦ IsFiltered.max p.1.1 p.2.1))) + π := by
          gcongr
          · exact mk_union_le _ _
          · exact mk_range_le.trans h2
    _ ≤ (π + π) + π := by gcongr; exact mk_range_le.trans h1
    _ = π := by rw [add_eq_self hπ, add_eq_self hπ]

theorem mk_filteredHull_le {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π)
    (hhom : ∀ a b : J, #(a ⟶ b) ≤ π) {S : Set J} (hS : #S ≤ π) :
    #(filteredHull S) ≤ π := by
  have hn : ∀ n, #(filteredHullStep^[n] S) ≤ π := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mk_filteredHullStep_le hπ hhom ih
  have he : filteredHull S = ⋃ n : ULift.{w} ℕ, filteredHullStep^[n.down] S := by
    ext x
    simp only [filteredHull, Set.mem_iUnion]
    exact ⟨fun ⟨n, h⟩ ↦ ⟨⟨n⟩, h⟩, fun ⟨n, h⟩ ↦ ⟨n.down, h⟩⟩
  rw [he]
  calc #↥(⋃ n : ULift.{w} ℕ, filteredHullStep^[n.down] S)
      ≤ #(ULift.{w} ℕ) * ⨆ n : ULift.{w} ℕ, #(filteredHullStep^[n.down] S) := mk_iUnion_le _
    _ ≤ ℵ₀ * π := by
        gcongr
        · simp
        · exact ciSup_le' fun n ↦ hn n.down
    _ = π := mul_eq_right hπ hπ aleph0_ne_zero

theorem exists_iterate_mem_filteredHull {S : Set J} {a b : J} (ha : a ∈ filteredHull S)
    (hb : b ∈ filteredHull S) :
    ∃ n, a ∈ filteredHullStep^[n] S ∧ b ∈ filteredHullStep^[n] S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hb
  exact ⟨max n m, filteredHullStep_iterate_mono S (le_max_left _ _) hn,
    filteredHullStep_iterate_mono S (le_max_right _ _) hm⟩

theorem mem_filteredHull_of_succ {S : Set J} {n : ℕ} {x : J}
    (h : x ∈ filteredHullStep (filteredHullStep^[n] S)) : x ∈ filteredHull S :=
  Set.mem_iUnion.2 ⟨n + 1, by rwa [Function.iterate_succ_apply']⟩

/-- The filtered hull of a nonempty set of objects is filtered. -/
theorem isFiltered_filteredHull {S : Set J} (hS : S.Nonempty) :
    IsFiltered (ObjectProperty.FullSubcategory (· ∈ filteredHull S)) where
  cocone_objs X Y := by
    obtain ⟨n, hX, hY⟩ := exists_iterate_mem_filteredHull X.property Y.property
    refine ⟨⟨IsFiltered.max X.obj Y.obj, mem_filteredHull_of_succ (n := n)
      (Or.inl (Or.inr ⟨(⟨X.obj, hX⟩, ⟨Y.obj, hY⟩), rfl⟩))⟩,
      ObjectProperty.homMk (IsFiltered.leftToMax _ _),
      ObjectProperty.homMk (IsFiltered.rightToMax _ _), trivial⟩
  cocone_maps {X Y} f g := by
    obtain ⟨n, hX, hY⟩ := exists_iterate_mem_filteredHull X.property Y.property
    refine ⟨⟨IsFiltered.coeq f.hom g.hom, mem_filteredHull_of_succ (n := n)
      (Or.inr ⟨⟨⟨X.obj, hX⟩, ⟨Y.obj, hY⟩, (f.hom, g.hom)⟩, rfl⟩)⟩,
      ObjectProperty.homMk (IsFiltered.coeqHom f.hom g.hom), ?_⟩
    ext
    exact IsFiltered.coeq_condition f.hom g.hom
  nonempty := ⟨⟨hS.some, subset_filteredHull S hS.some_mem⟩⟩

variable (J) in
/-- The filtered full subcategories of `J` with at most `π` objects, ordered by inclusion. -/
abbrev FilteredSubsets (π : Cardinal.{w}) :=
  {T : Set J // IsFiltered (ObjectProperty.FullSubcategory (· ∈ T)) ∧ #T ≤ π}

/-- Any `π` filtered full subcategories with at most `π` objects lie in one such subcategory. -/
theorem bddAbove_filteredSubsets {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π)
    (hhom : ∀ a b : J, #(a ⟶ b) ≤ π) (s : Set (FilteredSubsets J π)) (hs : #s ≤ π) :
    BddAbove s := by
  have : Nonempty J := IsFiltered.nonempty
  let U : Set J := {Classical.arbitrary J} ∪ ⋃ T ∈ s, T.1
  have hU : #U ≤ π := by
    refine (mk_union_le _ _).trans ?_
    calc #↥({Classical.arbitrary J} : Set J) + #↥(⋃ T ∈ s, T.1)
        ≤ π + #s * ⨆ T : s, #T.1.1 := by
          gcongr
          · exact (mk_singleton _).le.trans (one_le_aleph0.trans hπ)
          · exact mk_biUnion_le _ _
      _ ≤ π + π * π := by gcongr; exact ciSup_le' fun T ↦ T.1.2.2
      _ = π := by rw [mul_eq_self hπ, add_eq_self hπ]
  have hne : U.Nonempty := ⟨_, Or.inl rfl⟩
  refine ⟨⟨filteredHull U, isFiltered_filteredHull hne, mk_filteredHull_le hπ hhom hU⟩,
    fun T hT ↦ ?_⟩
  exact (Set.subset_biUnion_of_mem (u := fun T : FilteredSubsets J π ↦ T.1) hT).trans
    (Set.subset_union_right.trans (subset_filteredHull U))

/-- **I.9.13.1**: let `J` be a filtered category whose sets of arrows `Hom(j, j')` have at most `π`
elements, `π ≥ ℵ₀`. The filtered full subcategories of `J` with at most `π` objects, ordered by
inclusion, form an ordered set large compared to `π`. (SGA writes `π₀` for `π` in the bound on the
`Hom(j, j')`.) -/
theorem isLargeComparedTo_filteredSubsets {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π)
    (hhom : ∀ a b : J, #(a ⟶ b) ≤ π) : IsLargeComparedTo (FilteredSubsets J π) π := by
  have : Nonempty J := IsFiltered.nonempty
  refine ⟨⟨?_, ⟨fun a b ↦ ?_⟩⟩, bddAbove_filteredSubsets hπ hhom⟩
  · have hne : ({Classical.arbitrary J} : Set J).Nonempty := Set.singleton_nonempty _
    exact ⟨⟨filteredHull {Classical.arbitrary J}, isFiltered_filteredHull hne,
      mk_filteredHull_le hπ hhom ((mk_singleton _).le.trans (one_le_aleph0.trans hπ))⟩⟩
  · obtain ⟨c, hc⟩ := bddAbove_filteredSubsets hπ hhom {a, b}
      ((Set.toFinite _).lt_aleph0.le.trans hπ)
    exact ⟨c, hc (Set.mem_insert _ _), hc (Set.mem_insert_of_mem _ rfl)⟩

omit [IsFiltered J] in
/-- **I.9.13.1**, the count: if `c ≥ #J` and `c ≥ π ≥ ℵ₀`, there are at most `c^π` filtered full
subcategories of `J` with at most `π` objects. -/
theorem mk_filteredSubsets_le {π c : Cardinal.{w}} (hπ : ℵ₀ ≤ π) (hJ : #J ≤ c) (hπc : π ≤ c) :
    #(FilteredSubsets J π) ≤ c ^ π :=
  (mk_le_of_injective (f := fun T : FilteredSubsets J π ↦ (⟨T.1, T.2.2⟩ : {T : Set J // #T ≤ π}))
    fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)).trans
    ((mk_bounded_set_le J π).trans (power_le_power_right (max_le hJ (hπ.trans hπc))))

end SGA.SGA4.ExposeI
