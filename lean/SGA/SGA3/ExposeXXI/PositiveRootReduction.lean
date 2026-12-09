/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SimpleRoots

/-!
# SGA 3, Exposé XXI, 3.3.3, 3.3.4 and 3.3.9: lowering a positive root to a simple root

Let `Δ` be a base of a reduced root datum. `ord_Δ` is the height (mathlib's
`RootPairing.Base.height`).

* `exists_reflection_height_lt` (3.3.3): if `α` is positive and not simple, there is a simple root
  `β` with `s_β(α)` positive and of smaller height.
* `exists_partial_sums` (3.1.2): a root that is a sum of roots is reached through partial sums
  that are all roots.
* `isPositiveSystem_of_linearOrder` (3.2.7): systems of positive roots exist.
* `exists_simple_partial_sums`, `height_eq_length` (3.2.16): a positive root is reached by adding
  simple roots one at a time through positive roots, in `ord_Δ(α)` steps.
* `isPositiveSystem_of_order` (3.3.9): the roots positive for an ordering of `Γ₀(R)` form a
  system of positive roots.
* `exists_list_reflections` (3.3.4): if `α` is positive, there are simple roots `β₁, …, β_q` such
  that every `α_p = s_{β_p} ⋯ s_{β₁}(α)` is positive and `α_q` is simple.

SGA states both for indivisible roots of any root datum; here the datum is reduced, as in the rest
of `SimpleRoots`.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [P.IsReduced] (b : P.Base)

omit [Finite ι] [P.IsReduced] in
lemma pairingIn_int_eq (i j : ι) : P.pairingIn ℤ i j = P.pairing i j := by
  have h := P.algebraMap_pairingIn ℤ i j
  rwa [Algebra.algebraMap_self_apply] at h

/-- **XXI.3.3.3**: if `α` is positive and not simple, there is a simple root `β` such that
`s_β(α)` is positive and `ord_Δ(s_β(α)) < ord_Δ(α)`. -/
theorem exists_reflection_height_lt {i : ι} (hi : i ∈ positive b) (hs : i ∉ b.support) :
    ∃ j ∈ b.support, P.reflectionPerm j i ∈ positive b ∧
      b.height (P.reflectionPerm j i) < b.height i := by
  obtain ⟨j, hj, hpos⟩ := RootPairing.Base.IsPos.exists_mem_support_pos_pairingIn (b := b) hi
  have hij : i ≠ j := fun h ↦ hs (h ▸ hj)
  have hp : 0 < P.pairing i j := by
    have h := (P.zero_lt_pairingIn_iff' ℤ (i := j) (j := i)).mp hpos
    rwa [pairingIn_int_eq] at h
  refine ⟨j, hj, (reflection_mem_positive b hi hj hij).1, ?_⟩
  have hroot : P.root (P.reflectionPerm j i) = P.root i + (-P.pairing i j) • P.root j := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, sub_eq_add_neg, neg_smul]
  rw [b.height_add_zsmul hroot, b.height_one_of_mem_support hj, smul_eq_mul, mul_one]
  omega

/-- **XXI.3.3.4**: for a positive root `α` there are simple roots `β₁, …, β_q` (the list `l`) such
that `α_p = s_{β_p} ⋯ s_{β₁}(α)` is positive for `p = 1, …, q` and `α_q` is simple. -/
theorem exists_list_reflections {i : ι} (hi : i ∈ positive b) :
    ∃ l : List ι, (∀ j ∈ l, j ∈ b.support) ∧
      (∀ n ≤ l.length, (l.take n).foldl (fun k j ↦ P.reflectionPerm j k) i ∈ positive b) ∧
      l.foldl (fun k j ↦ P.reflectionPerm j k) i ∈ b.support := by
  suffices key : ∀ (n : ℕ) (i : ι), i ∈ positive b → b.height i ≤ n →
      ∃ l : List ι, (∀ j ∈ l, j ∈ b.support) ∧
        (∀ n ≤ l.length, (l.take n).foldl (fun k j ↦ P.reflectionPerm j k) i ∈ positive b) ∧
        l.foldl (fun k j ↦ P.reflectionPerm j k) i ∈ b.support from
    key (b.height i).toNat i hi (Int.self_le_toNat _)
  intro n
  induction n with
  | zero =>
    intro i hi hn
    have : 0 < b.height i := hi
    omega
  | succ n ih =>
    intro i hi hn
    by_cases hs : i ∈ b.support
    · refine ⟨[], by simp, fun m hm ↦ ?_, hs⟩
      simpa using hi
    · obtain ⟨j, hj, hk, hlt⟩ := exists_reflection_height_lt b hi hs
      obtain ⟨l, hl₁, hl₂, hl₃⟩ := ih _ hk (by omega)
      refine ⟨j :: l, ?_, fun m hm ↦ ?_, ?_⟩
      · intro j' hj'
        rcases List.mem_cons.mp hj' with rfl | h
        exacts [hj, hl₁ j' h]
      · rcases m with _ | m
        · simpa using hi
        · rw [List.take_succ_cons, List.foldl_cons]
          exact hl₂ m (by simpa using hm)
      · rw [List.foldl_cons]
        exact hl₃

section Order

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M')
  [PartialOrder (P.rootSpan ℤ)] [IsOrderedAddMonoid (P.rootSpan ℤ)]

/-- **XXI.3.3.9**: if `Γ₀(R)` carries a structure of ordered group for which every root is `> 0`
or `< 0`, the roots `> 0` form a system of positive roots. -/
theorem isPositiveSystem_of_order (h : ∀ i, 0 < P.rootSpanMem ℤ i ∨ P.rootSpanMem ℤ i < 0) :
    IsPositiveSystem P {i | 0 < P.rootSpanMem ℤ i} := by
  have hneg (i : ι) : P.rootSpanMem ℤ (P.reflectionPerm i i) = -P.rootSpanMem ℤ i :=
    Subtype.ext (root_neg i)
  refine ⟨fun {i} hi hi' ↦ ?_, fun i ↦ ?_, fun i j k hi hj hk ↦ ?_⟩
  · have hi'' : 0 < -P.rootSpanMem ℤ i := hneg i ▸ hi'
    exact absurd (add_pos hi hi'') (by rw [add_neg_cancel]; exact lt_irrefl 0)
  · rcases h i with hi | hi
    · exact Or.inl hi
    · right
      change 0 < P.rootSpanMem ℤ (P.reflectionPerm i i)
      rw [hneg]
      exact neg_pos.mpr hi
  · have e : P.rootSpanMem ℤ k = P.rootSpanMem ℤ i + P.rootSpanMem ℤ j := Subtype.ext hk
    change 0 < P.rootSpanMem ℤ k
    rw [e]
    exact add_pos hi hj

end Order

section LinearOrder

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M')
  [LinearOrder (P.rootSpan ℤ)] [IsOrderedAddMonoid (P.rootSpan ℤ)]

/-- **XXI.3.2.7**: systems of positive roots exist: for a total order on `Γ₀(R)` compatible with
addition (for instance the restriction of a totally ordered vector space structure on `𝒱(R)`), the
roots `> 0` (equivalently `≥ 0`, roots being nonzero) form a system of positive roots. -/
theorem isPositiveSystem_of_linearOrder : IsPositiveSystem P {i | 0 < P.rootSpanMem ℤ i} := by
  refine isPositiveSystem_of_order P fun i ↦ (lt_or_gt_of_ne fun h ↦ P.ne_zero i ?_).symm
  exact congrArg Subtype.val h

end LinearOrder

section PartialSums

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

/-- **XXI.3.1.2**: if a root `α` is a sum of roots `α_i` (with multiplicities, the multiset `l`),
there is a sequence `β₁, …, β_m` of roots taken from among the `α_i` whose partial sums
`γ_p = β₁ + ⋯ + β_p` are all roots, with `γ_m = α`. -/
theorem exists_partial_sums (l : Multiset ι) (k : ι) (h : P.root k = (l.map P.root).sum) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ l) ∧
      (∀ p ≤ L.length, 0 < p → ∃ j, P.root j = ((L.take p).map P.root).sum) ∧
      (L.map P.root).sum = P.root k := by
  classical
  induction hn : Multiset.card l using Nat.strong_induction_on generalizing l k with
  | _ n ih =>
    obtain ⟨i, hi, hik | ⟨k', hk'⟩⟩ := exists_sub_mem l k h
    · subst hik
      refine ⟨[i], by simpa using hi, fun p hp hp0 ↦ ⟨i, ?_⟩, by simp⟩
      obtain rfl : p = 1 := by simp at hp; omega
      simp
    · have e : (l.map P.root).sum = P.root i + ((l.erase i).map P.root).sum := by
        rw [← Multiset.sum_cons, ← Multiset.map_cons, Multiset.cons_erase hi]
      have hsum : P.root k' = ((l.erase i).map P.root).sum := by
        rw [hk', h, e]
        abel
      have hcard : Multiset.card (l.erase i) < n := by
        rw [← hn, Multiset.card_erase_of_mem hi]
        exact Nat.pred_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨i, hi⟩).ne'
      obtain ⟨L', hL'₁, hL'₂, hL'₃⟩ := ih _ hcard (l.erase i) k' hsum rfl
      refine ⟨L' ++ [i], fun j hj ↦ ?_, fun p hp hp0 ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hj with hj | hj
        · exact Multiset.mem_of_mem_erase (hL'₁ j hj)
        · rw [List.mem_singleton.mp hj]
          exact hi
      · rw [List.length_append, List.length_singleton] at hp
        rcases Nat.lt_or_ge p (L'.length + 1) with hp' | hp'
        · rw [List.take_append_of_le_length (by omega)]
          exact hL'₂ p (by omega) hp0
        · refine ⟨k, ?_⟩
          rw [List.take_of_length_le (by simp; omega), List.map_append, List.sum_append, hL'₃,
            hk']
          simp
      · rw [List.map_append, List.sum_append, hL'₃, hk']
        simp

/-- **XXI.3.2.16**, existence: for a positive root `α` there are simple roots `α₁, …, α_m` whose
partial sums are positive roots, with `α₁ + ⋯ + α_m = α`. -/
theorem exists_simple_partial_sums (b : P.Base) {k : ι} (hk : k ∈ positive b) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧
      (∀ p ≤ L.length, 0 < p → ∃ j ∈ positive b, P.root j = ((L.take p).map P.root).sum) ∧
      (L.map P.root).sum = P.root k := by
  classical
  -- `α` is a sum of simple roots
  have hsum : ∀ x ∈ AddSubmonoid.closure (P.root '' b.support), ∃ l : Multiset ι,
      (∀ j ∈ l, j ∈ b.support) ∧ x = (l.map P.root).sum := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨{j}, by simpa using hj, by simp⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l₁, h₁, rfl⟩ := hx
      obtain ⟨l₂, h₂, rfl⟩ := hy
      refine ⟨l₁ + l₂, fun j hj ↦ ?_, by simp⟩
      rcases Multiset.mem_add.mp hj with hj | hj
      exacts [h₁ j hj, h₂ j hj]
  obtain ⟨l, hl, hlk⟩ := hsum _ ((mem_positive_iff b k).mp hk)
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := exists_partial_sums l k hlk
  refine ⟨L, fun j hj ↦ hl j (hL₁ j hj), fun p hp hp0 ↦ ?_, hL₃⟩
  obtain ⟨j, hj⟩ := hL₂ p hp hp0
  refine ⟨j, (mem_positive_iff b j).mpr ?_, hj⟩
  rw [hj]
  refine (AddSubmonoid.closure _).list_sum_mem fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact AddSubmonoid.subset_closure ⟨i, hl i (hL₁ i (List.mem_of_mem_take hi)), rfl⟩

omit [Finite ι] in
/-- **XXI.3.2.16**, the length: if simple roots `α₁, …, α_m` have partial sums that are roots and
sum `α`, then `m = ord_Δ(α)`. -/
theorem height_eq_length (b : P.Base) (L : List ι) (hL : ∀ j ∈ L, j ∈ b.support)
    (hp : ∀ p ≤ L.length, 0 < p → ∃ j, P.root j = ((L.take p).map P.root).sum) {k : ι}
    (hk : (L.map P.root).sum = P.root k) : b.height k = L.length := by
  -- the height of the `p`-th partial sum is `p`
  have key : ∀ p ≤ L.length, 0 < p → ∀ j, P.root j = ((L.take p).map P.root).sum →
      b.height j = p := by
    intro p
    induction p with
    | zero => intro _ h; omega
    | succ p ih =>
      intro hpL _ j hj
      have hβ : L[p]'(by omega) ∈ b.support := hL _ (List.getElem_mem _)
      have htake : L.take (p + 1) = L.take p ++ [L[p]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hj
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · have e : P.root j = P.root (L[0]'(by omega)) := by
          rw [hj, List.take_zero, List.map_nil, List.sum_nil, zero_add]
        rw [P.root.injective e, b.height_one_of_mem_support hβ]
        rfl
      · obtain ⟨j', hj'⟩ := hp p (by omega) hp0
        have e : P.root j = P.root j' + P.root (L[p]'(by omega)) := by
          rw [hj, hj']
        rw [b.height_add e, ih (by omega) hp0 j' hj', b.height_one_of_mem_support hβ]
        push_cast
        ring
  have hpos : 0 < L.length := by
    rcases L with _ | ⟨a, L⟩
    · exact absurd hk.symm (by simpa using P.ne_zero k)
    · simp
  exact key L.length le_rfl hpos k (by rw [List.take_length, hk])

end PartialSums

end SGA.SGA3.ExposeXXI
