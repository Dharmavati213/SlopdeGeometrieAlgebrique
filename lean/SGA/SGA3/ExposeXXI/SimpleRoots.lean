/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import SGA.SGA3.ExposeXXI.PairsOfRoots

/-!
# SGA 3, Exposé XXI, §3.1–3.3 and 3.5.1: simple roots and positive roots

The root datum `P : RootDatum ι M M'` is finite and reduced. A system of simple roots is mathlib's `P.Base`. Mathlib asks the same for roots and
coroots; for a reduced root datum this is the same as SGA's definition (3.1.5). A set of roots is a set of indices `s : Set ι`.

* 3.1.2–3.1.4: `IsClosedSet`, `mem_of_mem_closure`.
* 3.2.1–3.2.8, 3.2.11, 3.2.12, 3.2.16: `IsPositiveSystem`, `positive`, `exists_base_positive_eq`, `support_eq_of_positive_eq`.
* 3.3.1–3.3.8: `reflection_mem_positive`, `mem_closure_simple_reflections`, `exists_image_subset`, `exists_weylGroup_map_eq`.
* 3.5.1: `pairing_two_rho`.

SGA's condition (P 3) says that positive rational combinations of elements of `R₊` which are roots are in `R₊`. Here a positive system is closed;
the two definitions are equivalent by 3.3.8 (`isPositiveSystem_iff`).
-/

open Set

open scoped TensorProduct

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Closed

/-- XXI.3.1.4, condition (i) of 3.1.3: a set of roots is closed if it contains `α + β`, for `α` and `β` in the set, as soon as `α + β` is a root. -/
def IsClosedSet (P : RootDatum ι M M') (s : Set ι) : Prop :=
  ∀ ⦃i j k : ι⦄, i ∈ s → j ∈ s → P.root k = P.root i + P.root j → k ∈ s

/-- XXI.3.1.1 and 3.1.2 in one step: if a root is a sum of roots, one of them is equal to it, or can be subtracted from it. -/
lemma exists_sub_mem (l : Multiset ι) (k : ι) (h : P.root k = (l.map P.root).sum) :
    ∃ i ∈ l, i = k ∨ P.root k - P.root i ∈ range P.root := by
  have hsum : (l.map fun i ↦ P.pairing i k).sum = 2 := by
    have e := congrArg (fun x ↦ P.toLinearMap x (P.coroot k)) h
    have e' : P.toLinearMap (l.map P.root).sum (P.coroot k) = (l.map fun i ↦ P.pairing i k).sum := by
      refine Multiset.induction_on l ?_ fun a l ih ↦ ?_
      · simp
      · rw [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, ih, Multiset.map_cons, Multiset.sum_cons]
        rfl
    rw [← e', ← e]
    exact P.pairing_same k
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ l, 0 < P.pairing i k := by
    by_contra! hc
    have key : ∀ l' : Multiset ι, (∀ i ∈ l', P.pairing i k ≤ 0) → (l'.map fun i ↦ P.pairing i k).sum ≤ 0 := fun l' ↦
      Multiset.induction_on l' (by simp) fun a l' ih h ↦ by
        rw [Multiset.map_cons, Multiset.sum_cons]
        have h₁ := h a (Multiset.mem_cons_self a l')
        have h₂ := ih fun i hi ↦ h i (Multiset.mem_cons_of_mem hi)
        omega
    have := key l hc
    omega
  refine ⟨i, hi, or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
  obtain ⟨j, hj⟩ := sub_mem_of_pairing_pos i k hpos hne
  exact ⟨P.reflectionPerm j j, by rw [P.root_reflectionPerm, P.reflection_apply_self, hj, neg_sub]⟩

/-- XXI.3.1.3, "(i) implies (ii)": a root which is a sum of elements of a closed set is in the set. -/
theorem mem_of_mem_closure {s : Set ι} (hs : IsClosedSet P s) {k : ι} (hk : P.root k ∈ AddSubmonoid.closure (P.root '' s)) : k ∈ s := by
  obtain ⟨l, hl, hl'⟩ : ∃ l : Multiset ι, (∀ i ∈ l, i ∈ s) ∧ (l.map P.root).sum = P.root k := by
    obtain ⟨l, hl, hl'⟩ := AddSubmonoid.exists_multiset_of_mem_closure hk
    choose f hf hf' using hl
    refine ⟨l.attach.map fun x ↦ f x.1 x.2, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hi
      exact hf x.1 x.2
    · rw [Multiset.map_map, ← hl']
      conv_rhs => rw [← Multiset.attach_map_val l]
      congr 1
      exact Multiset.map_congr rfl fun x _ ↦ hf' x.1 x.2
  clear hk
  induction hn : Multiset.card l generalizing l k with
  | zero =>
    rw [Multiset.card_eq_zero.mp hn] at hl'
    exact (P.ne_zero k hl'.symm).elim
  | succ n ih =>
    obtain ⟨i, hi, hik | hik⟩ := exists_sub_mem l k hl'.symm
    · exact hik ▸ hl i hi
    · obtain ⟨j, hj⟩ := hik
      obtain ⟨l', rfl⟩ := Multiset.exists_cons_of_mem hi
      rw [Multiset.map_cons, Multiset.sum_cons] at hl'
      have hj' : j ∈ s := ih l' (fun i hi ↦ hl i (Multiset.mem_cons_of_mem hi)) (by rw [hj, ← hl']; abel)
        (by rwa [Multiset.card_cons, Nat.add_right_cancel_iff] at hn)
      exact hs hj' (hl i (Multiset.mem_cons_self i l')) (by rw [hj, sub_add_cancel])

/-- XXI.3.1.3: a set of roots is closed if and only if every root which is a sum of elements of the set is in the set. -/
theorem isClosedSet_iff (s : Set ι) : IsClosedSet P s ↔ ∀ k, P.root k ∈ AddSubmonoid.closure (P.root '' s) → k ∈ s :=
  ⟨fun hs _ hk ↦ mem_of_mem_closure hs hk, fun h i j k hi hj hk ↦ h k (by
    rw [hk]
    exact add_mem (AddSubmonoid.subset_closure ⟨i, hi, rfl⟩) (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩))⟩

end Closed

section Positive

/-- XXI.3.2.1, with "closed" in place of (P 3): a system of positive roots. The index of `-α` is `P.reflectionPerm i i`, for `α = P.root i`. -/
structure IsPositiveSystem (P : RootDatum ι M M') (s : Set ι) : Prop where
  notMem_neg {i : ι} : i ∈ s → P.reflectionPerm i i ∉ s
  mem_or_neg_mem (i : ι) : i ∈ s ∨ P.reflectionPerm i i ∈ s
  isClosedSet : IsClosedSet P s

omit [Finite ι] in
lemma root_neg (i : ι) : P.root (P.reflectionPerm i i) = -P.root i := by rw [P.root_reflectionPerm, P.reflection_apply_self]

omit [Finite ι] in
lemma neg_neg_idx (i : ι) : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i :=
  P.root.injective (by rw [root_neg, root_neg, neg_neg])

/-- XXI.3.2.5: the roots which are positive for a system of simple roots. -/
def positive (b : P.Base) : Set ι := {i | b.IsPos i}

lemma mem_positive_iff (b : P.Base) (i : ι) : i ∈ positive b ↔ P.root i ∈ AddSubmonoid.closure (P.root '' b.support) := by
  constructor
  · intro hi
    refine hi.induction_on_add (p := fun i ↦ P.root i ∈ AddSubmonoid.closure (P.root '' b.support)) (fun i hi ↦ ?_) fun i j k hk hi hj ↦ ?_
    · exact AddSubmonoid.subset_closure ⟨i, hi, rfl⟩
    · rw [hk]
      exact add_mem hi (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩)
  · intro hi
    by_contra hn
    have hneg : b.IsPos (P.reflectionPerm i i) := (RootPairing.Base.IsPos.neg_iff_not b i).mpr hn
    have h1 : P.root (P.reflectionPerm i i) ∈ AddSubmonoid.closure (P.root '' b.support) := by
      refine hneg.induction_on_add (p := fun i ↦ P.root i ∈ AddSubmonoid.closure (P.root '' b.support)) (fun i hi ↦ ?_)
        fun i j k hk hi hj ↦ ?_
      · exact AddSubmonoid.subset_closure ⟨i, hi, rfl⟩
      · rw [hk]
        exact add_mem hi (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩)
    have hcl : IsClosedSet P {i | b.IsPos i} := fun i j k hi hj hk ↦ RootPairing.Base.IsPos.add hi hj hk
    have hsub : P.root '' (b.support : Set ι) ⊆ P.root '' {i | b.IsPos i} :=
      image_mono fun i hi ↦ RootPairing.Base.isPos_of_mem_support hi
    exact hn (mem_of_mem_closure hcl (AddSubmonoid.closure_mono hsub hi))

omit [Finite ι] in
/-- XXI.3.2.6, first part: the roots which are positive for a system of simple roots are a system of positive roots. -/
theorem isPositiveSystem_positive (b : P.Base) : IsPositiveSystem P (positive b) where
  notMem_neg {i} hi hn := (RootPairing.Base.IsPos.neg_iff_not b i).mp hn hi
  mem_or_neg_mem i := RootPairing.Base.IsPos.or_neg b i
  isClosedSet _ _ _ hi hj hk := RootPairing.Base.IsPos.add hi hj hk

omit [Finite ι] in
/-- XXI.3.2.3: if one system of positive roots is contained in another one, they are equal. -/
theorem IsPositiveSystem.eq_of_subset {s t : Set ι} (hs : IsPositiveSystem P s) (ht : IsPositiveSystem P t) (h : s ⊆ t) : s = t := by
  refine h.antisymm fun i hi ↦ ?_
  rcases hs.mem_or_neg_mem i with hi' | hi'
  · exact hi'
  · exact (ht.notMem_neg hi (h hi')).elim

/-- XXI.3.2.6, second part: a system of simple roots is contained in a system of positive roots `R₊` if and only if `R₊` is the set of its
positive roots. -/
theorem support_subset_iff (b : P.Base) {s : Set ι} (hs : IsPositiveSystem P s) : (b.support : Set ι) ⊆ s ↔ s = positive b := by
  constructor
  · intro h
    refine ((isPositiveSystem_positive b).eq_of_subset hs fun i hi ↦ ?_).symm
    exact mem_of_mem_closure hs.isClosedSet (AddSubmonoid.closure_mono (image_mono h) ((mem_positive_iff b i).mp hi))
  · rintro rfl i hi
    exact RootPairing.Base.isPos_of_mem_support hi

/-- XXI.3.2.9, 3.2.14: a positive root is simple if and only if it is not the sum of two positive roots. -/
theorem mem_support_iff (b : P.Base) {k : ι} (hk : k ∈ positive b) :
    k ∈ b.support ↔ ∀ i ∈ positive b, ∀ j ∈ positive b, P.root k ≠ P.root i + P.root j := by
  constructor
  · intro hs i hi j hj h
    have e := b.height_add h
    rw [RootPairing.Base.height_one_of_mem_support hs] at e
    have hi' : 0 < b.height i := hi
    have hj' : 0 < b.height j := hj
    omega
  · intro h
    have hk' : b.IsPos k := hk
    by_contra hs
    have key : ∀ i, b.IsPos i → (i ∈ b.support ∨ ∃ i' ∈ positive b, ∃ j ∈ positive b, P.root i = P.root i' + P.root j) := by
      intro i hi
      obtain ⟨j, hj, hpos⟩ := hi.exists_mem_support_pos_pairingIn
      by_cases hij : j = i
      · exact .inl (hij ▸ hj)
      · right
        rw [pairingIn_eq] at hpos
        obtain ⟨m, hm⟩ := sub_mem_of_pairing_pos j i hpos hij
        have hm' : P.root (P.reflectionPerm m m) = P.root i - P.root j := by rw [root_neg, hm, neg_sub]
        exact ⟨_, RootPairing.Base.IsPos.sub hi hj hm', j, RootPairing.Base.isPos_of_mem_support hj, by rw [hm', sub_add_cancel]⟩
    rcases key k hk' with hs' | ⟨i, hi, j, hj, e⟩
    · exact hs hs'
    · exact h i hi j hj e

/-- XXI.3.2.8, uniqueness: a system of simple roots is determined by its positive roots. -/
theorem support_eq_of_positive_eq (b b' : P.Base) (h : positive b = positive b') : b.support = b'.support := by
  have hsub (b b' : P.Base) (h : positive b = positive b') : b.support ⊆ b'.support := by
    intro k hk
    have hk' : k ∈ positive b := RootPairing.Base.isPos_of_mem_support hk
    rw [mem_support_iff b' (h ▸ hk'), ← h]
    exact (mem_support_iff b hk').mp hk
  exact (hsub b b' h).antisymm (hsub b' b h.symm)

/-- XXI.3.2.11: `(β^*, α) ≤ 0` for two different simple roots. -/
theorem pairing_nonpos_of_simple (b : P.Base) {i j : ι} (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j) : P.pairing i j ≤ 0 := by
  by_contra! hpos
  obtain ⟨m, hm⟩ := sub_mem_of_pairing_pos i j hpos hij
  exact b.sub_notMem_range_root hi hj ⟨m, hm⟩

/-- XXI.3.2.16: a positive root is a sum `α₁ + ⋯ + αₘ` of simple roots, all of whose partial sums are roots. -/
theorem exists_eq_sum (b : P.Base) {i : ι} (hi : i ∈ positive b) : ∃ n, ∃ f : Fin n → ι, range f ⊆ b.support ∧
    P.root i = ∑ m, P.root (f m) ∧ ∀ m, ∑ m' ≤ m, P.root (f m') ∈ range P.root :=
  RootPairing.Base.exists_eq_sum_and_forall_sum_mem_of_isPos hi

end Positive

section Reflections

variable [P.IsReduced] (b : P.Base)

/-- XXI.3.3.1, 3.3.2: the reflection of a simple root `β` permutes the positive roots different from `β`. -/
theorem reflection_mem_positive {i j : ι} (hi : i ∈ positive b) (hj : j ∈ b.support) (hij : i ≠ j) :
    P.reflectionPerm j i ∈ positive b ∧ P.reflectionPerm j i ≠ j := by
  refine ⟨RootPairing.Base.IsPos.reflectionPerm hi hj hij, fun h ↦ ?_⟩
  have e : P.root i = -P.root j := by
    have e := congrArg P.root h
    rw [P.root_reflectionPerm] at e
    rw [← P.reflection_same j (P.root i), e, P.reflection_apply_self]
  have hneg : i = P.reflectionPerm j j := P.root.injective (by rw [e, root_neg])
  exact (isPositiveSystem_positive b).notMem_neg (RootPairing.Base.isPos_of_mem_support hj) (hneg ▸ hi)

/-- XXI.3.3.4, 3.3.5: every root is conjugate to a simple root by a product of simple reflections. -/
theorem exists_mem_support (i : ι) : ∃ w ∈ Subgroup.closure (RootPairing.Equiv.reflection P '' b.support), ∃ j ∈ b.support,
    w.indexEquiv j = i := by
  refine b.induction_reflect i (p := fun i ↦ ∃ w ∈ Subgroup.closure (RootPairing.Equiv.reflection P '' b.support), ∃ j ∈ b.support,
    w.indexEquiv j = i) (fun i ⟨w, hw, j, hj, h⟩ ↦ ?_) (fun i hi ↦ ⟨1, one_mem _, i, hi, rfl⟩) fun i j ⟨w, hw, k, hk, h⟩ hj ↦ ?_
  · refine ⟨w * RootPairing.Equiv.reflection P j, mul_mem hw (Subgroup.subset_closure ⟨j, hj, rfl⟩), j, hj, P.root.injective ?_⟩
    rw [root_neg, RootPairing.Equiv.root_indexEquiv_eq_smul, mul_smul, RootPairing.Equiv.reflection_smul, P.reflection_apply_self,
      smul_neg, ← RootPairing.Equiv.root_indexEquiv_eq_smul, h]
  · refine ⟨RootPairing.Equiv.reflection P j * w, mul_mem (Subgroup.subset_closure ⟨j, hj, rfl⟩) hw, k, hk, P.root.injective ?_⟩
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, mul_smul, ← RootPairing.Equiv.root_indexEquiv_eq_smul, h,
      RootPairing.Equiv.reflection_smul, P.root_reflectionPerm]

omit [Finite ι] [RootPairing.IsReduced P] in
/-- The reflection of `w(α)` is `w s_α w⁻¹`, for an automorphism `w` of the root datum. -/
lemma reflection_indexEquiv (w : P.Aut) (j : ι) :
    RootPairing.Equiv.reflection P (w.indexEquiv j) = w * RootPairing.Equiv.reflection P j * w⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext fun x ↦ ?_)
  change P.reflection (w.indexEquiv j) (w.weightEquiv x) = w.weightEquiv (P.reflection j x)
  exact (w.weightEquiv_reflection j x).symm

/-- XXI.3.3.5: the Weyl group is generated by the reflections of the simple roots. -/
theorem closure_simple_reflections : Subgroup.closure (RootPairing.Equiv.reflection P '' b.support) = P.weylGroup := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨j, -, rfl⟩
    exact P.reflection_mem_weylGroup j
  · rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw, j, hj, rfl⟩ := exists_mem_support b i
    rw [reflection_indexEquiv]
    exact mul_mem (mul_mem hw (Subgroup.subset_closure ⟨j, hj, rfl⟩)) (inv_mem hw)

/-- The positive roots, as a finite set. -/
noncomputable def posFinset : Finset ι := (Set.toFinite (positive b)).toFinset

omit [RootPairing.IsReduced P] in
lemma mem_posFinset {i : ι} : i ∈ posFinset b ↔ i ∈ positive b := Set.Finite.mem_toFinset _

/-- A sum over the positive roots is zero, if the reflection of a simple root `β` changes the sign of its terms, except for `β`. -/
lemma sum_posFinset (f : ι → ℤ) {j : ι} (hj : j ∈ b.support) (hf : ∀ i, f (P.reflectionPerm j i) = -f i) :
    ∑ i ∈ posFinset b, f i = f j := by
  classical
  have hjp : j ∈ posFinset b := (mem_posFinset b).mpr (RootPairing.Base.isPos_of_mem_support hj)
  rw [← Finset.add_sum_erase _ _ hjp, add_eq_left]
  have key : ∑ i ∈ (posFinset b).erase j, f i = ∑ i ∈ (posFinset b).erase j, f (P.reflectionPerm j i) := by
    refine (Finset.sum_bij' (fun i _ ↦ P.reflectionPerm j i) (fun i _ ↦ P.reflectionPerm j i) ?_ ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_erase, mem_posFinset] at hi ⊢
      exact (reflection_mem_positive b hi.2 hj hi.1).symm
    · intro i hi
      rw [Finset.mem_erase, mem_posFinset] at hi ⊢
      exact (reflection_mem_positive b hi.2 hj hi.1).symm
    · intro i _
      exact P.root.injective (by rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same])
    · intro i _
      exact P.root.injective (by rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same])
    · intro i _
      rfl
  simp only [hf, Finset.sum_neg_distrib] at key
  omega

/-- XXI.3.5.1: `(β^*, 2 ρ) = 2` for every simple root `β`, where `2 ρ` is the sum of the positive roots. -/
theorem pairing_two_rho {j : ι} (hj : j ∈ b.support) : ∑ i ∈ posFinset b, P.pairing i j = 2 := by
  rw [sum_posFinset b (fun i ↦ P.pairing i j) hj fun i ↦ ?_, P.pairing_same]
  change P.pairing (P.reflectionPerm j i) j = _
  rw [← P.pairing_reflectionPerm, P.pairing_reflectionPerm_self_right]

/-- The linear form `x ↦ (2 ρ^*, x)`, where `2 ρ^*` is the sum of the positive coroots. -/
noncomputable def twoRhoDual : M →+ ℤ := ∑ i ∈ posFinset b, (P.coroot' i).toAddMonoidHom

omit [RootPairing.IsReduced P] in
lemma twoRhoDual_root (k : ι) : twoRhoDual b (P.root k) = ∑ i ∈ posFinset b, P.pairing k i := by
  rw [twoRhoDual, AddMonoidHom.finsetSum_apply]
  rfl

/-- XXI.3.5.1 for the dual root datum: `(2 ρ^*, β) = 2` for every simple root `β`. -/
theorem twoRhoDual_simple {j : ι} (hj : j ∈ b.support) : twoRhoDual b (P.root j) = 2 := by
  rw [twoRhoDual_root, sum_posFinset b (fun i ↦ P.pairing j i) hj fun i ↦ ?_, P.pairing_same]
  change P.pairing j (P.reflectionPerm j i) = _
  rw [P.pairing_reflectionPerm, P.pairing_reflectionPerm_self_left]

/-- XXI.3.5.2 (ii): the order of a positive root is `(ρ^*, α)`. -/
theorem two_mul_height {k : ι} (hk : k ∈ positive b) : twoRhoDual b (P.root k) = 2 * b.height k := by
  refine RootPairing.Base.IsPos.induction_on_add (p := fun k ↦ twoRhoDual b (P.root k) = 2 * b.height k) hk (fun j hj ↦ ?_)
    fun i j k hk hi hj ↦ ?_
  · rw [twoRhoDual_simple b hj, RootPairing.Base.height_one_of_mem_support hj, mul_one]
  · rw [hk, map_add, hi, twoRhoDual_simple b hj, b.height_add hk, RootPairing.Base.height_one_of_mem_support hj]
    ring

/-- XXI.3.5.2 (i): `(ρ^*, α) > 0` for every positive root `α`. -/
theorem twoRhoDual_pos {k : ι} (hk : k ∈ positive b) : 0 < twoRhoDual b (P.root k) := by
  rw [two_mul_height b hk]
  exact mul_pos two_pos hk

lemma twoRhoDual_nonneg {x : M} (hx : x ∈ AddSubmonoid.closure (P.root '' positive b)) : 0 ≤ twoRhoDual b x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact (twoRhoDual_pos b hi).le
  | zero => rw [map_zero]
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_nonneg hx hy

omit [RootPairing.IsReduced P] in
/-- The positive roots of the image of a base by an automorphism. -/
lemma mem_positive_map (w : P.Aut) (i : ι) : w.indexEquiv i ∈ positive (b.map w) ↔ i ∈ positive b := by
  classical
  rw [mem_positive_iff, mem_positive_iff, RootPairing.Base.support_map_eq, RootPairing.Equiv.root_indexEquiv_eq_smul, Finset.coe_image]
  have e : P.root '' (w.indexEquiv '' (b.support : Set ι)) = w.weightEquiv '' (P.root '' (b.support : Set ι)) := by
    rw [image_image, image_image]
    exact image_congr fun j _ ↦ RootPairing.Equiv.root_indexEquiv_eq_smul P j w
  have e' : AddSubmonoid.closure (w.weightEquiv '' (P.root '' (b.support : Set ι))) =
      (AddSubmonoid.closure (P.root '' (b.support : Set ι))).map (w.weightEquiv : M →+ M) :=
    (AddMonoidHom.map_mclosure (w.weightEquiv : M →+ M) _).symm
  rw [e, e']
  constructor
  · rintro ⟨x, hx, hx'⟩
    have hx'' : w.weightEquiv x = w.weightEquiv (P.root i) := hx'
    rwa [← w.weightEquiv.injective hx'']
  · exact fun h ↦ ⟨_, h, rfl⟩

/-- XXI.3.3.6: let `R₊` be the system of positive roots of a base `b`, and `P'` a closed set of roots with `P' ∪ -P' = R`. There is an element `w` of
the Weyl group such that `w(R₊) ⊆ P'`. -/
theorem exists_image_subset {t : Set ι} (ht : IsClosedSet P t) (ht' : ∀ i, i ∈ t ∨ P.reflectionPerm i i ∈ t) :
    ∃ w ∈ P.weylGroup, positive (b.map w) ⊆ t := by
  classical
  let f : P.weylGroup → ℕ := fun w ↦ (positive (b.map w.1) ∩ t).ncard
  have hbdd : ∃ w : P.weylGroup, ∀ w' : P.weylGroup, f w' ≤ f w := by
    have hfin : (range f).Finite := (Set.finite_Iic (Nat.card ι)).subset fun _ ⟨w, hw⟩ ↦ by
      rw [← hw, mem_Iic, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (subset_univ _) finite_univ
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Set.exists_max_image _ id hfin ⟨f 1, mem_range_self 1⟩
    exact ⟨w, fun w' ↦ hw _ (mem_range_self w')⟩
  obtain ⟨⟨w, hw⟩, hmax⟩ := hbdd
  refine ⟨w, hw, fun i hi ↦ ?_⟩
  -- the simple roots are in `t`
  have hsimple : ((b.map w).support : Set ι) ⊆ t := by
    intro j hj
    by_contra hjt
    have hjneg : P.reflectionPerm j j ∈ t := (ht' j).resolve_left hjt
    let w' : P.weylGroup := ⟨RootPairing.Equiv.reflection P j * w, mul_mem (P.reflection_mem_weylGroup j) hw⟩
    have hpos' (k : ι) : k ∈ positive (b.map w'.1) ↔ P.reflectionPerm j k ∈ positive (b.map w) := by
      have e₁ : w'.1.indexEquiv (w.indexEquiv.symm (P.reflectionPerm j k)) = k := by
        refine P.root.injective ?_
        rw [RootPairing.Equiv.root_indexEquiv_eq_smul, mul_smul, ← RootPairing.Equiv.root_indexEquiv_eq_smul, Equiv.apply_symm_apply,
          RootPairing.Equiv.reflection_smul, P.root_reflectionPerm, P.reflection_same]
      have h₁ := mem_positive_map b w'.1 (w.indexEquiv.symm (P.reflectionPerm j k))
      have h₂ := mem_positive_map b w (w.indexEquiv.symm (P.reflectionPerm j k))
      rw [e₁] at h₁
      rw [Equiv.apply_symm_apply] at h₂
      exact h₁.trans h₂.symm
    have hlt : f ⟨w, hw⟩ < f w' := by
      refine Set.ncard_lt_ncard ⟨fun k hk ↦ ⟨(hpos' k).mpr ?_, hk.2⟩, fun hsub ↦ ?_⟩ (Set.toFinite _)
      · have hkj : k ≠ j := fun h ↦ hjt (h ▸ hk.2)
        exact (reflection_mem_positive (b.map w) hk.1 hj hkj).1
      · have hmem : P.reflectionPerm j j ∈ positive (b.map w'.1) ∩ t := by
          refine ⟨(hpos' _).mpr ?_, hjneg⟩
          have e : P.reflectionPerm j (P.reflectionPerm j j) = j := P.root.injective (by
            rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same])
          rw [e]
          exact RootPairing.Base.isPos_of_mem_support hj
        exact (isPositiveSystem_positive (b.map w)).notMem_neg (RootPairing.Base.isPos_of_mem_support hj) (hsub hmem).1
    exact absurd (hmax w') (not_le.mpr hlt)
  exact mem_of_mem_closure ht (AddSubmonoid.closure_mono (image_mono hsimple) ((mem_positive_iff _ i).mp hi))

/-- XXI.3.3.7: the Weyl group acts transitively on the systems of simple roots. -/
theorem exists_weylGroup_map_eq (b' : P.Base) : ∃ w ∈ P.weylGroup, (b.map w).support = b'.support := by
  obtain ⟨w, hw, h⟩ := exists_image_subset b (isPositiveSystem_positive b').isClosedSet (isPositiveSystem_positive b').mem_or_neg_mem
  exact ⟨w, hw, support_eq_of_positive_eq _ _ ((isPositiveSystem_positive _).eq_of_subset (isPositiveSystem_positive b') h)⟩

include b in
/-- XXI.3.3.8 and 3.2.8, existence: a closed set of roots with (P 1) and (P 2) is the set of positive roots of a system of simple roots. The statement
assumes that there is some base; see `nonempty_base`. -/
theorem IsPositiveSystem.exists_base {s : Set ι} (hs : IsPositiveSystem P s) : ∃ b' : P.Base, positive b' = s := by
  obtain ⟨w, -, h⟩ := exists_image_subset b hs.isClosedSet hs.mem_or_neg_mem
  exact ⟨b.map w, (isPositiveSystem_positive _).eq_of_subset hs h⟩

include b in
/-- XXI.3.3.8: the definition of systems of positive roots by (P 1), (P 2), (P 3) is equivalent to the definition by (P 1), (P 2) and "closed". Here (P 3)
says: if a positive multiple of a root is a sum of elements of the set, the root is in the set. -/
theorem isPositiveSystem_iff (s : Set ι) : IsPositiveSystem P s ↔ (∀ i ∈ s, P.reflectionPerm i i ∉ s) ∧
    (∀ i, i ∈ s ∨ P.reflectionPerm i i ∈ s) ∧ ∀ (k : ι) (n : ℕ), 0 < n → n • P.root k ∈ AddSubmonoid.closure (P.root '' s) → k ∈ s := by
  constructor
  · intro hs
    refine ⟨fun _ hi ↦ hs.notMem_neg hi, hs.mem_or_neg_mem, fun k n hn hk ↦ ?_⟩
    obtain ⟨b', rfl⟩ := hs.exists_base b
    by_contra hk'
    have hneg : P.reflectionPerm k k ∈ positive b' := ((isPositiveSystem_positive b').mem_or_neg_mem k).resolve_left hk'
    have e₁ : 0 ≤ twoRhoDual b' (n • P.root k) := twoRhoDual_nonneg b' hk
    have e₂ : 0 < twoRhoDual b' (P.root (P.reflectionPerm k k)) := twoRhoDual_pos b' hneg
    rw [root_neg, map_neg] at e₂
    rw [map_nsmul, nsmul_eq_mul] at e₁
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun hi ↦ h₁ _ hi, h₂, fun i j k hi hj hk ↦ h₃ k 1 one_pos ?_⟩
    rw [one_smul, hk]
    exact add_mem (AddSubmonoid.subset_closure ⟨i, hi, rfl⟩) (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩)

end Reflections

section Existence

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

instance isCrystallographic_rational : (rationalRootPairing P).IsCrystallographic where
  exists_value i j := ⟨P.pairing i j, (P.extendScalars_pairing ℚ i j).symm⟩

/-- The element `1 ⊗ x` of `M ⊗ ℚ` is in the monoid generated by the `1 ⊗ y`, for `y` in a set, only if `x` is in the monoid generated by the set. -/
lemma mem_closure_of_one_tmul {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {s : Set N} {x : N}
    (hx : (1 : ℚ) ⊗ₜ[ℤ] x ∈ AddSubmonoid.closure ((fun y : N ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' s)) : x ∈ AddSubmonoid.closure s := by
  let f : N →+ ℚ ⊗[ℤ] N := (TensorProduct.mk ℤ ℚ N 1).toAddMonoidHom
  have hf : AddSubmonoid.closure ((fun y : N ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' s) = (AddSubmonoid.closure s).map f :=
    (AddMonoidHom.map_mclosure f s).symm
  rw [hf] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [← RootPairing.one_tmul_injective ℤ N ℚ hyx]

omit [Finite ι] in
lemma isReduced_rational [P.IsReduced] : (rationalRootPairing P).IsReduced where
  eq_or_eq_neg i j h := by
    by_cases hl : LinearIndependent ℤ ![P.root i, P.root j]
    · refine absurd ?_ h
      rw [LinearIndependent.pair_iff] at hl ⊢
      intro a b hab
      have hd : ((a.num * b.den : ℤ) : ℚ) ⊗ₜ[ℤ] P.root i + ((b.num * a.den : ℤ) : ℚ) ⊗ₜ[ℤ] P.root j = 0 := by
        have e := congrArg (fun z ↦ ((a.den * b.den : ℕ) : ℚ) • z) hab
        have ha : ((a.den * b.den : ℕ) : ℚ) * a = (a.num * b.den : ℤ) := by
          push_cast
          rw [mul_comm (a.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
          ring
        have hb : ((a.den * b.den : ℕ) : ℚ) * b = (b.num * a.den : ℤ) := by
          push_cast
          rw [mul_assoc, Rat.den_mul_eq_num]
          ring
        rw [smul_add, smul_smul, smul_smul, ha, hb, smul_zero] at e
        have e' (c : ℚ) (x : M) : c • ((1 : ℚ) ⊗ₜ[ℤ] x) = c ⊗ₜ[ℤ] x := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        change _ • ((1 : ℚ) ⊗ₜ[ℤ] P.root i) + _ • ((1 : ℚ) ⊗ₜ[ℤ] P.root j) = 0 at e
        rwa [e', e'] at e
      have hz : (a.num * b.den : ℤ) • P.root i + (b.num * a.den : ℤ) • P.root j = 0 := by
        refine RootPairing.one_tmul_injective ℤ M ℚ ?_
        change (1 : ℚ) ⊗ₜ[ℤ] _ = (1 : ℚ) ⊗ₜ[ℤ] (0 : M)
        rw [TensorProduct.tmul_zero, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, zsmul_one, zsmul_one]
        exact hd
      obtain ⟨h₁, h₂⟩ := hl _ _ hz
      have hbd : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_nz
      have had : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_nz
      exact ⟨Rat.zero_of_num_zero ((mul_eq_zero.mp h₁).resolve_right hbd), Rat.zero_of_num_zero ((mul_eq_zero.mp h₂).resolve_right had)⟩
    · rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i j hl with h | h
      · exact .inl (congrArg (fun x : M ↦ (1 : ℚ) ⊗ₜ[ℤ] x) h)
      · refine .inr ((congrArg (fun x : M ↦ (1 : ℚ) ⊗ₜ[ℤ] x) h).trans ?_)
        exact TensorProduct.tmul_neg _ _

/-- The root system over `ℚ` of a root datum, in the spaces generated by the roots and the coroots. -/
noncomputable abbrev rationalRootSystem (P : RootDatum ι M M') :
    RootPairing ι ℚ (Submodule.span ℚ (range (rationalRootPairing P).root)) (Submodule.span ℚ (range (rationalRootPairing P).coroot)) :=
  haveI : Fintype ι := Fintype.ofFinite ι
  (rationalRootPairing P).restrictScalars ℚ

instance : (rationalRootSystem P).IsCrystallographic where
  exists_value i j := ⟨P.pairing i j, by
    have : Fintype ι := Fintype.ofFinite ι
    have h : algebraMap ℚ ℚ ((rationalRootSystem P).pairing i j) = (rationalRootPairing P).pairing i j :=
      RootPairing.restrictScalars_pairing _ _ i j
    refine (P.extendScalars_pairing ℚ i j).symm.trans (h.symm.trans ?_)
    rfl⟩

lemma isReduced_rationalRootSystem [P.IsReduced] : (rationalRootSystem P).IsReduced where
  eq_or_eq_neg i j h := by
    have hred := isReduced_rational (P := P)
    have h' : ¬ LinearIndependent ℚ ![(rationalRootPairing P).root i, (rationalRootPairing P).root j] := by
      refine fun hl ↦ h ?_
      rw [LinearIndependent.pair_iff] at hl ⊢
      exact fun a b hab ↦ hl a b (congrArg Subtype.val hab)
    exact (hred.eq_or_eq_neg i j h').imp (fun e ↦ Subtype.ext e) fun e ↦ Subtype.ext e

/-- XXI.3.2.7, 3.2.8: a reduced root datum has a system of simple roots. -/
theorem nonempty_base [P.IsReduced] : Nonempty P.Base := by
  have := isReduced_rationalRootSystem (P := P)
  obtain ⟨b⟩ := (rationalRootSystem P).nonempty_base
  let g : Submodule.span ℚ (range (rationalRootPairing P).root) →ₗ[ℚ] ℚ ⊗[ℤ] M := Submodule.subtype _
  let g' : Submodule.span ℚ (range (rationalRootPairing P).coroot) →ₗ[ℚ] ℚ ⊗[ℤ] M' := Submodule.subtype _
  have hroot {x : Submodule.span ℚ (range (rationalRootPairing P).root)}
      (hx : x ∈ AddSubmonoid.closure ((rationalRootSystem P).root '' b.support)) :
      x.1 ∈ AddSubmonoid.closure ((fun y : M ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' (P.root '' b.support)) := by
    have h : g x ∈ (AddSubmonoid.closure ((rationalRootSystem P).root '' b.support)).map g := ⟨x, hx, rfl⟩
    rw [AddMonoidHom.map_mclosure, image_image] at h
    rw [image_image]
    exact h
  have hcoroot {x : Submodule.span ℚ (range (rationalRootPairing P).coroot)}
      (hx : x ∈ AddSubmonoid.closure ((rationalRootSystem P).coroot '' b.support)) :
      x.1 ∈ AddSubmonoid.closure ((fun y : M' ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' (P.coroot '' b.support)) := by
    have h : g' x ∈ (AddSubmonoid.closure ((rationalRootSystem P).coroot '' b.support)).map g' := ⟨x, hx, rfl⟩
    rw [AddMonoidHom.map_mclosure, image_image] at h
    rw [image_image]
    exact h
  refine ⟨{ support := b.support, linearIndepOn_root := ?_, linearIndepOn_coroot := ?_, root_mem_or_neg_mem := fun i ↦ ?_,
            coroot_mem_or_neg_mem := fun i ↦ ?_ }⟩
  · have h : LinearIndependent ℚ (g ∘ fun i : b.support ↦ (rationalRootSystem P).root i) :=
      b.linearIndepOn_root.map' g (Submodule.ker_subtype _)
    exact LinearIndependent.of_comp (TensorProduct.mk ℤ ℚ M 1) (h.restrict_scalars' ℤ)
  · have h : LinearIndependent ℚ (g' ∘ fun i : b.support ↦ (rationalRootSystem P).coroot i) :=
      b.linearIndepOn_coroot.map' g' (Submodule.ker_subtype _)
    exact LinearIndependent.of_comp (TensorProduct.mk ℤ ℚ M' 1) (h.restrict_scalars' ℤ)
  · refine (b.root_mem_or_neg_mem i).imp (fun h ↦ mem_closure_of_one_tmul (hroot h)) fun h ↦ mem_closure_of_one_tmul ?_
    rw [TensorProduct.tmul_neg]
    exact hroot h
  · refine (b.coroot_mem_or_neg_mem i).imp (fun h ↦ mem_closure_of_one_tmul (hcoroot h)) fun h ↦ mem_closure_of_one_tmul ?_
    rw [TensorProduct.tmul_neg]
    exact hcoroot h

/-- XXI.3.2.8: the positive roots of systems of simple roots are exactly the systems of positive roots. -/
theorem exists_base_positive_eq [P.IsReduced] {s : Set ι} (hs : IsPositiveSystem P s) : ∃ b : P.Base, positive b = s :=
  hs.exists_base (nonempty_base (P := P)).some

end Existence

end SGA.SGA3.ExposeXXI
