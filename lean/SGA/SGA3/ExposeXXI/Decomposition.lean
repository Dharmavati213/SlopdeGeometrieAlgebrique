/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Morphisms

/-!
# SGA 3, Exposé XXI, 7.1, 7.2 and 7.5.1: decomposition of a root datum, and lengths of roots

* 7.1.1–7.1.5: `IsSplitting`, `rootsOf_inter_eq`, `isSplitting_rootsOf`, `IsIrreducibleDatum`, `isIrreducible_tfae`, `component`.
* 2.3.2: `exists_weylGroup_of_pairing_ne_zero`.
* 7.2.2–7.2.5, 7.2.7: `exists_weylGroup_of_ell_eq`, `ell_cases`, `ell_mul_ell_dual_eq`, `exists_longHom`.
* 7.5.1: `PMorphism.q_sq_mul_ell`.

The length `long(α)` of the text is `ℓ(α)`, divided by the smallest value of `ℓ` on the irreducible component of `α`. Here `ℓ(α)` is written
`P.RootForm (P.root i) (P.root i)`. Most statements are about the quotients `ℓ(α) / ℓ(β)`.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Splitting

variable (P) in
/-- A partition of the roots into two closed symmetric sets `s` and `sᶜ` (XXI.7.1.1 (i)). The complement of a symmetric set is symmetric. -/
structure IsSplitting (s : Set ι) : Prop where
  isClosedSet : IsClosedSet P s
  isClosedSet_compl : IsClosedSet P sᶜ
  isSymmetricSet : IsSymmetricSet P s

lemma IsSplitting.compl {s : Set ι} (hs : IsSplitting P s) : IsSplitting P sᶜ where
  isClosedSet := hs.isClosedSet_compl
  isClosedSet_compl := by rw [compl_compl]; exact hs.isClosedSet
  isSymmetricSet i hi hn := hi (neg_neg_idx (P := P) i ▸ hs.isSymmetricSet _ hn)

/-- XXI.7.1.2: if `α`, `β` and `α + β` are roots, all three are in `s`, or none of them. -/
theorem IsSplitting.mem_iff {s : Set ι} (hs : IsSplitting P s) {i j k : ι} (hk : P.root k = P.root i + P.root j) : (i ∈ s ↔ k ∈ s) ∧ (j ∈ s ↔ k ∈ s) := by
  have key {s : Set ι} (hs : IsSplitting P s) {i j k : ι} (hk : P.root k = P.root i + P.root j) (hi : i ∈ s) (hks : k ∈ s) : j ∈ s :=
    hs.isClosedSet hks (hs.isSymmetricSet i hi) (by rw [hk, root_neg]; abel)
  have key₂ {s : Set ι} (hs : IsSplitting P s) {i j k : ι} (hk : P.root k = P.root i + P.root j) (hks : k ∈ s) : i ∈ s ∧ j ∈ s := by
    by_cases hi : i ∈ s
    · exact ⟨hi, key hs hk hi hks⟩
    · by_cases hj : j ∈ s
      · exact absurd (key hs (by rw [hk, add_comm]) hj hks) hi
      · exact absurd hks (hs.isClosedSet_compl hi hj hk)
  by_cases hks : k ∈ s
  · have h := key₂ hs hk hks
    exact ⟨iff_of_true h.1 hks, iff_of_true h.2 hks⟩
  · have h := key₂ hs.compl hk hks
    exact ⟨iff_of_false h.1 hks, iff_of_false h.2 hks⟩

variable [Finite ι]

/-- The roots in `s` are orthogonal to the roots which are not in `s` (XXI.7.1.1 (i) for simple roots). -/
theorem IsSplitting.pairing_eq_zero {s : Set ι} (hs : IsSplitting P s) {i j : ι} (hi : i ∈ s) (hj : j ∉ s) : P.pairing i j = 0 := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  rcases lt_trichotomy (P.pairing i j) 0 with h | h | h
  · exfalso
    obtain ⟨k, hk⟩ := add_mem_of_pairing_neg i j h fun e ↦ hj (by
      have : j = P.reflectionPerm i i := P.root.injective (by rw [root_neg, e, neg_neg])
      exact this ▸ hs.isSymmetricSet i hi)
    have := hs.mem_iff hk
    exact hj (this.2.mpr (this.1.mp hi))
  · exact h
  · exfalso
    obtain ⟨k, hk⟩ := sub_mem_of_pairing_pos i j h hij
    have := hs.mem_iff (i := k) (j := j) (k := i) (by rw [hk, sub_add_cancel])
    exact hj (this.2.mpr hi)

/-- XXI.7.1.1 (i): if `s` and its complement are closed and symmetric, then `s = R_Δ'` for `Δ' = Δ ∩ s`. -/
theorem IsSplitting.rootsOf_inter_eq {s : Set ι} (hs : IsSplitting P s) (b : P.Base) : rootsOf P (b.support ∩ s) = s := by
  have hsub {s : Set ι} (hs : IsSplitting P s) : s ⊆ rootsOf P (b.support ∩ s) := by
    have hpos : ∀ k, b.IsPos k → k ∈ s → k ∈ rootsOf P (b.support ∩ s) := by
      intro k hk
      refine hk.induction_on_add (p := fun k ↦ k ∈ s → k ∈ rootsOf P (b.support ∩ s)) (fun j hj hjs ↦ subset_rootsOf _ ⟨hj, hjs⟩)
        fun i j k hk ih hj hks ↦ ?_
      have h := hs.mem_iff hk
      change P.root k ∈ Submodule.span ℤ (P.root '' (b.support ∩ s))
      rw [hk]
      exact add_mem (ih (h.1.mpr hks)) (subset_rootsOf _ ⟨hj, h.2.mpr hks⟩)
    intro i hi
    rcases (isPositiveSystem_positive b).mem_or_neg_mem i with h | h
    · exact hpos i h hi
    · have := isSymmetricSet_rootsOf _ _ (hpos _ h (hs.isSymmetricSet i hi))
      rwa [neg_neg_idx] at this
  refine Subset.antisymm (fun i hi ↦ ?_) (hsub hs)
  by_contra his
  -- all coefficients are zero
  have hi' := hsub hs.compl his
  refine P.ne_zero i ?_
  rw [root_eq_sum_coeff b i]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j.1 ∈ s
  · rw [(root_mem_span_iff b inter_subset_left i).mp hi' j fun h ↦ h.2 hj, zero_smul]
  · rw [(root_mem_span_iff b inter_subset_left i).mp hi j fun h ↦ hj h.2, zero_smul]

/-- XXI.7.1.1 (ii): if `Δ` is the disjoint union of two orthogonal sets `Δ'` and `Δ''`, then `R` is the disjoint union of `R_Δ'` and `R_Δ''`, and both are
closed and symmetric. -/
theorem isSplitting_rootsOf [P.IsReduced] (b : P.Base) {s t : Set ι} (hst : s ∪ t = b.support) (hd : Disjoint s t)
    (ho : ∀ i ∈ s, ∀ j ∈ t, P.pairing i j = 0 ∧ P.pairing j i = 0) : (rootsOf P s)ᶜ = rootsOf P t ∧ IsSplitting P (rootsOf P s) := by
  have hs : s ⊆ b.support := hst ▸ subset_union_left
  have ht : t ⊆ b.support := hst ▸ subset_union_right
  have hfix {s : Set ι} {j : ι} (h : ∀ i ∈ s, P.pairing i j = 0) {i : ι} (hi : i ∈ rootsOf P s) : P.reflectionPerm j i = i := by
    have h0 : ∀ x ∈ Submodule.span ℤ (P.root '' s), P.toLinearMap x (P.coroot j) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact h i hi
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    refine P.root.injective ?_
    rw [P.root_reflectionPerm, P.reflection_apply_root, show P.pairing i j = 0 from h0 _ hi, zero_smul, sub_zero]
  have hcover (i : ι) : i ∈ rootsOf P s ∨ i ∈ rootsOf P t := by
    refine b.induction_reflect i (p := fun i ↦ i ∈ rootsOf P s ∨ i ∈ rootsOf P t) (fun i ↦ Or.imp (isSymmetricSet_rootsOf s i) (isSymmetricSet_rootsOf t i))
      (fun i hi ↦ ?_) fun i j hi hj ↦ ?_
    · have : i ∈ s ∪ t := hst ▸ hi
      exact this.imp (fun h ↦ subset_rootsOf s h) fun h ↦ subset_rootsOf t h
    · have hj' : j ∈ s ∪ t := hst ▸ hj
      rcases hj' with hjs | hjt <;> rcases hi with hi | hi
      · exact .inl ((mem_rootsOf_reflectionPerm hjs i).mpr hi)
      · refine .inr ?_
        rw [hfix (fun i hi ↦ (ho j hjs i hi).2) hi]
        exact hi
      · refine .inl ?_
        rw [hfix (fun i hi ↦ (ho i hi j hjt).1) hi]
        exact hi
      · exact .inr ((mem_rootsOf_reflectionPerm hjt i).mpr hi)
  have hdisj (i : ι) (h₁ : i ∈ rootsOf P s) (h₂ : i ∈ rootsOf P t) : False := by
    refine P.ne_zero i ?_
    rw [root_eq_sum_coeff b i]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 ∈ s
    · rw [(root_mem_span_iff b ht i).mp h₂ j (Set.disjoint_left.mp hd hj), zero_smul]
    · rw [(root_mem_span_iff b hs i).mp h₁ j hj, zero_smul]
  have hcompl : (rootsOf P s)ᶜ = rootsOf P t := by
    ext i
    exact ⟨fun h ↦ (hcover i).resolve_left h, fun h h' ↦ hdisj i h' h⟩
  exact ⟨hcompl, isClosedSet_rootsOf s, by rw [hcompl]; exact isClosedSet_rootsOf t, isSymmetricSet_rootsOf s⟩

end Splitting

section Irreducible

variable (P) in
/-- XXI.7.1.3 (i): there is no nontrivial partition of the roots into two closed symmetric sets. An irreducible root datum (7.1.4) has this property and at
least one root. -/
def IsIrreducibleDatum : Prop := ∀ s : Set ι, IsSplitting P s → s = ∅ ∨ s = univ

variable (P) in
/-- XXI.7.1.5: the set of the roots which are joined to a root by a sequence of roots such that any two successive roots are not orthogonal. -/
def component (i : ι) : Set ι := {j | Relation.ReflTransGen (fun a c ↦ P.pairing a c ≠ 0) i j}

variable [Finite ι]

lemma pairing_ne_zero_symm {i j : ι} (h : P.pairing i j ≠ 0) : P.pairing j i ≠ 0 := by
  have := Fintype.ofFinite ι
  intro h0
  have e := ell_mul_pairing (P := P) i j
  rw [h0, mul_zero, zero_eq_mul] at e
  exact e.elim (ell_root_pos P j).ne' h

/-- If `α + β` is a root, it is not orthogonal to both `α` and `β`. -/
lemma not_orthogonal_add {i j k : ι} (hk : P.root k = P.root i + P.root j) : P.pairing k i ≠ 0 ∨ P.pairing k j ≠ 0 := by
  by_contra! h
  have := Fintype.ofFinite ι
  have h₁ := ell_mul_toLinearMap (P := P) i (P.root k)
  have h₂ := ell_mul_toLinearMap (P := P) j (P.root k)
  rw [show P.toLinearMap (P.root k) (P.coroot i) = 0 from h.1, mul_zero] at h₁
  rw [show P.toLinearMap (P.root k) (P.coroot j) = 0 from h.2, mul_zero] at h₂
  have h₃ := ell_root_pos P k
  conv at h₃ =>
    rhs
    arg 1
    rw [hk]
  rw [map_add, LinearMap.add_apply] at h₃
  omega

omit [Finite ι] in
lemma mem_component_self (i : ι) : i ∈ component P i := Relation.ReflTransGen.refl

omit [Finite ι] in
lemma mem_component_of_pairing {i j k : ι} (hj : j ∈ component P i) (h : P.pairing j k ≠ 0) : k ∈ component P i := hj.tail h

/-- XXI.7.1.5: the component of a root and its complement are closed and symmetric. -/
theorem isSplitting_component (i : ι) : IsSplitting P (component P i) where
  isClosedSet a c k ha hc hk := by
    rcases not_orthogonal_add hk with h | h
    · exact mem_component_of_pairing ha (pairing_ne_zero_symm h)
    · exact mem_component_of_pairing hc (pairing_ne_zero_symm h)
  isClosedSet_compl a c k ha hc hk hks := by
    rcases not_orthogonal_add hk with h | h
    · exact ha (mem_component_of_pairing hks h)
    · exact hc (mem_component_of_pairing hks h)
  isSymmetricSet a ha := by
    refine mem_component_of_pairing ha ?_
    rw [P.pairing_reflectionPerm_self_right, P.pairing_same]
    norm_num

/-- XXI.7.1.5, uniqueness: a closed symmetric set of roots with a closed complement is a union of components. -/
theorem IsSplitting.component_subset {s : Set ι} (hs : IsSplitting P s) {i : ι} (hi : i ∈ s) : component P i ⊆ s := by
  intro j hj
  induction hj with
  | refl => exact hi
  | tail _ h ih => exact by_contra fun hn ↦ h (hs.pairing_eq_zero ih hn)

/-- XXI.7.1.5: the component of a root is an irreducible root datum. -/
theorem isIrreducibleDatum_component (i : ι) : IsIrreducibleDatum (subDatum (component P i)
    (stable_of_isClosedSet (isSplitting_component i).isClosedSet (isSplitting_component i).isSymmetricSet)) := by
  intro s hs
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hne
  -- every element of the component is joined to `j` inside the component
  have key : ∀ k, (hk : k ∈ component P i) → (j ∈ s ↔ (⟨k, hk⟩ : component P i) ∈ s) := by
    have hbase : ∀ k, Relation.ReflTransGen (fun a c ↦ P.pairing a c ≠ 0) i k →
        ∀ hk : k ∈ component P i, ((⟨i, mem_component_self i⟩ : component P i) ∈ s ↔ (⟨k, hk⟩ : component P i) ∈ s) := by
      intro k hk
      induction hk with
      | refl => exact fun _ ↦ Iff.rfl
      | @tail a c ha h ih =>
        intro hc
        refine (ih ha).trans ?_
        by_contra hne
        rw [not_iff] at hne
        by_cases has : (⟨a, ha⟩ : component P i) ∈ s
        · exact h (hs.pairing_eq_zero has fun h' ↦ (hne.mpr h') has)
        · exact h (hs.compl.pairing_eq_zero has (not_not.mpr (hne.mp has)))
    intro k hk
    exact (hbase j.1 j.2 j.2).symm.trans (hbase k hk hk)
  exact eq_univ_of_forall fun k ↦ (key k.1 k.2).mp hj

omit [Finite ι] in
/-- A subgroup of `Γ₀(R)` that is stable under the reflections: a root is orthogonal to it, or a multiple of the root is in it. -/
lemma toLinearMap_eq_zero_of_stable {H : Submodule ℤ M} (hH : ∀ i, ∀ x ∈ H, P.reflection i x ∈ H) {i : ι} (hi : ¬ ∃ n : ℤ, n ≠ 0 ∧ n • P.root i ∈ H)
    {x : M} (hx : x ∈ H) : P.toLinearMap x (P.coroot i) = 0 := by
  by_contra h0
  refine hi ⟨P.toLinearMap x (P.coroot i), h0, ?_⟩
  have := sub_mem hx (hH i x hx)
  rwa [P.reflection_apply, sub_sub_cancel] at this

/-- XXI.7.1.3: the equivalent conditions for an irreducible root datum, for a system of simple roots `Δ`:
(i) there is no nontrivial partition of the roots into two closed symmetric sets;
(ii) there is no partition of `Δ` into two nonempty orthogonal sets;
(iii) the representation of the Weyl group in `V(R) = Γ₀(R) ⊗ ℚ` is irreducible, in the form: every subgroup of `Γ₀(R)` that is stable under the
reflections is zero, or contains a multiple `n Γ₀(R)`, for an `n ≠ 0`;
(iv) any two roots are joined by a sequence of roots such that successive roots are not orthogonal.
Condition (iii) says that a subspace of `V(R)` that is stable under the Weyl group is `0` or `V(R)`. -/
theorem isIrreducible_tfae [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] (b : P.Base) : [IsIrreducibleDatum P,
    ∀ s t : Set ι, s ∪ t = b.support → Disjoint s t → (∀ i ∈ s, ∀ j ∈ t, P.pairing i j = 0) → s = ∅ ∨ t = ∅,
    ∀ H : Submodule ℤ M, H ≤ P.rootSpan ℤ → (∀ i, ∀ x ∈ H, P.reflection i x ∈ H) → H = ⊥ ∨ ∃ n : ℤ, n ≠ 0 ∧ ∀ x ∈ P.rootSpan ℤ, n • x ∈ H,
    ∀ i j, j ∈ component P i].TFAE := by
  have := Fintype.ofFinite ι
  tfae_have 1 → 2 := by
    intro h s t hst hd ho
    obtain ⟨hc, hs⟩ := isSplitting_rootsOf b hst hd fun i hi j hj ↦ ⟨ho i hi j hj, P.pairing_eq_zero_iff.mp (ho i hi j hj)⟩
    rcases h _ hs with h | h
    · exact .inl (subset_empty_iff.mp (h ▸ subset_rootsOf s))
    · rw [h, compl_univ] at hc
      exact .inr (subset_empty_iff.mp (hc ▸ subset_rootsOf t))
  tfae_have 2 → 1 := by
    intro h s hs
    have hu : (↑b.support ∩ s) ∪ (↑b.support ∩ sᶜ) = (b.support : Set ι) := inter_union_compl _ _
    have hd : Disjoint (↑b.support ∩ s) (↑b.support ∩ sᶜ) := disjoint_compl_right.mono inter_subset_right inter_subset_right
    rcases h _ _ hu hd fun i hi j hj ↦ hs.pairing_eq_zero hi.2 hj.2 with h | h
    · left
      rw [← hs.rootsOf_inter_eq b, h]
      exact eq_empty_of_forall_notMem fun i hi ↦ P.ne_zero i (by simpa [rootsOf] using hi)
    · right
      rw [← compl_empty_iff, ← hs.compl.rootsOf_inter_eq b, h]
      exact eq_empty_of_forall_notMem fun i hi ↦ P.ne_zero i (by simpa [rootsOf] using hi)
  tfae_have 1 → 4 := by
    intro h i j
    rcases h _ (isSplitting_component i) with h | h
    · exact absurd (mem_component_self (P := P) i) (h ▸ notMem_empty i)
    · rw [h]
      trivial
  tfae_have 4 → 1 := by
    intro h s hs
    rw [or_iff_not_imp_left]
    intro hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
    exact eq_univ_of_forall fun j ↦ hs.component_subset hi (h i j)
  tfae_have 3 → 1 := by
    intro h s hs
    let H : Submodule ℤ M := Submodule.span ℤ (P.root '' s)
    have horth {j : ι} (hj : j ∉ s) : ∀ x ∈ H, P.toLinearMap x (P.coroot j) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact hs.pairing_eq_zero hi hj
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    have hstab (j : ι) (x : M) (hx : x ∈ H) : P.reflection j x ∈ H := by
      rw [P.reflection_apply]
      by_cases hj : j ∈ s
      · exact sub_mem hx (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩))
      · rw [show P.coroot' j x = 0 from horth hj x hx, zero_smul, sub_zero]
        exact hx
    rcases h H (Submodule.span_mono (image_subset_range _ _)) hstab with h | ⟨n, hn, h⟩
    · left
      refine eq_empty_of_forall_notMem fun i hi ↦ P.ne_zero i ?_
      have : P.root i ∈ H := Submodule.subset_span ⟨i, hi, rfl⟩
      rwa [h, Submodule.mem_bot] at this
    · right
      refine eq_univ_of_forall fun j ↦ by_contra fun hj ↦ ?_
      have e := horth hj _ (h (P.root j) (Submodule.subset_span ⟨j, rfl⟩))
      rw [map_smul, LinearMap.smul_apply, P.root_coroot_two, smul_eq_mul] at e
      omega
  tfae_have 1 → 3 := by
    intro h H hle hH
    let s : Set ι := {i | ∃ n : ℤ, n ≠ 0 ∧ n • P.root i ∈ H}
    have hs : IsSplitting P s := by
      refine ⟨?_, ?_, ?_⟩
      · rintro i j k ⟨n, hn, hni⟩ ⟨m, hm, hmj⟩ hk
        refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
        rw [hk, smul_add, mul_comm n m, mul_smul, mul_comm m n, mul_smul]
        exact add_mem (Submodule.smul_mem _ _ hni) (Submodule.smul_mem _ _ hmj)
      · rintro i j k hi hj hk ⟨n, hn, hnk⟩
        have e₁ := toLinearMap_eq_zero_of_stable hH hi hnk
        have e₂ := toLinearMap_eq_zero_of_stable hH hj hnk
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at e₁ e₂
        rcases not_orthogonal_add hk with h' | h'
        · exact h' ((mul_eq_zero.mp e₁).resolve_left hn)
        · exact h' ((mul_eq_zero.mp e₂).resolve_left hn)
      · rintro i ⟨n, hn, hni⟩
        refine ⟨n, hn, ?_⟩
        rw [root_neg, smul_neg]
        exact neg_mem hni
    rcases h s hs with h | h
    · left
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hne ↦ ?_
      have hpos := rootForm_pos (hle hx) hne
      rw [P.rootForm_apply_apply] at hpos
      refine hpos.ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
      have : P.coroot' i x = 0 := toLinearMap_eq_zero_of_stable hH (i := i) (fun hi ↦ notMem_empty i (h ▸ hi)) hx
      rw [this, mul_zero]
    · right
      have hall (i : ι) : ∃ n : ℤ, n ≠ 0 ∧ n • P.root i ∈ H := by
        have : i ∈ s := h ▸ mem_univ i
        exact this
      choose n hn hnH using hall
      refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i, fun x hx ↦ ?_⟩
      induction hx using Submodule.span_induction with
      | mem x hx =>
        classical
        obtain ⟨i, rfl⟩ := hx
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
        exact Submodule.smul_mem _ _ (hnH i)
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  tfae_finish

end Irreducible

section Lengths

variable [Finite ι]

/-- XXI.2.3.2, for a reduced root datum: two roots of the same length which are not orthogonal are conjugate under the Weyl group. -/
theorem exists_weylGroup_of_pairing_ne_zero [Fintype ι] [P.IsReduced] [Module.Free ℤ M] {i j : ι} (h : P.pairing i j ≠ 0)
    (hl : P.RootForm (P.root i) (P.root i) = P.RootForm (P.root j) (P.root j)) : ∃ w ∈ P.weylGroup, w.indexEquiv i = j := by
  have e := ell_mul_pairing (P := P) i j
  rw [hl] at e
  have e' : P.pairing j i = P.pairing i j := mul_left_cancel₀ (ell_root_pos P j).ne' e
  by_cases hlin : LinearIndependent ℤ ![P.root i, P.root j]
  · have h4 : P.pairing i j * P.pairing j i < 4 := by
      obtain ⟨-, h4⟩ := pairing_mul_pairing_mem (P := P) i j
      refine lt_of_le_of_ne h4 fun h4 ↦ ?_
      exact P.coxeterWeight_eq_four_iff_not_linearIndependent.mp h4 hlin
    have hcases : P.pairing i j = 1 ∨ P.pairing i j = -1 := by
      rw [e'] at h4
      have h1 : P.pairing i j < 2 := by nlinarith
      have h2 : -2 < P.pairing i j := by nlinarith
      omega
    rcases hcases with h1 | h1
    · refine ⟨RootPairing.Equiv.reflection P j * (RootPairing.Equiv.reflection P i * RootPairing.Equiv.reflection P j),
        mul_mem (P.reflection_mem_weylGroup j) (mul_mem (P.reflection_mem_weylGroup i) (P.reflection_mem_weylGroup j)), P.root.injective ?_⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, mul_smul, mul_smul, RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.Equiv.reflection_smul, P.reflection_apply_root, h1, map_sub, P.reflection_apply_self, map_smul, P.reflection_apply_root, e', h1]
      rw [one_smul, one_smul, show -P.root i - (P.root j - P.root i) = -P.root j by abel, map_neg, P.reflection_apply_self, neg_neg]
    · refine ⟨RootPairing.Equiv.reflection P i * RootPairing.Equiv.reflection P j,
        mul_mem (P.reflection_mem_weylGroup i) (P.reflection_mem_weylGroup j), P.root.injective ?_⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, mul_smul, RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul,
        P.reflection_apply_root, h1, map_sub, P.reflection_apply_self, map_smul, P.reflection_apply_root, e', h1]
      module
  · rcases RootPairing.IsReduced.eq_or_eq_neg i j hlin with h | h
    · exact ⟨1, one_mem _, P.root.injective h⟩
    · refine ⟨RootPairing.Equiv.reflection P j, P.reflection_mem_weylGroup j, P.root.injective ?_⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.reflection_smul, h, map_neg, P.reflection_apply_self, neg_neg]

omit [Finite ι] in
lemma ell_indexEquiv [Fintype ι] {w : P.Aut} (hw : w ∈ P.weylGroup) (i : ι) :
    P.RootForm (P.root (w.indexEquiv i)) (P.root (w.indexEquiv i)) = P.RootForm (P.root i) (P.root i) := by
  rw [RootPairing.Equiv.root_indexEquiv_eq_smul]
  exact rootForm_smul P ⟨w, hw⟩ (P.root i) (P.root i)

variable [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] (hP : IsIrreducibleDatum P)

include hP

/-- In an irreducible root datum, for any two roots `α`, `β`, some conjugate of `β` is not orthogonal to `α`. -/
lemma exists_pairing_ne_zero (i j : ι) : ∃ w ∈ P.weylGroup, P.pairing (w.indexEquiv j) i ≠ 0 := by
  by_contra! hall
  have := Fintype.ofFinite ι
  obtain ⟨b⟩ := nonempty_base (P := P)
  let H : Submodule ℤ M := Submodule.span ℤ {x | ∃ w ∈ P.weylGroup, x = w • P.root j}
  have hle : H ≤ P.rootSpan ℤ := by
    rw [Submodule.span_le]
    rintro _ ⟨w, -, rfl⟩
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hstab (k : ι) (x : M) (hx : x ∈ H) : P.reflection k x ∈ H := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact Submodule.subset_span ⟨RootPairing.Equiv.reflection P k * w, mul_mem (P.reflection_mem_weylGroup k) hw, by
        rw [mul_smul, RootPairing.Equiv.reflection_smul]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hzero : ∀ x ∈ H, P.toLinearMap x (P.coroot i) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rw [← RootPairing.Equiv.root_indexEquiv_eq_smul]
      exact hall w hw
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have h3 : ∀ H : Submodule ℤ M, H ≤ P.rootSpan ℤ → (∀ i, ∀ x ∈ H, P.reflection i x ∈ H) → H = ⊥ ∨ ∃ n : ℤ, n ≠ 0 ∧ ∀ x ∈ P.rootSpan ℤ, n • x ∈ H :=
    ((isIrreducible_tfae b).out 1 3).mp hP
  rcases h3 H hle hstab with h | ⟨n, hn, h⟩
  · have : P.root j ∈ H := Submodule.subset_span ⟨1, one_mem _, (one_smul _ _).symm⟩
    rw [h, Submodule.mem_bot] at this
    exact P.ne_zero j this
  · have e := hzero _ (h (P.root i) (Submodule.subset_span ⟨i, rfl⟩))
    rw [map_smul, LinearMap.smul_apply, P.root_coroot_two, smul_eq_mul] at e
    omega

/-- XXI.7.2.2: in an irreducible root datum, the Weyl group acts transitively on the roots of the same length. -/
theorem exists_weylGroup_of_ell_eq [Fintype ι] {i j : ι} (hl : P.RootForm (P.root i) (P.root i) = P.RootForm (P.root j) (P.root j)) :
    ∃ w ∈ P.weylGroup, w.indexEquiv i = j := by
  obtain ⟨w, hw, h⟩ := exists_pairing_ne_zero hP j i
  obtain ⟨w', hw', h'⟩ := exists_weylGroup_of_pairing_ne_zero h (by rw [ell_indexEquiv hw, hl])
  exact ⟨w' * w, mul_mem hw' hw, h'⟩

/-- XXI.7.2.3: in an irreducible reduced root datum, the quotient of the lengths of two roots is `1`, `2`, `3`, `1/2` or `1/3`. -/
theorem ell_cases [Fintype ι] (i j : ι) : P.RootForm (P.root i) (P.root i) = P.RootForm (P.root j) (P.root j) ∨
    P.RootForm (P.root i) (P.root i) = 2 * P.RootForm (P.root j) (P.root j) ∨ P.RootForm (P.root i) (P.root i) = 3 * P.RootForm (P.root j) (P.root j) ∨
    P.RootForm (P.root j) (P.root j) = 2 * P.RootForm (P.root i) (P.root i) ∨ P.RootForm (P.root j) (P.root j) = 3 * P.RootForm (P.root i) (P.root i) := by
  obtain ⟨w, hw, h⟩ := exists_pairing_ne_zero hP i j
  rw [← ell_indexEquiv hw j]
  generalize w.indexEquiv j = j at h ⊢
  have e := ell_mul_pairing (P := P) j i
  by_cases hlin : LinearIndependent ℤ ![P.root j, P.root i]
  · obtain ⟨h1, h3⟩ := pairing_mul_pairing_mem' (P := P) j i hlin h
    have hpos := ell_root_pos P i
    have hpos' := ell_root_pos P j
    generalize P.RootForm (P.root i) (P.root i) = x at *
    generalize P.RootForm (P.root j) (P.root j) = y at *
    generalize P.pairing j i = m at *
    generalize P.pairing i j = n at *
    have hm : -3 ≤ m ∧ m ≤ 3 := by
      have h₁ := Int.le_of_dvd (by omega) (Dvd.intro n rfl : m ∣ m * n)
      have h₂ := Int.le_of_dvd (by omega) ((neg_dvd).mpr (Dvd.intro n rfl : m ∣ m * n))
      constructor <;> omega
    have hn : -3 ≤ n ∧ n ≤ 3 := by
      have h₁ := Int.le_of_dvd (by omega) (Dvd.intro_left m rfl : n ∣ m * n)
      have h₂ := Int.le_of_dvd (by omega) ((neg_dvd).mpr (Dvd.intro_left m rfl : n ∣ m * n))
      constructor <;> omega
    obtain ⟨hm₁, hm₂⟩ := hm
    obtain ⟨hn₁, hn₂⟩ := hn
    interval_cases m <;> interval_cases n <;> omega
  · rcases RootPairing.IsReduced.eq_or_eq_neg j i hlin with h | h
    · exact .inl (by rw [h])
    · exact .inl (by rw [h, map_neg, map_neg, LinearMap.neg_apply, neg_neg])

/-- XXI.7.2.3: in an irreducible reduced root datum, there are at most two lengths, and their quotient is `1`, `2` or `3`: if `α₀` has the smallest length,
the lengths are `ℓ(α₀)` and `c ℓ(α₀)`, with `c = 1`, `2` or `3`. -/
theorem exists_ell_cases [Fintype ι] {i₀ : ι} (h₀ : ∀ i, P.RootForm (P.root i₀) (P.root i₀) ≤ P.RootForm (P.root i) (P.root i)) :
    ∃ c : ℤ, (c = 1 ∨ c = 2 ∨ c = 3) ∧ ∀ i, P.RootForm (P.root i) (P.root i) = P.RootForm (P.root i₀) (P.root i₀) ∨
      P.RootForm (P.root i) (P.root i) = c * P.RootForm (P.root i₀) (P.root i₀) := by
  have hpos := ell_root_pos P i₀
  have hcase (i : ι) : P.RootForm (P.root i) (P.root i) = P.RootForm (P.root i₀) (P.root i₀) ∨
      P.RootForm (P.root i) (P.root i) = 2 * P.RootForm (P.root i₀) (P.root i₀) ∨
      P.RootForm (P.root i) (P.root i) = 3 * P.RootForm (P.root i₀) (P.root i₀) := by
    have h := h₀ i
    rcases ell_cases hP i i₀ with e | e | e | e | e <;> omega
  by_cases h2 : ∃ j, P.RootForm (P.root j) (P.root j) = 2 * P.RootForm (P.root i₀) (P.root i₀)
  · obtain ⟨j, hj⟩ := h2
    refine ⟨2, .inr (.inl rfl), fun i ↦ ?_⟩
    rcases hcase i with e | e | e
    · exact .inl e
    · exact .inr e
    · exfalso
      rcases ell_cases hP i j with h | h | h | h | h <;> omega
  · push Not at h2
    refine ⟨3, .inr (.inr rfl), fun i ↦ ?_⟩
    rcases hcase i with e | e | e
    · exact .inl e
    · exact absurd e (h2 i)
    · exact .inr e

/-- A property of pairs of roots that is an equivalence relation holds for all pairs, if it holds for pairs that are not orthogonal. -/
lemma forall_of_pairing_ne_zero {r : ι → ι → Prop} (hrefl : ∀ i, r i i) (htrans : ∀ i j k, r i j → r j k → r i k)
    (h : ∀ i j, P.pairing i j ≠ 0 → r i j) (i j : ι) : r i j := by
  obtain ⟨b⟩ := nonempty_base (P := P)
  have h4 : ∀ i j, j ∈ component P i := ((isIrreducible_tfae b).out 1 4).mp hP
  have hij : Relation.ReflTransGen (fun a c ↦ P.pairing a c ≠ 0) i j := h4 i j
  induction hij with
  | refl => exact hrefl i
  | tail _ h' ih => exact htrans _ _ _ ih (h _ _ h')

/-- XXI.7.2.5: in an irreducible root datum, the product `ℓ(α) ℓ(α^*)` is constant. -/
theorem ell_mul_ell_dual_eq [Fintype ι] (i j : ι) : P.RootForm (P.root i) (P.root i) * P.flip.RootForm (P.coroot i) (P.coroot i) =
    P.RootForm (P.root j) (P.root j) * P.flip.RootForm (P.coroot j) (P.coroot j) :=
  forall_of_pairing_ne_zero hP (r := fun i j ↦ P.RootForm (P.root i) (P.root i) * P.flip.RootForm (P.coroot i) (P.coroot i) =
    P.RootForm (P.root j) (P.root j) * P.flip.RootForm (P.coroot j) (P.coroot j)) (fun _ ↦ rfl) (fun _ _ _ ↦ Eq.trans)
    (fun i j h ↦ ell_mul_ell_dual i j h) i j

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] hP [P.IsReduced] in
/-- XXI.7.2.7, existence: let `ℓ₀` be a common divisor of the numbers `ℓ(α)` (for an irreducible root datum, the smallest one, by 7.2.3). There is a
homomorphism `u` from `Γ₀(R)` to `M^*` with `u(α) = long(α) α^*`, where `long(α) = ℓ(α) / ℓ₀`. -/
theorem exists_longHom [Fintype ι] (b : P.Base) [Module.IsTorsionFree ℤ M'] {l₀ : ℤ} (h₀ : l₀ ≠ 0)
    (hdvd : ∀ i, l₀ ∣ P.RootForm (P.root i) (P.root i)) :
    ∃! u : P.rootSpan ℤ →+ M', ∀ i, u (P.rootSpanMem ℤ i) = (P.RootForm (P.root i) (P.root i) / l₀) • P.coroot i := by
  have key (i : ι) : l₀ • (P.RootForm (P.root i) (P.root i) / l₀) • P.coroot i = 2 • p P (P.root i) := by
    rw [smul_smul, Int.mul_ediv_cancel' (hdvd i), ell_smul_coroot]
  have hinj {x y : M'} (h : l₀ • x = l₀ • y) : x = y := smul_right_injective M' h₀ h
  refine existsUnique_addMonoidHom b (fun i ↦ (P.RootForm (P.root i) (P.root i) / l₀) • P.coroot i) (fun i ↦ hinj ?_) fun i j k hk ↦ hinj ?_
  · rw [key, smul_neg, key, root_neg, map_neg, smul_neg]
  · rw [key, smul_add, key, key, hk, map_add, smul_add]

end Lengths

section PMorphisms

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootDatum ι₂ M₂ N₂} [Fintype ι] [Fintype ι₂]
  [Q.IsReduced] [Module.Free ℤ M₂] [Module.Finite ℤ M₂] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]

/-- XXI.7.5.1: let `f` be a `p`-morphism to an irreducible root datum. The quotient of `q(α)² long(α)` by `long(u(α))` is the same number for all roots
`α`. It is written here without denominators, with `ℓ` in place of `long`. -/
theorem PMorphism.q_sq_mul_ell {p : ℕ} (f : PMorphism P Q p) (hQ : IsIrreducibleDatum Q) (i j : ι₂) :
    (f.q i : ℤ) ^ 2 * Q.RootForm (Q.root i) (Q.root i) * P.RootForm (P.root (f.indexEquiv j)) (P.root (f.indexEquiv j)) =
      (f.q j : ℤ) ^ 2 * Q.RootForm (Q.root j) (Q.root j) * P.RootForm (P.root (f.indexEquiv i)) (P.root (f.indexEquiv i)) := by
  have hpos (i : ι₂) : 0 < P.RootForm (P.root (f.indexEquiv i)) (P.root (f.indexEquiv i)) := ell_root_pos P _
  refine forall_of_pairing_ne_zero hQ (r := fun i j ↦
    (f.q i : ℤ) ^ 2 * Q.RootForm (Q.root i) (Q.root i) * P.RootForm (P.root (f.indexEquiv j)) (P.root (f.indexEquiv j)) =
      (f.q j : ℤ) ^ 2 * Q.RootForm (Q.root j) (Q.root j) * P.RootForm (P.root (f.indexEquiv i)) (P.root (f.indexEquiv i)))
    (fun _ ↦ rfl) (fun i j k h₁ h₂ ↦ ?_) (fun i j h ↦ ?_) i j
  · refine mul_left_cancel₀ (hpos j).ne' ?_
    linear_combination P.RootForm (P.root (f.indexEquiv k)) (P.root (f.indexEquiv k)) * h₁ +
      P.RootForm (P.root (f.indexEquiv i)) (P.root (f.indexEquiv i)) * h₂
  · have e₁ := ell_mul_pairing (P := Q) i j
    have e₂ := ell_mul_pairing (P := P) (f.indexEquiv i) (f.indexEquiv j)
    have e₃ := f.q_mul_pairing i j
    have e₄ := f.q_mul_pairing j i
    refine mul_right_cancel₀ h ?_
    generalize Q.RootForm (Q.root i) (Q.root i) = a at *
    generalize Q.RootForm (Q.root j) (Q.root j) = c at *
    generalize P.RootForm (P.root (f.indexEquiv i)) (P.root (f.indexEquiv i)) = a' at *
    generalize P.RootForm (P.root (f.indexEquiv j)) (P.root (f.indexEquiv j)) = c' at *
    generalize Q.pairing i j = x at *
    generalize Q.pairing j i = y at *
    generalize P.pairing (f.indexEquiv i) (f.indexEquiv j) = x' at *
    generalize P.pairing (f.indexEquiv j) (f.indexEquiv i) = y' at *
    generalize (f.q i : ℤ) = m at *
    generalize (f.q j : ℤ) = n at *
    linear_combination a * (-c' * m * e₄ - m * n * e₂ + a' * n * e₃) + a' * n ^ 2 * e₁

end PMorphisms

end SGA.SGA3.ExposeXXI
