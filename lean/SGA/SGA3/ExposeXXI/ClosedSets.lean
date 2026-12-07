/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Subsystems

/-!
# SGA 3, Exposé XXI, 3.3.10–3.3.11, 3.4.6–3.4.9, 3.5.5: closed sets of roots, and the subsystems of sets of simple roots

The root datum is finite and reduced. A set of roots is a set of indices.

* `coeff b j i` is the coefficient of the simple root `j` in the root `i`.
* 3.3.10, 3.3.11: `mem_iff_of_positive_subset`, `exists_closed_set_form`.
* 3.4.6, 3.4.7: `rootsOf`, `exists_base_rootsOf`, `closure_reflections_rootsOf`.
* 3.4.9: `smul_mem_positive_diff`.
* 3.5.3: `twoRho_map`. 3.5.5: `existsUnique_addMonoidHom`.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Coefficients

variable (b : P.Base)

/-- The coefficient of the simple root `j` in the decomposition of the root `i`. -/
noncomputable def coeff (j : b.support) (i : ι) : ℤ := b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j

/-- The coefficients are additive. -/
lemma coeff_add (j : b.support) {k i i' : ι} (h : P.root k = P.root i + P.root i') : coeff b j k = coeff b j i + coeff b j i' := by
  have e : P.rootSpanMem ℤ k = P.rootSpanMem ℤ i + P.rootSpanMem ℤ i' := Subtype.ext h
  rw [coeff, e, map_add, Finsupp.add_apply]
  rfl

lemma coeff_neg (j : b.support) (i : ι) : coeff b j (P.reflectionPerm i i) = -coeff b j i := by
  have e : P.rootSpanMem ℤ (P.reflectionPerm i i) = -P.rootSpanMem ℤ i := Subtype.ext (root_neg i)
  rw [coeff, e, map_neg, Finsupp.neg_apply]
  rfl

lemma rootSpanMem_eq (i : b.support) : P.rootSpanMem ℤ i.1 = b.toWeightBasisInt i :=
  Subtype.ext ((RootPairing.Base.coe_toWeightBasisInt_apply b i).symm)

lemma coeff_simple [DecidableEq ι] (j i : b.support) : coeff b j i.1 = if i = j then 1 else 0 := by
  rw [coeff, rootSpanMem_eq, Module.Basis.repr_self, Finsupp.single_apply]

lemma coeff_self (j : b.support) : coeff b j j.1 = 1 := by
  classical rw [coeff_simple, ite_eq_left rfl]

lemma coeff_of_ne {j i : b.support} (h : i ≠ j) : coeff b j i.1 = 0 := by
  classical rw [coeff_simple, ite_eq_right h]

/-- A root is the sum of the simple roots with the coefficients `coeff`. -/
lemma root_eq_sum_coeff (i : ι) : P.root i = ∑ j : b.support, coeff b j i • P.root j.1 := by
  have e := b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ i)
  have e' := congrArg (Submodule.subtype _) e
  rw [map_sum] at e'
  refine e'.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_smul]
  change _ • ((b.toWeightBasisInt j : P.rootSpan ℤ) : M) = _
  rw [RootPairing.Base.coe_toWeightBasisInt_apply]
  rfl

/-- The order of a root is the sum of its coefficients (XXI.3.2.15). -/
lemma height_eq_sum_coeff (i : ι) : b.height i = ∑ j : b.support, coeff b j i := by
  classical
  let f : ι → ℤ := fun j ↦ if h : j ∈ b.support then coeff b ⟨j, h⟩ i else 0
  have hf (j : b.support) : f j.1 = coeff b j i := dite_eq_left j.2
  have e : P.root i = ∑ j ∈ b.support, f j • P.root j := by
    rw [root_eq_sum_coeff b i, ← Finset.sum_coe_sort b.support]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf]
  rw [RootPairing.Base.height_eq_sum e, ← Finset.sum_coe_sort b.support]
  exact Finset.sum_congr rfl fun j _ ↦ hf j

lemma coeff_simple_nonneg (j : b.support) {i : ι} (hi : i ∈ b.support) : 0 ≤ coeff b j i := by
  classical
  rw [coeff_simple b j ⟨i, hi⟩]
  split_ifs <;> norm_num

/-- The coefficients of a positive root are natural numbers. -/
lemma coeff_nonneg [Finite ι] (j : b.support) {i : ι} (hi : i ∈ positive b) : 0 ≤ coeff b j i := by
  refine RootPairing.Base.IsPos.induction_on_add (p := fun i ↦ 0 ≤ coeff b j i) hi (fun i hi ↦ coeff_simple_nonneg b j hi)
    fun i i' k hk hi hi' ↦ ?_
  rw [coeff_add b j hk]
  exact add_nonneg hi (coeff_simple_nonneg b j hi')

/-- A root is a combination of the simple roots in a set if and only if the coefficients of the other simple roots are zero. -/
lemma root_mem_span_iff {s : Set ι} (hs : s ⊆ b.support) (i : ι) :
    P.root i ∈ Submodule.span ℤ (P.root '' s) ↔ ∀ j : b.support, j.1 ∉ s → coeff b j i = 0 := by
  have hmap : Submodule.span ℤ (P.root '' s) =
      (Submodule.span ℤ (b.toWeightBasisInt '' (Subtype.val ⁻¹' s))).map (Submodule.subtype (P.rootSpan ℤ)) := by
    rw [Submodule.map_span, image_image]
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hs hi⟩, hi, RootPairing.Base.coe_toWeightBasisInt_apply b _⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.1, hi, (RootPairing.Base.coe_toWeightBasisInt_apply b _).symm⟩
  have hi : P.root i ∈ Submodule.span ℤ (P.root '' s) ↔
      P.rootSpanMem ℤ i ∈ Submodule.span ℤ (b.toWeightBasisInt '' (Subtype.val ⁻¹' s)) := by
    rw [hmap]
    constructor
    · rintro ⟨x, hx, hx'⟩
      rwa [← show x = P.rootSpanMem ℤ i from Subtype.ext hx']
    · exact fun h ↦ ⟨_, h, rfl⟩
  rw [hi, Module.Basis.mem_span_image]
  constructor
  · intro h j hj
    by_contra hne
    exact hj (h (Finsupp.mem_support_iff.mpr hne))
  · intro h j hj
    by_contra hne
    exact Finsupp.mem_support_iff.mp hj (h j hne)

/-- A root which is a combination of simple roots in `s` is a sum, or minus a sum, of simple roots in `s`. -/
lemma root_mem_closure [Finite ι] {s : Set ι} (hs : s ⊆ b.support) {i : ι} (hi : i ∈ positive b)
    (h : P.root i ∈ Submodule.span ℤ (P.root '' s)) : P.root i ∈ AddSubmonoid.closure (P.root '' s) := by
  rw [root_eq_sum_coeff b i]
  refine AddSubmonoid.sum_mem _ fun j _ ↦ ?_
  by_cases hj : j.1 ∈ s
  · rw [← Int.toNat_of_nonneg (coeff_nonneg b j hi), natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_image_of_mem P.root hj)) _
  · rw [(root_mem_span_iff b hs i).mp h j hj, zero_smul]
    exact zero_mem _

end Coefficients

section Parabolic

variable [Finite ι]

/-- XXI.3.3.10: let `R₊` be the positive roots of a system of simple roots `Δ`, and `t` a closed set of roots which contains `R₊`. Let `Δ'` be the set
of simple roots `α` with `-α` in `t`. Then `t` is the union of `R₊` and of the set of roots which are sums of elements of `-Δ'`. -/
theorem mem_iff_of_positive_subset (b : P.Base) {t : Set ι} (ht : IsClosedSet P t) (hb : positive b ⊆ t) (i : ι) :
    i ∈ t ↔ i ∈ positive b ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' {j | j ∈ b.support ∧ P.reflectionPerm j j ∈ t}) := by
  constructor
  · intro hi
    refine ((isPositiveSystem_positive b).mem_or_neg_mem i).imp id fun hneg ↦ ?_
    have key : ∀ k, b.IsPos k → b.IsPos k ∧ (P.reflectionPerm k k ∈ t →
        P.root k ∈ AddSubmonoid.closure (P.root '' {j | j ∈ b.support ∧ P.reflectionPerm j j ∈ t})) := by
      intro k hk
      refine hk.induction_on_add (p := fun k ↦ b.IsPos k ∧ (P.reflectionPerm k k ∈ t →
        P.root k ∈ AddSubmonoid.closure (P.root '' {j | j ∈ b.support ∧ P.reflectionPerm j j ∈ t})))
        (fun j hj ↦ ⟨RootPairing.Base.isPos_of_mem_support hj, fun hj' ↦ AddSubmonoid.subset_closure ⟨j, ⟨hj, hj'⟩, rfl⟩⟩)
        fun i' j k hk ⟨hipos, ih⟩ hj ↦ ⟨RootPairing.Base.IsPos.add hipos (RootPairing.Base.isPos_of_mem_support hj) hk, fun hk' ↦ ?_⟩
      have hjt : j ∈ t := hb (RootPairing.Base.isPos_of_mem_support hj)
      have hi' : P.reflectionPerm i' i' ∈ t := ht hk' hjt (by rw [root_neg, root_neg, hk]; abel)
      have hj' : P.reflectionPerm j j ∈ t := ht hk' (hb hipos) (by rw [root_neg, root_neg, hk]; abel)
      rw [hk]
      exact add_mem (ih hi') (AddSubmonoid.subset_closure ⟨j, ⟨hj, hj'⟩, rfl⟩)
    have := (key _ hneg).2 (by rwa [neg_neg_idx])
    rwa [root_neg] at this
  · rintro (hi | hi)
    · exact hb hi
    · have h : P.root i ∈ AddSubmonoid.closure (P.root '' t) := by
        have hle : AddSubmonoid.closure (P.root '' {j | j ∈ b.support ∧ P.reflectionPerm j j ∈ t}) ≤
            (AddSubmonoid.closure (P.root '' t)).comap (-AddMonoidHom.id M) := by
          rw [AddSubmonoid.closure_le]
          rintro _ ⟨j, ⟨-, hj⟩, rfl⟩
          exact AddSubmonoid.subset_closure ⟨_, hj, root_neg j⟩
        have := hle hi
        rwa [AddSubmonoid.mem_comap, AddMonoidHom.neg_apply, AddMonoidHom.id_apply, neg_neg] at this
      exact mem_of_mem_closure ht h

variable (P) in
/-- XXI.3.4.6: the set `R_Δ'` of the roots which are integral combinations of the roots in a set. -/
def rootsOf (s : Set ι) : Set ι := {i | P.root i ∈ Submodule.span ℤ (P.root '' s)}

omit [Finite ι] in
lemma subset_rootsOf (s : Set ι) : s ⊆ rootsOf P s := fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩

omit [Finite ι] in
/-- XXI.3.4.7: the set `R_Δ'` is closed. -/
theorem isClosedSet_rootsOf (s : Set ι) : IsClosedSet P (rootsOf P s) := fun i j k hi hj hk ↦ by
  change P.root k ∈ Submodule.span ℤ (P.root '' s)
  rw [hk]
  exact add_mem hi hj

omit [Finite ι] in
/-- XXI.3.4.7: the set `R_Δ'` is symmetric. -/
theorem isSymmetricSet_rootsOf (s : Set ι) : IsSymmetricSet P (rootsOf P s) := fun i hi ↦ by
  change P.root _ ∈ Submodule.span ℤ (P.root '' s)
  rw [root_neg]
  exact neg_mem hi

lemma isStable_rootsOf (s : Set ι) : IsStable P (rootsOf P s) := stable_of_isClosedSet (isClosedSet_rootsOf s) (isSymmetricSet_rootsOf s)

omit [Finite ι] in
/-- XXI.3.4.7: `Δ ∩ R_Δ' = Δ'`. -/
theorem support_inter_rootsOf (b : P.Base) {s : Set ι} (hs : s ⊆ b.support) : ↑b.support ∩ rootsOf P s = s := by
  refine Subset.antisymm (fun i ⟨hi, hi'⟩ ↦ ?_) (subset_inter hs (subset_rootsOf s))
  by_contra h
  have e := (root_mem_span_iff b hs i).mp hi' ⟨i, hi⟩ h
  rw [coeff_self b ⟨i, hi⟩] at e
  exact one_ne_zero e

/-- XXI.3.3.11: let `t` be a closed set of roots with `t ∪ -t = R`. There are a system of simple roots `Δ` and a subset `Δ'` of `Δ` such that `t` is
the union of the positive roots and of `R_Δ'`. Moreover `R_Δ'` is the set of the roots which are sums of elements of `Δ'`, or minus such a sum. The
system `Δ` is an image of a given system of simple roots `b` by the Weyl group. -/
theorem exists_closed_set_form [P.IsReduced] (b : P.Base) {t : Set ι} (ht : IsClosedSet P t) (ht' : ∀ i, i ∈ t ∨ P.reflectionPerm i i ∈ t) :
    ∃ b' : P.Base, ∃ s : Set ι, s ⊆ b'.support ∧ t = positive b' ∪ rootsOf P s ∧ t = rootsOf P s ∪ (positive b' \ rootsOf P s) ∧
      ∀ i, i ∈ rootsOf P s ↔ P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' s) := by
  obtain ⟨w, -, hw⟩ := exists_image_subset b ht ht'
  let b' := b.map w
  let s : Set ι := {j | j ∈ b'.support ∧ P.reflectionPerm j j ∈ t}
  have hs : s ⊆ b'.support := fun j hj ↦ hj.1
  have hform (i : ι) : i ∈ rootsOf P s ↔ P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' s) := by
    have hle : AddSubmonoid.closure (P.root '' s) ≤ (Submodule.span ℤ (P.root '' s)).toAddSubmonoid := by
      rw [AddSubmonoid.closure_le]
      exact Submodule.subset_span
    constructor
    · intro hi
      refine ((isPositiveSystem_positive b').mem_or_neg_mem i).imp (fun h ↦ root_mem_closure b' hs h hi) fun h ↦ ?_
      rw [← root_neg]
      exact root_mem_closure b' hs h (isSymmetricSet_rootsOf s i hi)
    · rintro (h | h)
      · exact hle h
      · change P.root i ∈ Submodule.span ℤ (P.root '' s)
        rw [← neg_neg (P.root i)]
        exact neg_mem (hle h)
  have ht₁ : t = positive b' ∪ rootsOf P s := by
    ext i
    rw [mem_iff_of_positive_subset b' ht hw i]
    constructor
    · exact fun h ↦ h.imp id fun h ↦ (hform i).mpr (.inr h)
    · rintro (h | h)
      · exact .inl h
      · rcases (isPositiveSystem_positive b').mem_or_neg_mem i with hi | hi
        · exact .inl hi
        · refine .inr ?_
          rw [← root_neg]
          exact root_mem_closure b' hs hi (isSymmetricSet_rootsOf s i h)
  exact ⟨b', s, hs, ht₁, by rw [union_sdiff_self, union_comm]; exact ht₁, hform⟩

instance isReduced_subDatum [P.IsReduced] (s : Set ι) (hs : IsStable P s) : (subDatum s hs).IsReduced where
  eq_or_eq_neg i j h := RootPairing.IsReduced.eq_or_eq_neg (P := P) i.1 j.1 (fun hl ↦ h (by
    rw [LinearIndependent.pair_iff] at hl ⊢
    exact hl))

/-- XXI.3.4.7: a subset `Δ'` of a system of simple roots `Δ` is a system of simple roots of `R_Δ'`, and the positive roots are the positive roots of
`Δ` which are in `R_Δ'`. -/
theorem exists_base_rootsOf [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] (b : P.Base) {s : Set ι}
    (hs : s ⊆ b.support) : ∃ b' : (subDatum (rootsOf P s) (isStable_rootsOf s)).Base, Subtype.val '' (b'.support : Set (rootsOf P s)) = s ∧
      positive b' = Subtype.val ⁻¹' positive b := by
  obtain ⟨b', hb'⟩ := exists_base_positive_eq (isPositiveSystem_preimage (isStable_rootsOf s) (isPositiveSystem_positive b))
  refine ⟨b', Subset.antisymm ?_ ?_, hb'⟩
  · rintro _ ⟨i, hi, rfl⟩
    have hipos : i ∈ positive b' := RootPairing.Base.isPos_of_mem_support hi
    have hipos' : i.1 ∈ positive b := by rwa [hb'] at hipos
    by_contra hns
    -- `i` is not simple for `b`
    have hnb : i.1 ∉ b.support := fun h ↦ hns ((support_inter_rootsOf b hs).subset ⟨h, i.2⟩)
    have hnot := mt (mem_support_iff b hipos').mpr hnb
    push Not at hnot
    obtain ⟨k, hk, l, hl, e⟩ := hnot
    have hmem : ∀ k ∈ positive b, ∀ l ∈ positive b, P.root i.1 = P.root k + P.root l → k ∈ rootsOf P s := by
      intro k hk l hl e
      refine (root_mem_span_iff b hs k).mpr fun j hj ↦ ?_
      have e₁ := coeff_add b j e
      rw [(root_mem_span_iff b hs i.1).mp i.2 j hj] at e₁
      have e₂ := coeff_nonneg b j hk
      have e₃ := coeff_nonneg b j hl
      omega
    have hk' := hmem k hk l hl e
    have hl' := hmem l hl k hk (by rw [e, add_comm])
    refine (mem_support_iff b' hipos).mp hi ⟨k, hk'⟩ ?_ ⟨l, hl'⟩ ?_ e
    · rw [hb']; exact hk
    · rw [hb']; exact hl
  · intro i hi
    refine ⟨⟨i, subset_rootsOf s hi⟩, ?_, rfl⟩
    have hipos : i ∈ positive b := RootPairing.Base.isPos_of_mem_support (hs hi)
    have hipos' : (⟨i, subset_rootsOf s hi⟩ : rootsOf P s) ∈ positive b' := by rw [hb']; exact hipos
    refine (mem_support_iff b' hipos').mpr fun k hk l hl e ↦ ?_
    rw [hb'] at hk hl
    exact (mem_support_iff b hipos).mp (hs hi) k hk l hl e

omit [Finite ι] in
/-- An element of the group generated by the reflections of a stable set of roots comes from the group generated by the same reflections in the
smaller root datum. -/
lemma exists_smul_eq {s : Set ι} (hs : IsStable P s) (t : Set s) {w : (subDatum s hs).Aut}
    (hw : w ∈ Subgroup.closure (RootPairing.Equiv.reflection (subDatum s hs) '' t)) :
    ∃ w' ∈ Subgroup.closure (RootPairing.Equiv.reflection P '' (Subtype.val '' t)), ∀ x : M, w' • x = w • x := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨RootPairing.Equiv.reflection P i.1, Subgroup.subset_closure ⟨i.1, ⟨i, hi, rfl⟩, rfl⟩, fun x ↦
      (subDatum_reflection s hs i x).symm⟩
  | one => exact ⟨1, one_mem _, fun x ↦ by rw [one_smul, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', hx''⟩ := hx
    obtain ⟨y', hy', hy''⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', fun z ↦ by rw [mul_smul, mul_smul, hy'', hx'']⟩
  | inv x _ hx =>
    obtain ⟨x', hx', hx''⟩ := hx
    refine ⟨x'⁻¹, inv_mem hx', fun z ↦ ?_⟩
    rw [inv_smul_eq_iff, hx'', smul_inv_smul]

/-- XXI.3.4.7: the subgroup `W_Δ'` generated by the reflections of `Δ'` contains the reflections of all roots in `R_Δ'`: it is the Weyl group of
`R_Δ'`. -/
theorem closure_reflections_rootsOf [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] (b : P.Base)
    {s : Set ι} (hs : s ⊆ b.support) : Subgroup.closure (RootPairing.Equiv.reflection P '' rootsOf P s) =
      Subgroup.closure (RootPairing.Equiv.reflection P '' s) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono (image_mono (subset_rootsOf s)))
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨b', hb', -⟩ := exists_base_rootsOf b hs
  obtain ⟨w, hw, j, hj, hwj⟩ := exists_mem_support b' ⟨i, hi⟩
  obtain ⟨w', hw', hww'⟩ := exists_smul_eq _ _ hw
  rw [hb'] at hw'
  have e : w'.indexEquiv j.1 = i := by
    refine P.root.injective ?_
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, hww']
    have e := congrArg (subDatum (rootsOf P s) (isStable_rootsOf s)).root hwj
    rwa [RootPairing.Equiv.root_indexEquiv_eq_smul] at e
  rw [← e, reflection_indexEquiv]
  have hjs : j.1 ∈ s := hb'.subset ⟨j, hj, rfl⟩
  exact mul_mem (mul_mem hw' (Subgroup.subset_closure ⟨_, hjs, rfl⟩)) (inv_mem hw')

omit [Finite ι] in
lemma mem_rootsOf_reflectionPerm {s : Set ι} {j : ι} (hj : j ∈ s) (i : ι) : P.reflectionPerm j i ∈ rootsOf P s ↔ i ∈ rootsOf P s := by
  have h (i : ι) (hi : i ∈ rootsOf P s) : P.reflectionPerm j i ∈ rootsOf P s := by
    change P.root _ ∈ Submodule.span ℤ (P.root '' s)
    rw [P.root_reflectionPerm, P.reflection_apply_root]
    exact sub_mem hi (Submodule.smul_mem _ _ (subset_rootsOf s hj))
  refine ⟨fun hi ↦ ?_, h i⟩
  have e : P.reflectionPerm j (P.reflectionPerm j i) = i := P.root.injective (by
    rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same])
  exact e ▸ h _ hi

/-- XXI.3.4.9: an element of `W_Δ'` maps positive roots which are not in `R_Δ'` to positive roots which are not in `R_Δ'`. -/
theorem indexEquiv_mem_positive_diff [P.IsReduced] (b : P.Base) {s : Set ι} (hs : s ⊆ b.support) {w : P.Aut}
    (hw : w ∈ Subgroup.closure (RootPairing.Equiv.reflection P '' s)) (i : ι) :
    w.indexEquiv i ∈ positive b \ rootsOf P s ↔ i ∈ positive b \ rootsOf P s := by
  induction hw using Subgroup.closure_induction generalizing i with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have h (i : ι) (hi : i ∈ positive b \ rootsOf P s) : P.reflectionPerm j i ∈ positive b \ rootsOf P s :=
      ⟨(reflection_mem_positive b hi.1 (hs hj) fun h ↦ hi.2 (h ▸ subset_rootsOf s hj)).1,
        fun h ↦ hi.2 ((mem_rootsOf_reflectionPerm hj i).mp h)⟩
    refine ⟨fun hi ↦ ?_, h i⟩
    have e : P.reflectionPerm j (P.reflectionPerm j i) = i := P.root.injective (by
      rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same])
    exact e ▸ h _ hi
  | one => exact Iff.rfl
  | mul x y _ _ hx hy => exact (hx _).trans (hy i)
  | inv x _ hx =>
    rw [← hx (x⁻¹.indexEquiv i)]
    have e : x.indexEquiv (x⁻¹.indexEquiv i) = i := by
      change (x * x⁻¹).indexEquiv i = i
      rw [mul_inv_cancel]
      rfl
    rw [e]

end Parabolic

section Functions

variable [Finite ι]

/-- XXI.3.5.5: a map `f` from the roots to an abelian group, with `f(-α) = -f(α)`, and `f(α + β) = f(α) + f(β)` if `α + β` is a root, extends uniquely
to the group `Γ₀(R)` generated by the roots. Here the root datum has a base; every reduced root datum has one (`nonempty_base`). -/
theorem existsUnique_addMonoidHom (b : P.Base) {G : Type*} [AddCommGroup G] (f : ι → G) (hneg : ∀ i, f (P.reflectionPerm i i) = -f i)
    (hadd : ∀ i j k, P.root k = P.root i + P.root j → f k = f i + f j) :
    ∃! g : P.rootSpan ℤ →+ G, ∀ i, g (P.rootSpanMem ℤ i) = f i := by
  let g : P.rootSpan ℤ →ₗ[ℤ] G := b.toWeightBasisInt.constr ℤ fun j ↦ f j.1
  have hg (i : ι) : g (P.rootSpanMem ℤ i) = f i := by
    refine b.induction_add i (p := fun i ↦ g (P.rootSpanMem ℤ i) = f i) (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i j k hk hi hj ↦ ?_
    · rw [hneg, ← hi, ← map_neg]
      exact congrArg g (Subtype.ext (root_neg i))
    · rw [rootSpanMem_eq b ⟨i, hi⟩, Module.Basis.constr_basis]
    · rw [hadd i j k hk, ← hi, show f j = g (P.rootSpanMem ℤ j) by rw [rootSpanMem_eq b ⟨j, hj⟩, Module.Basis.constr_basis], ← map_add]
      exact congrArg g (Subtype.ext hk)
  refine ⟨g.toAddMonoidHom, hg, fun g' hg' ↦ ?_⟩
  have e : g'.toIntLinearMap = g := b.toWeightBasisInt.ext fun j ↦ by
    rw [← rootSpanMem_eq b j, hg]
    exact hg' j.1
  exact AddMonoidHom.ext fun x ↦ LinearMap.congr_fun e x

/-- XXI.3.5.3: `ρ_{w(R₊)} = w(ρ_{R₊})`, for twice the half-sum and every automorphism `w`. -/
theorem twoRho_map (b : P.Base) (w : P.Aut) : ∑ i ∈ posFinset (b.map w), P.root i = w • ∑ i ∈ posFinset b, P.root i := by
  rw [Finset.smul_sum]
  refine (Finset.sum_bij (fun i _ ↦ w.indexEquiv i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ w.indexEquiv.injective h) (fun i hi ↦ ?_)
    fun i _ ↦ ?_).symm
  · rw [mem_posFinset] at hi ⊢
    exact (mem_positive_map b w i).mpr hi
  · refine ⟨w.indexEquiv.symm i, ?_, Equiv.apply_symm_apply _ _⟩
    rw [mem_posFinset] at hi ⊢
    rw [← mem_positive_map b w, Equiv.apply_symm_apply]
    exact hi
  · exact (RootPairing.Equiv.root_indexEquiv_eq_smul P i w).symm

end Functions

end SGA.SGA3.ExposeXXI
