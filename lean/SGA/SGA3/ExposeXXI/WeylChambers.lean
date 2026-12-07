/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import SGA.SGA3.ExposeXXI.WeylGroup

/-!
# SGA 3, Exposé XXI, 3.2.14 (iii), 3.6 and 5.6: Weyl chambers, and a theorem of Tits

The root datum is finite and reduced. SGA's space `V^*_ℝ = M^* ⊗ ℝ` is the space of linear forms `M →ₗ[ℤ] ℝ`.

* 3.2.14: `mem_support_iff_isClosedSet`.
* 3.6.8–3.6.14: `chamber`, `isPositiveSystem_of_regular`, `chamber_positive`, `pos_eq_iff`, `maximal_convex_iff`, `chamber_injective`, `mem_chamber_image`,
  `existsUnique_weylGroup_chamber`, `existsUnique_opposite`.
* 5.6: `titsChain`.

Missing from 3.6: the closure, the walls and the faces of a chamber (3.6.3–3.6.7 and the last part of 3.6.9 (ii)).
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Closed

variable [Finite ι]

/-- XXI.3.2.14, "(i) is equivalent to (iii)": a positive root `α` is simple if and only if the set of the positive roots different from `α` is closed. -/
theorem mem_support_iff_isClosedSet (b : P.Base) {k : ι} (hk : k ∈ positive b) : k ∈ b.support ↔ IsClosedSet P (positive b \ {k}) := by
  rw [mem_support_iff b hk]
  constructor
  · intro h i j l hi hj hl
    refine ⟨(isPositiveSystem_positive b).isClosedSet hi.1 hj.1 hl, fun hlk ↦ ?_⟩
    rw [mem_singleton_iff] at hlk
    exact h i hi.1 j hj.1 (hlk ▸ hl)
  · intro h i hi j hj e
    have hne (i j : ι) (hj : j ∈ positive b) (e : P.root k = P.root i + P.root j) : i ≠ k := by
      rintro rfl
      exact P.ne_zero j (left_eq_add.mp e)
    exact (h ⟨hi, hne i j hj e⟩ ⟨hj, hne j i hi (by rw [e, add_comm])⟩ e).2 rfl

end Closed

section Chambers

variable (P) in
/-- XXI.3.6.8: the linear forms which are not zero on any root (the set `X` of the text). -/
def regular : Set (M →ₗ[ℤ] ℝ) := {x | ∀ i, x (P.root i) ≠ 0}

variable (P) in
/-- XXI.3.6.8: the set of the linear forms which are positive on a given set of roots. -/
def chamber (s : Set ι) : Set (M →ₗ[ℤ] ℝ) := {x | ∀ i ∈ s, 0 < x (P.root i)}

/-- XXI.3.6.9 (i): the roots on which a regular linear form is positive are a system of positive roots. -/
theorem isPositiveSystem_of_regular {x : M →ₗ[ℤ] ℝ} (hx : x ∈ regular P) : IsPositiveSystem P {i | 0 < x (P.root i)} where
  notMem_neg {i} hi hn := by
    have hi' : 0 < x (P.root i) := hi
    have hn' : 0 < x (P.root (P.reflectionPerm i i)) := hn
    rw [root_neg, map_neg] at hn'
    linarith
  mem_or_neg_mem i := by
    rcases lt_or_gt_of_ne (hx i) with h | h
    · refine .inr ?_
      change 0 < x (P.root _)
      rw [root_neg, map_neg]
      linarith
    · exact .inl h
  isClosedSet i j k hi hj hk := by
    change 0 < x (P.root k)
    rw [hk, map_add]
    exact add_pos hi hj

/-- A linear form in the chamber of a system of positive roots is regular. -/
lemma regular_of_mem_chamber {s : Set ι} (hs : IsPositiveSystem P s) {x : M →ₗ[ℤ] ℝ} (hx : x ∈ chamber P s) : x ∈ regular P := fun i h ↦ by
  rcases hs.mem_or_neg_mem i with hi | hi
  · exact (hx i hi).ne' h
  · have := hx _ hi
    rw [root_neg, map_neg, h, neg_zero] at this
    exact this.ne' rfl

/-- XXI.3.6.9 (iii): `R₊(x) = R₊` if and only if `x` is in the chamber of `R₊`. -/
theorem pos_eq_iff {s : Set ι} (hs : IsPositiveSystem P s) {x : M →ₗ[ℤ] ℝ} (hx : x ∈ regular P) : {i | 0 < x (P.root i)} = s ↔ x ∈ chamber P s := by
  constructor
  · rintro rfl i hi
    exact hi
  · exact fun h ↦ (hs.eq_of_subset (isPositiveSystem_of_regular hx) h).symm

/-- XXI.3.6.9 (ii): the chamber of the positive roots is defined by the simple roots. -/
theorem chamber_positive (b : P.Base) : chamber P (positive b) = chamber P b.support := by
  refine Subset.antisymm (fun x hx i hi ↦ hx i (RootPairing.Base.isPos_of_mem_support hi)) fun x hx i hi ↦ ?_
  classical
  obtain ⟨f, hf, h | h⟩ := b.exists_root_eq_sum_nat_or_neg i
  · rw [h, map_sum]
    have h0 : ∀ j ∈ b.support, 0 ≤ x (f j • P.root j) := fun j hj ↦ by
      rw [map_nsmul]
      exact nsmul_nonneg (hx j hj).le _
    refine lt_of_le_of_ne (Finset.sum_nonneg h0) fun h1 ↦ ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h0).mp h1.symm
    refine P.ne_zero i ?_
    rw [h]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have := h2 j hj
    rw [map_nsmul, smul_eq_zero] at this
    rw [this.resolve_right (hx j hj).ne', zero_smul]
  · exfalso
    have hi' : 0 < b.height i := hi
    have e : P.root i = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul, natCast_zsmul]
    rw [RootPairing.Base.height_eq_sum e] at hi'
    have : ∑ j ∈ b.support, (-(f j : ℤ)) ≤ 0 := Finset.sum_nonpos fun j _ ↦ by omega
    omega

/-- A linear form that has the same sign as `x` on no root is joined to `x` by a segment that is not in `X`: if a convex set of regular linear forms
contains `x` and `y`, then `x` and `y` have the same sign on every root. -/
lemma pos_of_convex {C : Set (M →ₗ[ℤ] ℝ)} (hC : Convex ℝ C) (hX : C ⊆ regular P) {x y : M →ₗ[ℤ] ℝ} (hx : x ∈ C) (hy : y ∈ C) {i : ι}
    (hi : 0 < x (P.root i)) : 0 < y (P.root i) := by
  by_contra hneg
  have hy0 : y (P.root i) < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hX hy i)
  have hd : 0 < x (P.root i) - y (P.root i) := by linarith
  have hmem := hC hx hy (a := -y (P.root i) / (x (P.root i) - y (P.root i))) (b := x (P.root i) / (x (P.root i) - y (P.root i)))
    (div_nonneg (by linarith) hd.le) (div_nonneg hi.le hd.le) (by rw [← add_div, neg_add_eq_sub, div_self hd.ne'])
  refine hX hmem i ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma convex_chamber (s : Set ι) : Convex ℝ (chamber P s) := by
  intro x hx y hy a c ha hc hac i hi
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have h₁ := hx i hi
  have h₂ := hy i hi
  rcases ha.lt_or_eq with ha | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h₁) (mul_nonneg hc h₂.le)
  · rw [zero_add] at hac
    rw [hac, zero_mul, one_mul, zero_add]
    exact h₂

variable [Finite ι] [P.IsReduced]

/-- The chamber of the positive roots of a base is not empty: it contains `ρ^*` (XXI.3.5.2 (i)). -/
theorem chamber_nonempty (b : P.Base) : (chamber P (positive b)).Nonempty := by
  refine ⟨((Int.castAddHom ℝ).comp (twoRhoDual b)).toIntLinearMap, fun i hi ↦ ?_⟩
  change (0 : ℝ) < ((twoRhoDual b (P.root i) : ℤ) : ℝ)
  exact_mod_cast twoRhoDual_pos b hi

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

lemma chamber_nonempty_of_isPositiveSystem {s : Set ι} (hs : IsPositiveSystem P s) : (chamber P s).Nonempty := by
  obtain ⟨b, rfl⟩ := exists_base_positive_eq hs
  exact chamber_nonempty b

/-- XXI.3.6.9 (i): the maximal convex subsets of `X` are the chambers of the systems of positive roots. -/
theorem maximal_convex_iff (C : Set (M →ₗ[ℤ] ℝ)) :
    Maximal (fun C ↦ Convex ℝ C ∧ C ⊆ regular P) C ↔ ∃ s, IsPositiveSystem P s ∧ C = chamber P s := by
  constructor
  · rintro ⟨⟨hC, hX⟩, hmax⟩
    have hne : C.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      obtain ⟨b⟩ := nonempty_base (P := P)
      have := hmax ⟨convex_chamber _, fun x ↦ regular_of_mem_chamber (isPositiveSystem_positive b)⟩ (empty_subset _)
      obtain ⟨x, hx⟩ := chamber_nonempty b
      exact this hx
    obtain ⟨x, hx⟩ := hne
    have hs := isPositiveSystem_of_regular (hX hx)
    have hsub : C ⊆ chamber P {i | 0 < x (P.root i)} := fun y hy i hi ↦ pos_of_convex hC hX hx hy hi
    exact ⟨_, hs, hsub.antisymm (hmax ⟨convex_chamber _, fun y ↦ regular_of_mem_chamber hs⟩ hsub)⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨convex_chamber _, fun x ↦ regular_of_mem_chamber hs⟩, fun D ⟨hD, hX⟩ hsub y hy i hi ↦ ?_⟩
    obtain ⟨x, hx⟩ := chamber_nonempty_of_isPositiveSystem hs
    exact pos_of_convex hD hX (hsub hx) hy (hx i hi)

/-- XXI.3.6.11: two systems of positive roots with the same chamber are equal. With `maximal_convex_iff`, systems of positive roots correspond to chambers. -/
theorem chamber_injective {s t : Set ι} (hs : IsPositiveSystem P s) (ht : IsPositiveSystem P t) (h : chamber P s = chamber P t) : s = t := by
  obtain ⟨x, hx⟩ := chamber_nonempty_of_isPositiveSystem hs
  have hX := regular_of_mem_chamber hs hx
  rw [← (pos_eq_iff hs hX).mpr hx, ← (pos_eq_iff ht hX).mpr (h ▸ hx)]

omit [Finite ι] [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- XXI.3.6.12: `C(w(R₊)) = w(C(R₊))`: a linear form `x` is in the chamber of `w(R₊)` if and only if `x ∘ w` is in the chamber of `R₊`. -/
theorem mem_chamber_image (w : P.Aut) (s : Set ι) (x : M →ₗ[ℤ] ℝ) :
    x ∈ chamber P (w.indexEquiv '' s) ↔ x.comp (w.weightEquiv : M →ₗ[ℤ] M) ∈ chamber P s := by
  have h (i : ι) : x (P.root (w.indexEquiv i)) = x.comp (w.weightEquiv : M →ₗ[ℤ] M) (P.root i) := by
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul]
    rfl
  constructor
  · intro hx i hi
    rw [← h]
    exact hx _ ⟨i, hi, rfl⟩
  · rintro hx _ ⟨i, hi, rfl⟩
    rw [h]
    exact hx i hi

/-- XXI.3.6.13 and 5.5: the Weyl group acts freely and transitively on the chambers. -/
theorem existsUnique_weylGroup_chamber {s t : Set ι} (hs : IsPositiveSystem P s) (ht : IsPositiveSystem P t) :
    ∃! w : P.Aut, w ∈ P.weylGroup ∧ chamber P (w.indexEquiv '' s) = chamber P t := by
  have himg (w : P.Aut) : IsPositiveSystem P (w.indexEquiv '' s) := by
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
      rw [← indexEquiv_neg] at e
      exact hs.notMem_neg hi (w.indexEquiv.injective e ▸ hj)
    · obtain ⟨i, rfl⟩ := w.indexEquiv.surjective i
      rw [← indexEquiv_neg]
      exact (hs.mem_or_neg_mem i).imp (fun h ↦ ⟨i, h, rfl⟩) fun h ↦ ⟨_, h, rfl⟩
    · rintro _ _ k ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hk
      obtain ⟨k, rfl⟩ := w.indexEquiv.surjective k
      refine ⟨k, hs.isClosedSet hi hj ?_, rfl⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul, ← smul_add] at hk
      exact smul_left_cancel w hk
  have hiff (w : P.Aut) : chamber P (w.indexEquiv '' s) = chamber P t ↔ w.indexEquiv '' s = t :=
    ⟨chamber_injective (himg w) ht, fun h ↦ h ▸ rfl⟩
  simp only [hiff]
  exact existsUnique_weylGroup_image_positive hs ht

/-- XXI.3.6.14: there is a unique element of the Weyl group which maps the positive roots to the negative roots. -/
theorem existsUnique_opposite {s : Set ι} (hs : IsPositiveSystem P s) :
    ∃! w : P.Aut, w ∈ P.weylGroup ∧ w.indexEquiv '' s = {i | P.reflectionPerm i i ∈ s} := by
  refine existsUnique_weylGroup_image_positive hs ⟨fun {i} hi hn ↦ hs.notMem_neg hi hn, fun i ↦ ?_, fun i j k hi hj hk ↦ ?_⟩
  · change P.reflectionPerm i i ∈ s ∨ P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) ∈ s
    rw [neg_neg_idx]
    exact (hs.mem_or_neg_mem i).symm
  · refine hs.isClosedSet hi hj ?_
    rw [root_neg, root_neg, root_neg, hk, neg_add]

end Chambers

section Tits

variable [Finite ι] [P.IsReduced]

/-- XXI.5.6: the conclusion of Tits' theorem. `TitsChain b i j w` says that there are simple roots `i = α₀, …, αₘ = j` and elements `w₀, …, wₘ₋₁` of the
Weyl group, with `w = wₘ₋₁ ⋯ w₀` and `w_k(α_k) = α_{k + 1}`, such that `w_k` is in the group generated by the reflections of `α_k` and `α_{k + 1}` if these
roots are different, and otherwise in the group generated by the reflections of `α_k` and of some simple root. -/
inductive TitsChain (b : P.Base) : ι → ι → P.Aut → Prop
  | refl (i : ι) (hi : i ∈ b.support) : TitsChain b i i 1
  | step (i j k l : ι) (w w' : P.Aut) (hi : i ∈ b.support) (hk : k ∈ b.support)
      (hw : w ∈ Subgroup.closure (RootPairing.Equiv.reflection P '' {i, k})) (hij : w.indexEquiv i = j) (h : j = i ∨ j = k)
      (h' : TitsChain b j l w') : TitsChain b i l (w' * w)

omit [P.IsReduced] in
/-- A positive root in `R_Δ'` which is not simple is the sum of two positive roots in `R_Δ'`. -/
lemma exists_add_of_notMem_support (b : P.Base) {s : Set ι} (hs : s ⊆ b.support) {i : ι} (hi : i ∈ positive b) (his : i ∈ rootsOf P s)
    (hn : i ∉ b.support) : ∃ k ∈ positive b, ∃ l ∈ positive b, k ∈ rootsOf P s ∧ l ∈ rootsOf P s ∧ P.root i = P.root k + P.root l := by
  have hnot := mt (mem_support_iff b hi).mpr hn
  push Not at hnot
  obtain ⟨k, hk, l, hl, e⟩ := hnot
  have hmem : ∀ k ∈ positive b, ∀ l ∈ positive b, P.root i = P.root k + P.root l → k ∈ rootsOf P s := by
    intro k hk l hl e
    refine (root_mem_span_iff b hs k).mpr fun j hj ↦ ?_
    have e₁ := coeff_add b j e
    rw [(root_mem_span_iff b hs i).mp his j hj] at e₁
    have e₂ := coeff_nonneg b j hk
    have e₃ := coeff_nonneg b j hl
    omega
  exact ⟨k, hk, l, hl, hmem k hk l hl e, hmem l hl k hk (by rw [e, add_comm]), e⟩

/-- XXI.5.6 (Tits): if an element `w` of the Weyl group maps the simple root `α` to the simple root `β`, then `w` is a product as in `TitsChain`. -/
theorem titsChain (b : P.Base) {w : P.Aut} (hw : w ∈ P.weylGroup) {i j : ι} (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : w.indexEquiv i = j) :
    TitsChain b i j w := by
  induction hn : ({k | k ∈ positive b ∧ w.indexEquiv k ∉ positive b} : Set ι).ncard using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    by_cases hall : ∀ k ∈ b.support, w.indexEquiv k ∈ positive b
    · obtain rfl := eq_one_of_support_subset b hw hall
      obtain rfl : i = j := hij
      exact .refl i hi
    push Not at hall
    obtain ⟨k, hk, hkneg⟩ := hall
    have hs : ({i, k} : Set ι) ⊆ b.support := by
      rintro _ (rfl | rfl)
      · exact hi
      · exact hk
    have hw' := hw
    rw [← closure_simple_reflections b] at hw'
    obtain ⟨l, hl, rfl⟩ := exists_word hw'
    obtain ⟨u, hu, hu'⟩ := exists_mul_positive b hs hl
    have huW : u ∈ P.weylGroup := Subgroup.closure_mono (by rintro _ ⟨x, -, rfl⟩; exact mem_range_self x) hu
    set w := word P l with hwdef
    -- `w u` maps the positive roots of `R_s` to positive roots
    have hpos : ∀ x ∈ positive b, x ∈ rootsOf P {i, k} → (w * u).indexEquiv x ∈ positive b := by
      intro x hx hxs
      refine mem_of_mem_closure (isPositiveSystem_positive b).isClosedSet ?_
      have hle : AddSubmonoid.closure (P.root '' {i, k}) ≤
          (AddSubmonoid.closure (P.root '' positive b)).comap (DistribSMul.toAddMonoidHom M (w * u)) := by
        rw [AddSubmonoid.closure_le]
        rintro _ ⟨y, hy, rfl⟩
        exact AddSubmonoid.subset_closure ⟨_, hu' y hy, RootPairing.Equiv.root_indexEquiv_eq_smul P y _⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul]
      exact hle (root_mem_closure b hs hx hxs)
    -- the root `u⁻¹(i)`
    have hui : (w * u).indexEquiv (u⁻¹.indexEquiv i) = j := by
      rw [← mul_indexEquiv, mul_inv_cancel_right]
      exact hij
    have hmem : u⁻¹.indexEquiv i ∈ rootsOf P {i, k} := by
      obtain ⟨l', hl', e⟩ := exists_word (inv_mem hu)
      rw [← e]
      exact word_indexEquiv_mem_rootsOf hl' (subset_rootsOf _ (.inl rfl))
    have hjpos : j ∈ positive b := RootPairing.Base.isPos_of_mem_support hj
    have hposi : u⁻¹.indexEquiv i ∈ positive b := by
      by_contra hneg
      have h₁ := ((isPositiveSystem_positive b).mem_or_neg_mem (u⁻¹.indexEquiv i)).resolve_left hneg
      have h₂ := hpos _ h₁ (isSymmetricSet_rootsOf _ _ hmem)
      rw [indexEquiv_neg, hui] at h₂
      exact not_mem_positive_neg b hjpos h₂
    have hsimple : u⁻¹.indexEquiv i ∈ b.support := by
      by_contra hns
      obtain ⟨x, hx, y, hy, hxs, hys, e⟩ := exists_add_of_notMem_support b hs hposi hmem hns
      refine (mem_support_iff b hjpos).mp hj _ (hpos x hx hxs) _ (hpos y hy hys) ?_
      rw [← hui, RootPairing.Equiv.root_indexEquiv_eq_smul, e, smul_add, RootPairing.Equiv.root_indexEquiv_eq_smul,
        RootPairing.Equiv.root_indexEquiv_eq_smul]
    have hcases : u⁻¹.indexEquiv i = i ∨ u⁻¹.indexEquiv i = k := (support_inter_rootsOf b hs).subset ⟨hsimple, hmem⟩
    -- fewer positive roots become negative
    have hlt : ({x | x ∈ positive b ∧ (w * u).indexEquiv x ∉ positive b} : Set ι).ncard < n := by
      rw [← hn, ← Set.ncard_image_of_injective _ u.indexEquiv.injective]
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      have hsub : u.indexEquiv '' {x | x ∈ positive b ∧ (w * u).indexEquiv x ∉ positive b} ⊆ {x | x ∈ positive b ∧ w.indexEquiv x ∉ positive b} \ {k} := by
        rintro _ ⟨x, ⟨hx, hxn⟩, rfl⟩
        have hxs : x ∉ rootsOf P {i, k} := fun h ↦ hxn (hpos x hx h)
        have h₁ := (indexEquiv_mem_positive_diff b hs hu x).mpr ⟨hx, hxs⟩
        exact ⟨⟨h₁.1, hxn⟩, fun h ↦ h₁.2 (mem_singleton_iff.mp h ▸ subset_rootsOf _ (.inr rfl))⟩
      exact ⟨hsub.trans sdiff_subset, fun h ↦ (hsub (h ⟨RootPairing.Base.isPos_of_mem_support hk, hkneg⟩)).2 rfl⟩
    have hchain := ih _ hlt (w := w * u) (mul_mem hw huW) hsimple hui rfl
    have := TitsChain.step (b := b) i _ k j u⁻¹ (w * u) hi hk (inv_mem hu) rfl hcases hchain
    rwa [mul_inv_cancel_right] at this

end Tits

end SGA.SGA3.ExposeXXI
