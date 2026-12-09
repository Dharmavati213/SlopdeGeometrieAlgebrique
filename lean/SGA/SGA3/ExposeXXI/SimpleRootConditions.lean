/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.RingTheory.Localization.BaseChange
import SGA.SGA3.ExposeXXI.IndivisibleRoots
import SGA.SGA3.ExposeXXI.SimpleRoots
import SGA.SGA3.ExposeXXI.ProportionalCoroots

/-!
# SGA 3, Exposé XXI, 3.1.5: three definitions of a system of simple roots

Let `P` be a root datum and `Δ = s` a finite set of roots (a `Finset` of indices). SGA's three conditions:

* (i) `IsSimpleSystemRat`: the elements of `Δ` are indivisible, linearly independent, and
  `R ⊂ ℚ₊ Δ ∪ -ℚ₊ Δ`. Denominators are cleared: for every root `α` some `n α`, `n > 0`, is in
  `ℕ Δ` or in `-ℕ Δ`. As `M` has no torsion, this is the same condition.
* (ii) `IsSimpleSystemNat`: the elements of `Δ` are linearly independent and `R ⊂ ℕ Δ ∪ -ℕ Δ`.
* (iii) `IsSimpleSystemUnique`: every root has exactly one expression `∑ c_δ δ` with integers `c_δ`
  all of the same sign.

`isSimpleSystem_tfae` is 3.1.5: the three are equivalent. Linear independence is over `ℤ`, which for
a family in the free module `M` is linear independence over `ℚ` in `M ⊗ ℚ`.

`exists_base_iff` links 3.1.5 to mathlib's `RootPairing.Base`, which also asks for the conditions on
the coroots: for a reduced root datum, `s` is the support of a `Base` if and only if it satisfies
(ii). The coroot half comes from mathlib's `RootPairing.Base.mk'` over `ℚ`.

Also:
* 3.1.6, the remark: `IsSimpleSystemNat.map` (isomorphisms of root data), `IsSimpleSystemNat.weylGroup`.
* 3.1.7: `isSimpleSystemRat_indivisibleDatum_iff` (only `ind(R)` matters).
* 3.1.9: `isSimpleSystemRatCard_iff`, `isSimpleSystemNatCard_iff` (`Card(Δ) ≤ rgss` in place of
  linear independence).
* 3.1.10: `IsSimpleSystemNat.indCoroot` (`ind(Δ^*)` is a system of simple coroots), and
  `IsSimpleSystemNat.flip` for reduced data (`Δ^*` itself).
-/

open Set Finsupp

open scoped TensorProduct

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M')

/-- XXI.3.1.5 (i), denominators cleared: the elements of `s` are indivisible, linearly independent,
and a positive multiple of every root is a sum of elements of `s` or minus such a sum. -/
def IsSimpleSystemRat (s : Finset ι) : Prop :=
  (∀ i ∈ s, IsIndivisible P i) ∧ LinearIndepOn ℤ P.root (s : Set ι) ∧
    ∀ i, ∃ n : ℕ, 0 < n ∧ (n • P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨
      -(n • P.root i) ∈ AddSubmonoid.closure (P.root '' s))

/-- XXI.3.1.5 (ii): the elements of `s` are linearly independent and every root is a sum of
elements of `s` or minus such a sum. -/
def IsSimpleSystemNat (s : Finset ι) : Prop :=
  LinearIndepOn ℤ P.root (s : Set ι) ∧
    ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' s)

/-- XXI.3.1.5 (iii): every root has exactly one expression as a linear combination of the elements
of `s` with integer coefficients all of the same sign. -/
def IsSimpleSystemUnique (s : Finset ι) : Prop :=
  ∀ i, ∃! c : ι →₀ ℤ, c ∈ supported ℤ ℤ (s : Set ι) ∧ ((∀ j, 0 ≤ c j) ∨ ∀ j, c j ≤ 0) ∧
    linearCombination ℤ P.root c = P.root i

variable {P}

/-- An element is a sum of roots taken from `s` if and only if it is a combination of them with
nonnegative integer coefficients. -/
lemma mem_closure_root_iff {s : Set ι} {x : M} :
    x ∈ AddSubmonoid.closure (P.root '' s) ↔
      ∃ c ∈ supported ℤ ℤ s, (∀ j, 0 ≤ c j) ∧ linearCombination ℤ P.root c = x := by
  classical
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨single j 1, single_mem_supported ℤ 1 hj, fun k ↦ ?_, by simp⟩
      rw [single_apply]
      split_ifs <;> norm_num
    | zero => exact ⟨0, zero_mem _, fun _ ↦ le_rfl, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hc0, rfl⟩ := hx
      obtain ⟨d, hd, hd0, rfl⟩ := hy
      exact ⟨c + d, add_mem hc hd, fun j ↦ by simpa using add_nonneg (hc0 j) (hd0 j), map_add _ _ _⟩
  · rintro ⟨c, hc, hc0, rfl⟩
    rw [linearCombination_apply, Finsupp.sum]
    refine AddSubmonoid.sum_mem _ fun j hj ↦ ?_
    have hjs : j ∈ s := (mem_supported ℤ c).1 hc hj
    rw [← Int.toNat_of_nonneg (hc0 j), natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_image_of_mem P.root hjs)) _

lemma single_one_nonneg (j k : ι) : 0 ≤ (single j (1 : ℤ)) k := by
  classical
  rw [single_apply]
  split_ifs <;> norm_num

/-- XXI.3.1.5, "(ii) implies (iii)". -/
theorem IsSimpleSystemNat.isSimpleSystemUnique {s : Finset ι} (h : IsSimpleSystemNat P s) :
    IsSimpleSystemUnique P s := by
  intro i
  obtain ⟨hli, hsp⟩ := h
  have hinj := linearIndepOn_iffₛ.mp hli
  obtain ⟨c, hc, hsign, hci⟩ : ∃ c ∈ supported ℤ ℤ (s : Set ι),
      ((∀ j, 0 ≤ c j) ∨ ∀ j, c j ≤ 0) ∧ linearCombination ℤ P.root c = P.root i := by
    rcases hsp i with h | h
    · obtain ⟨c, hc, hc0, hci⟩ := mem_closure_root_iff.mp h
      exact ⟨c, hc, .inl hc0, hci⟩
    · obtain ⟨c, hc, hc0, hci⟩ := mem_closure_root_iff.mp h
      exact ⟨-c, neg_mem hc, .inr fun j ↦ by simpa using hc0 j, by rw [map_neg, hci, neg_neg]⟩
  exact ⟨c, ⟨hc, hsign, hci⟩, fun d hd ↦ hinj d hd.1 c hc (hd.2.2.trans hci.symm)⟩

/-- The uniqueness in XXI.3.1.5 (iii), as an equality. -/
lemma IsSimpleSystemUnique.eq {s : Finset ι} (h : IsSimpleSystemUnique P s) {i : ι} {c d : ι →₀ ℤ}
    (hc : c ∈ supported ℤ ℤ (s : Set ι)) (hcs : (∀ j, 0 ≤ c j) ∨ ∀ j, c j ≤ 0)
    (hci : linearCombination ℤ P.root c = P.root i) (hd : d ∈ supported ℤ ℤ (s : Set ι))
    (hds : (∀ j, 0 ≤ d j) ∨ ∀ j, d j ≤ 0) (hdi : linearCombination ℤ P.root d = P.root i) : c = d :=
  (h i).unique ⟨hc, hcs, hci⟩ ⟨hd, hds, hdi⟩

/-- Under XXI.3.1.5 (iii), the difference of two distinct elements of `s` is not a root. -/
theorem IsSimpleSystemUnique.sub_notMem {s : Finset ι} (h : IsSimpleSystemUnique P s) {j k : ι}
    (hj : j ∈ s) (hk : k ∈ s) (hjk : j ≠ k) : P.root j - P.root k ∉ range P.root := by
  rintro ⟨m, hm⟩
  obtain ⟨c, ⟨hc, hsign, hcm⟩, -⟩ := h m
  have hsj : single j (1 : ℤ) ∈ supported ℤ ℤ (s : Set ι) := single_mem_supported ℤ 1 hj
  have hsk : single k (1 : ℤ) ∈ supported ℤ ℤ (s : Set ι) := single_mem_supported ℤ 1 hk
  rcases hsign with hc0 | hc0
  · have e := h.eq (i := j) hsj (.inl (single_one_nonneg j)) (by simp) (add_mem hsk hc)
      (.inl fun l ↦ by simpa using add_nonneg (single_one_nonneg k l) (hc0 l)) (by
        rw [map_add, linearCombination_single, one_smul, hcm, hm]; abel)
    have := congrArg (· k) e
    simp only [Finsupp.add_apply, single_eq_same, single_eq_of_ne hjk.symm] at this
    have := hc0 k
    omega
  · have e := h.eq (i := k) hsk (.inl (single_one_nonneg k)) (by simp) (sub_mem hsj hc)
      (.inl fun l ↦ by simpa using (hc0 l).trans (single_one_nonneg j l)) (by
        rw [map_sub, linearCombination_single, one_smul, hcm, hm]; abel)
    have := congrArg (· j) e
    simp only [Finsupp.sub_apply, single_eq_same, single_eq_of_ne hjk] at this
    have := hc0 j
    omega

/-- Under XXI.3.1.5 (iii), the elements of `s` are indivisible. As in SGA: if `β = 2 γ`, the
expression of `γ`, doubled, is a second expression of `β`. -/
theorem IsSimpleSystemUnique.isIndivisible {s : Finset ι} (h : IsSimpleSystemUnique P s) {j : ι}
    (hj : j ∈ s) : IsIndivisible P j := by
  intro m hm
  obtain ⟨c, ⟨hc, hsign, hcm⟩, -⟩ := h m
  have e := h.eq (i := j) (single_mem_supported ℤ 1 hj) (.inl (single_one_nonneg j)) (by simp)
    (Submodule.smul_mem _ (2 : ℤ) hc)
    (hsign.imp (fun h l ↦ by have := h l; simp only [Finsupp.smul_apply, smul_eq_mul]; omega)
      fun h l ↦ by have := h l; simp only [Finsupp.smul_apply, smul_eq_mul]; omega)
    (by rw [map_smul, hcm, hm])
  have := congrArg (· j) e
  simp only [single_eq_same, Finsupp.smul_apply, smul_eq_mul] at this
  omega

/-- XXI.3.1.6, the remark: an isomorphism of root data carries a system of simple roots to a system
of simple roots. In particular (`IsSimpleSystemNat.weylGroup`), if `w ∈ W` and `Δ` is a system of
simple roots, so is `w(Δ)`. -/
theorem IsSimpleSystemNat.map {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂]
    {Q : RootDatum ι₂ M₂ N₂} (e : RootPairing.Equiv P Q) {s : Finset ι} (h : IsSimpleSystemNat P s) :
    IsSimpleSystemNat Q (s.map e.indexEquiv.toEmbedding) := by
  have aux : Q.root ∘ e.indexEquiv = e.weightEquiv ∘ P.root := e.root_weightMap.symm
  have himg : Q.root '' (s.map e.indexEquiv.toEmbedding : Set ι₂) =
      (e.weightEquiv : M →+ M₂) '' (P.root '' s) := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding, image_image, image_image]
    exact image_congr fun j _ ↦ (congr_fun aux j)
  have hmap {x : M} (hx : x ∈ AddSubmonoid.closure (P.root '' s)) :
      e.weightEquiv x ∈ AddSubmonoid.closure (Q.root '' (s.map e.indexEquiv.toEmbedding : Set ι₂)) := by
    rw [himg, ← AddMonoidHom.map_mclosure]
    exact AddSubmonoid.mem_map_of_mem _ hx
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← linearIndepOn_equiv, aux]
    exact h.1.map_injOn _ e.weightEquiv.injective.injOn
  · have hi : e.weightEquiv (P.root (e.indexEquiv.symm i)) = Q.root i := by
      have := congr_fun aux (e.indexEquiv.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact this.symm
    rcases h.2 (e.indexEquiv.symm i) with h' | h'
    · exact .inl (hi ▸ hmap h')
    · refine .inr ?_
      rw [← hi, ← map_neg]
      exact hmap h'

/-- XXI.3.1.6, the remark: if `w ∈ W` and `Δ` is a system of simple roots, so is `w(Δ)`. -/
theorem IsSimpleSystemNat.weylGroup {s : Finset ι} (h : IsSimpleSystemNat P s) (w : P.weylGroup) :
    IsSimpleSystemNat P (s.map (w : RootPairing.Aut P).indexEquiv.toEmbedding) :=
  h.map _

variable [Finite ι]

/-- XXI.3.1.5, "(iii) implies (i)", linear independence. As in SGA: a relation
`∑_{i ∈ I} a_i α_i = ∑_{j ∈ J} b_j α_j` with positive coefficients and `I`, `J` disjoint gives an
`x` with `⟨x, x⟩ ≤ 0` (2.3.7), so `x = 0`, which uniqueness forbids. -/
theorem IsSimpleSystemUnique.linearIndepOn {s : Finset ι} (h : IsSimpleSystemUnique P s) :
    LinearIndepOn ℤ P.root (s : Set ι) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hzero : ∀ f ∈ supported ℤ ℤ (s : Set ι), (∀ j, 0 ≤ f j) →
      linearCombination ℤ P.root f = 0 → f = 0 := by
    intro f hf hf0 hfz
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
      by_contra! H
      exact hne (Finsupp.ext H)
    have hjs : j ∈ s := (mem_supported ℤ f).1 hf (Finsupp.mem_support_iff.2 hj)
    have hsj : single j (1 : ℤ) ∈ supported ℤ ℤ (s : Set ι) := single_mem_supported ℤ 1 hjs
    have e := h.eq (i := j) hsj (.inl (single_one_nonneg j)) (by simp) (add_mem hsj hf)
      (.inl fun l ↦ by simpa using add_nonneg (single_one_nonneg j l) (hf0 l)) (by
        rw [map_add, hfz, add_zero, linearCombination_single, one_smul])
    have := congrArg (· j) e
    simp only [Finsupp.add_apply, single_eq_same] at this
    omega
  rw [linearIndepOn_iff]
  intro l hl hl0
  let f : ι →₀ ℤ := l.mapRange (fun a ↦ max a 0) (by simp)
  let g : ι →₀ ℤ := l.mapRange (fun a ↦ max (-a) 0) (by simp)
  have hf_apply (j : ι) : f j = max (l j) 0 := rfl
  have hg_apply (j : ι) : g j = max (-l j) 0 := rfl
  have hlfg : l = f - g := by
    ext j
    rw [Finsupp.sub_apply, hf_apply, hg_apply]
    omega
  have hsupp (u : ι →₀ ℤ) (hu : ∀ j, u j ≠ 0 → l j ≠ 0) : u ∈ supported ℤ ℤ (s : Set ι) :=
    (mem_supported ℤ u).2 fun j hj ↦ (mem_supported ℤ l).1 hl
      (Finsupp.mem_support_iff.2 (hu j (Finsupp.mem_support_iff.1 hj)))
  have hf : f ∈ supported ℤ ℤ (s : Set ι) := hsupp f fun j hj ↦ by rw [hf_apply] at hj; omega
  have hg : g ∈ supported ℤ ℤ (s : Set ι) := hsupp g fun j hj ↦ by rw [hg_apply] at hj; omega
  have hf0 (j : ι) : 0 ≤ f j := by rw [hf_apply]; omega
  have hg0 (j : ι) : 0 ≤ g j := by rw [hg_apply]; omega
  have hfg : linearCombination ℤ P.root f = linearCombination ℤ P.root g := by
    rw [hlfg, map_sub, sub_eq_zero] at hl0
    exact hl0
  have hle : P.RootForm (linearCombination ℤ P.root f) (linearCombination ℤ P.root g) ≤ 0 := by
    simp only [linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos (hg0 j)
      (Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (hf0 k) ?_)
    have hgj : g j ≠ 0 := Finsupp.mem_support_iff.1 hj
    have hfk : f k ≠ 0 := Finsupp.mem_support_iff.1 hk
    have hjk : j ≠ k := by
      rintro rfl
      rw [hf_apply] at hfk
      rw [hg_apply] at hgj
      omega
    exact rootForm_nonpos (P := P) j k hjk
      (h.sub_notMem ((mem_supported ℤ g).1 hg hj) ((mem_supported ℤ f).1 hf hk) hjk)
  have hx : linearCombination ℤ P.root f = 0 := by
    by_contra hne
    have hmem : linearCombination ℤ P.root f ∈ P.rootSpan ℤ := by
      rw [RootPairing.rootSpan, ← Finsupp.range_linearCombination]
      exact LinearMap.mem_range_self _ _
    have := rootForm_pos (P := P) hmem hne
    rw [← hfg] at hle
    exact absurd hle (not_le.mpr this)
  rw [hlfg, hzero f hf hf0 hx, hzero g hg hg0 (hfg ▸ hx), sub_zero]

/-- XXI.3.1.5, "(iii) implies (i)". -/
theorem IsSimpleSystemUnique.isSimpleSystemRat {s : Finset ι} (h : IsSimpleSystemUnique P s) :
    IsSimpleSystemRat P s := by
  refine ⟨fun j hj ↦ h.isIndivisible hj, h.linearIndepOn, fun i ↦ ⟨1, one_pos, ?_⟩⟩
  obtain ⟨c, ⟨hc, hsign, hci⟩, -⟩ := h i
  rw [one_smul]
  rcases hsign with hc0 | hc0
  · exact .inl (mem_closure_root_iff.mpr ⟨c, hc, hc0, hci⟩)
  · exact .inr (mem_closure_root_iff.mpr ⟨-c, neg_mem hc, fun j ↦ by simpa using hc0 j, by
      rw [map_neg, hci]⟩)

/-- XXI.3.1.5, "(i) implies (ii)". SGA's argument: if `n α = ∑ c_δ δ` with `α ∉ Δ`, then by 3.1.1
some `α - δ₀` with `c_{δ₀} > 0` is a root. Its expression shows `c_{δ₀} ≥ n`, unless `α` is
proportional to `δ₀`; one goes on with `α - δ₀`, whose coefficients have a smaller sum. Since `δ₀` is
indivisible, a root proportional to it with a positive multiple in `ℕ δ₀` is `δ₀` or `2 δ₀`
(2.1.5). -/
theorem IsSimpleSystemRat.isSimpleSystemNat [Module.Free ℤ M] [Module.Free ℤ M'] {s : Finset ι} (h : IsSimpleSystemRat P s) :
    IsSimpleSystemNat P s := by
  classical
  obtain ⟨hind, hli, hcone⟩ := h
  have hinj := linearIndepOn_iffₛ.mp hli
  have hsing (j : ι) (hj : j ∈ s) (n : ℤ) : n • single j (1 : ℤ) ∈ supported ℤ ℤ (s : Set ι) :=
    Submodule.smul_mem _ n (single_mem_supported ℤ 1 hj)
  have hcone' (i : ι) : ∃ m : ℕ, 0 < m ∧ ∃ e ∈ supported ℤ ℤ (s : Set ι), (∀ j, 0 ≤ e j) ∧
      (linearCombination ℤ P.root e = (m : ℤ) • P.root i ∨
        linearCombination ℤ P.root e = -((m : ℤ) • P.root i)) := by
    obtain ⟨m, hm, hmi | hmi⟩ := hcone i
    · obtain ⟨e, he, he0, hei⟩ := mem_closure_root_iff.mp hmi
      exact ⟨m, hm, e, he, he0, .inl (by rw [hei, natCast_zsmul])⟩
    · obtain ⟨e, he, he0, hei⟩ := mem_closure_root_iff.mp hmi
      exact ⟨m, hm, e, he, he0, .inr (by rw [hei, natCast_zsmul])⟩
  have key : ∀ N : ℕ, ∀ n : ℕ, 0 < n → ∀ (k : ι) (c : ι →₀ ℤ), c ∈ supported ℤ ℤ (s : Set ι) →
      (∀ j, 0 ≤ c j) → ∑ j ∈ s, c j ≤ N → linearCombination ℤ P.root c = (n : ℤ) • P.root k →
      P.root k ∈ AddSubmonoid.closure (P.root '' s) := by
    intro N
    induction N with
    | zero =>
      intro n hn k c hc hc0 hsum hck
      have hc' : c = 0 := by
        ext j
        by_cases hj : j ∈ s
        · have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hc0 j)).mp
            (le_antisymm (by exact_mod_cast hsum) (Finset.sum_nonneg fun j _ ↦ hc0 j)) j hj
          simpa using this
        · exact Finsupp.notMem_support_iff.mp fun h' ↦ hj ((mem_supported ℤ c).1 hc h')
      rw [hc', map_zero] at hck
      exact absurd hck.symm (smul_ne_zero (by exact_mod_cast hn.ne') (P.ne_zero k))
    | succ N ih =>
      intro n hn k c hc hc0 hsum hck
      by_cases hks : k ∈ s
      · exact AddSubmonoid.subset_closure (Set.mem_image_of_mem P.root hks)
      have hcs (j : ι) (hj : c j ≠ 0) : j ∈ s := (mem_supported ℤ c).1 hc (Finsupp.mem_support_iff.2 hj)
      -- 3.1.1
      obtain ⟨j₀, hj₀s, hcj₀, hpos⟩ : ∃ j ∈ s, 0 < c j ∧ 0 < P.pairing j k := by
        by_contra! H
        have e := congrArg (fun x ↦ P.toLinearMap x (P.coroot k)) hck
        simp only [linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, LinearMap.sum_apply,
          LinearMap.smul_apply, P.root_coroot_eq_pairing, P.pairing_same, smul_eq_mul] at e
        have hle : ∑ j ∈ c.support, c j * P.pairing j k ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
          have hj' := Finsupp.mem_support_iff.1 hj
          exact mul_nonpos_of_nonneg_of_nonpos (hc0 j) (H j (hcs j hj') (lt_of_le_of_ne (hc0 j) hj'.symm))
        have : (0 : ℤ) < n := by exact_mod_cast hn
        linarith
      obtain ⟨k', hk'⟩ : ∃ k', P.root k' = P.root k - P.root j₀ := by
        have h2 := sub_mem_of_pairing_pos (P := P) j₀ k hpos (fun e ↦ hks (e ▸ hj₀s))
        rw [← P.neg_mem_range_root_iff, neg_sub] at h2
        exact h2
      obtain ⟨m, hm, e, he, he0, hek⟩ := hcone' k'
      have hmc : linearCombination ℤ P.root ((m : ℤ) • (c - (n : ℤ) • single j₀ 1)) =
          ((m : ℤ) * n) • P.root k' := by
        rw [map_smul, map_sub, map_smul, hck, linearCombination_single, one_smul, hk', mul_smul]
        simp only [smul_sub]
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have hcmem : (m : ℤ) • (c - (n : ℤ) • single j₀ 1) ∈ supported ℤ ℤ (s : Set ι) :=
        Submodule.smul_mem _ _ (sub_mem hc (hsing j₀ hj₀s n))
      rcases hek with hek | hek
      · have heq : (m : ℤ) • (c - (n : ℤ) • single j₀ 1) = (n : ℤ) • e :=
          hinj _ hcmem _ (Submodule.smul_mem _ _ he) (by rw [hmc, map_smul, hek, smul_smul, mul_comm])
        have hj₀ := congrArg (· j₀) heq
        simp only [Finsupp.smul_apply, Finsupp.sub_apply, single_eq_same, smul_eq_mul, mul_one] at hj₀
        have hge : (n : ℤ) ≤ c j₀ := by nlinarith [he0 j₀]
        have hrec := ih n hn k' (c - (n : ℤ) • single j₀ 1) (sub_mem hc (hsing j₀ hj₀s n))
          (fun j ↦ by
            by_cases hj : j = j₀
            · subst hj
              simp only [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one]
              omega
            · simp only [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_of_ne hj, smul_zero, sub_zero]
              exact hc0 j)
          (by
            have : ∑ j ∈ s, (c - (n : ℤ) • single j₀ 1 : ι →₀ ℤ) j = ∑ j ∈ s, c j - n := by
              simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
                ← Finset.mul_sum]
              rw [Finset.sum_eq_single_of_mem j₀ hj₀s (fun b _ hb ↦ single_eq_of_ne hb),
                single_eq_same, mul_one]
            rw [this]
            push_cast at hsum
            omega)
          (by rw [map_sub, map_smul, hck, linearCombination_single, one_smul, hk', smul_sub])
        have : P.root k = P.root k' + P.root j₀ := by rw [hk']; abel
        rw [this]
        exact add_mem hrec (AddSubmonoid.subset_closure (Set.mem_image_of_mem P.root hj₀s))
      · have heq : (m : ℤ) • (c - (n : ℤ) • single j₀ 1) = -((n : ℤ) • e) :=
          hinj _ hcmem _ (neg_mem (Submodule.smul_mem _ _ he)) (by
            rw [hmc, map_neg, map_smul, hek, smul_neg, smul_smul, mul_comm, neg_neg])
        have hzero (j : ι) (hj : j ≠ j₀) : c j = 0 := by
          have := congrArg (· j) heq
          simp only [Finsupp.smul_apply, Finsupp.sub_apply, single_eq_of_ne hj, Finsupp.neg_apply,
            smul_eq_mul] at this
          nlinarith [he0 j, hc0 j]
        have hcsingle : c = single j₀ (c j₀) := by
          ext j
          by_cases hj : j = j₀
          · subst hj; simp
          · rw [single_eq_of_ne hj, hzero j hj]
        rw [hcsingle, linearCombination_single] at hck
        rcases (hind j₀ hj₀s).cases (not_linearIndependent_of_smul_eq hcj₀.ne' hck.symm) with
          e1 | e1 | e1 | e1
        · exact absurd (P.root.injective e1 ▸ hj₀s) hks
        · rw [e1, smul_neg, ← neg_smul, ← sub_eq_zero, ← sub_smul] at hck
          rcases smul_eq_zero.mp hck with h0 | h0
          · omega
          · exact absurd h0 (P.ne_zero j₀)
        · rw [e1, two_zsmul]
          have : P.root j₀ ∈ AddSubmonoid.closure (P.root '' s) :=
            AddSubmonoid.subset_closure (Set.mem_image_of_mem P.root hj₀s)
          exact add_mem this this
        · rw [e1, smul_smul, ← sub_eq_zero, ← sub_smul] at hck
          rcases smul_eq_zero.mp hck with h0 | h0
          · omega
          · exact absurd h0 (P.ne_zero j₀)
  refine ⟨hli, fun i ↦ ?_⟩
  obtain ⟨n, hn, hni | hni⟩ := hcone i
  · obtain ⟨c, hc, hc0, hci⟩ := mem_closure_root_iff.mp hni
    exact .inl (key _ n hn i c hc hc0 (Int.self_le_toNat _) (by rw [hci, natCast_zsmul]))
  · obtain ⟨c, hc, hc0, hci⟩ := mem_closure_root_iff.mp hni
    refine .inr ?_
    rw [← root_neg]
    exact key _ n hn _ c hc hc0 (Int.self_le_toNat _) (by rw [hci, root_neg, smul_neg, natCast_zsmul])

/-- XXI.3.1.7: condition 3.1.5 (i) involves only the indivisible roots: a set of indivisible roots
satisfies it for the root datum `ind(𝓡)` of the indivisible roots (2.1.6) if and only if it
satisfies it for `𝓡`. -/
theorem isSimpleSystemRat_indivisibleDatum_iff [Module.Free ℤ M] [Module.Free ℤ M'] {s : Finset {i | IsIndivisible P i}} :
    IsSimpleSystemRat (indivisibleDatum P) s ↔
      IsSimpleSystemRat P (s.map (Function.Embedding.subtype _)) := by
  have hroot (j : {i | IsIndivisible P i}) : (indivisibleDatum P).root j = P.root j.1 := rfl
  have himg : (indivisibleDatum P).root '' (s : Set {i | IsIndivisible P i}) =
      P.root '' (s.map (Function.Embedding.subtype _) : Set ι) := by
    rw [Finset.coe_map, image_image]
    rfl
  constructor
  · rintro ⟨-, hli, hcone⟩
    refine ⟨fun i hi ↦ ?_, ?_, fun i ↦ ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact j.2
    · rw [Finset.coe_map]
      exact LinearIndepOn.image_of_comp Subtype.val P.root hli
    · rcases isIndivisible_or_exists (P := P) i with hi | ⟨k, hk, hik⟩
      · obtain ⟨n, hn, h⟩ := hcone ⟨i, hi⟩
        exact ⟨n, hn, by rwa [himg] at h⟩
      · obtain ⟨n, hn, h⟩ := hcone ⟨k, hk⟩
        rw [himg, hroot] at h
        refine ⟨n, hn, ?_⟩
        rw [hik, smul_comm, two_zsmul, neg_add]
        exact h.imp (fun h ↦ add_mem h h) fun h ↦ add_mem h h
  · rintro ⟨-, hli, hcone⟩
    refine ⟨fun j _ k ↦ j.2 k, ?_, fun j ↦ ?_⟩
    · rw [Finset.coe_map] at hli
      exact hli.comp_of_image Subtype.val_injective.injOn
    · obtain ⟨n, hn, h⟩ := hcone j.1
      exact ⟨n, hn, by rwa [himg, hroot]⟩

/-- **XXI.3.1.5**: the three conditions on a set of roots are equivalent. -/
theorem isSimpleSystem_tfae [Module.Free ℤ M] [Module.Free ℤ M'] (s : Finset ι) :
    List.TFAE [IsSimpleSystemRat P s, IsSimpleSystemNat P s, IsSimpleSystemUnique P s] := by
  tfae_have 1 → 2 := IsSimpleSystemRat.isSimpleSystemNat
  tfae_have 2 → 3 := IsSimpleSystemNat.isSimpleSystemUnique
  tfae_have 3 → 1 := IsSimpleSystemUnique.isSimpleSystemRat
  tfae_finish

section Rank

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- XXI.3.1.9: if a positive multiple of every root is a sum of elements of `s` or minus such a sum,
and `Card(s) ≤ rgss`, then `s` is linearly independent. The roots of `s` generate a subgroup of
finite index of `Γ₀(R)`, so of rank `rgss`, and `Card(s)` generators of a free group of rank `≥ Card(s)`
are independent. -/
theorem linearIndepOn_of_card_le {s : Finset ι} (hcard : s.card ≤ semisimpleRank P)
    (hcone : ∀ i, ∃ n : ℕ, 0 < n ∧ (n • P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨
      -(n • P.root i) ∈ AddSubmonoid.closure (P.root '' s))) :
    LinearIndepOn ℤ P.root (s : Set ι) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let A : Submodule ℤ M := Submodule.span ℤ (P.root '' s)
  have hcl : (AddSubmonoid.closure (P.root '' s)) ≤ A.toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr fun x hx ↦ Submodule.subset_span hx
  have hroot (i : ι) : ∃ n : ℤ, n ≠ 0 ∧ n • P.root i ∈ A := by
    obtain ⟨n, hn, h | h⟩ := hcone i
    · exact ⟨n, by exact_mod_cast hn.ne', by rw [natCast_zsmul]; exact hcl h⟩
    · refine ⟨n, by exact_mod_cast hn.ne', ?_⟩
      rw [natCast_zsmul, ← neg_neg (n • P.root i)]
      exact A.neg_mem (hcl h)
  choose n hn hnA using hroot
  let N : ℤ := ∏ i, n i
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i
  have hNB (x : M) (hx : x ∈ P.rootSpan ℤ) : N • x ∈ A := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [show N = (∏ j ∈ Finset.univ.erase i, n j) * n i from
        (Finset.prod_erase_mul _ n (Finset.mem_univ i)).symm, mul_smul]
      exact A.smul_mem _ (hnA i)
    | zero => rw [smul_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact A.add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact A.smul_mem a hx
  -- `x ↦ N x` embeds `Γ₀(R)` in `A`
  let f : P.rootSpan ℤ →ₗ[ℤ] A :=
    (N • (P.rootSpan ℤ).subtype).codRestrict A fun x ↦ hNB x.1 x.2
  have hf : Function.Injective f := fun x y hxy ↦ by
    have := congrArg (fun z : A ↦ (z : M)) hxy
    exact Subtype.ext (smul_right_injective M hN this)
  have hrank : semisimpleRank P ≤ Module.finrank ℤ A :=
    LinearMap.finrank_le_finrank_of_injective hf
  let b : s → A := fun j ↦ ⟨P.root j, Submodule.subset_span ⟨j, j.2, rfl⟩⟩
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range b) := by
    rw [← Submodule.span_span_coe_preimage (R := ℤ) (s := P.root '' s)]
    refine Submodule.span_mono fun y hy ↦ ?_
    obtain ⟨j, hj, hjy⟩ := hy
    exact ⟨⟨j, hj⟩, Subtype.ext hjy⟩
  have hli : LinearIndependent ℤ b :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan
      (by rw [Fintype.card_coe]; exact hcard.trans hrank)
  exact hli.map' A.subtype (Submodule.ker_subtype A)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- XXI.3.1.5 (i) gives `Card(Δ) ≤ rgss`. -/
theorem IsSimpleSystemRat.card_le {s : Finset ι} (h : IsSimpleSystemRat P s) :
    s.card ≤ semisimpleRank P := by
  classical
  let b : s → P.rootSpan ℤ := fun j ↦ ⟨P.root j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hli : LinearIndependent ℤ b :=
    LinearIndependent.of_comp (P.rootSpan ℤ).subtype h.2.1
  rw [← Fintype.card_coe]
  exact hli.fintype_card_le_finrank

/-- XXI.3.1.9, condition (i'): the elements of `s` are indivisible, there are at most `rgss` of
them, and a positive multiple of every root is a sum of elements of `s` or minus such a sum. -/
def IsSimpleSystemRatCard (P : RootDatum ι M M') (s : Finset ι) : Prop :=
  (∀ i ∈ s, IsIndivisible P i) ∧ s.card ≤ semisimpleRank P ∧
    ∀ i, ∃ n : ℕ, 0 < n ∧ (n • P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨
      -(n • P.root i) ∈ AddSubmonoid.closure (P.root '' s))

/-- XXI.3.1.9, condition (ii'): there are at most `rgss` elements in `s`, and every root is a sum
of elements of `s` or minus such a sum. -/
def IsSimpleSystemNatCard (P : RootDatum ι M M') (s : Finset ι) : Prop :=
  s.card ≤ semisimpleRank P ∧
    ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' s)

/-- **XXI.3.1.9**: condition (i') is 3.1.5 (i). -/
theorem isSimpleSystemRatCard_iff {s : Finset ι} :
    IsSimpleSystemRatCard P s ↔ IsSimpleSystemRat P s :=
  ⟨fun ⟨hind, hcard, hcone⟩ ↦ ⟨hind, linearIndepOn_of_card_le hcard hcone, hcone⟩,
    fun h ↦ ⟨h.1, h.card_le, h.2.2⟩⟩

/-- **XXI.3.1.9**: condition (ii') is 3.1.5 (ii). -/
theorem isSimpleSystemNatCard_iff [Module.Free ℤ M'] {s : Finset ι} :
    IsSimpleSystemNatCard P s ↔ IsSimpleSystemNat P s := by
  refine ⟨fun ⟨hcard, hsp⟩ ↦ ⟨linearIndepOn_of_card_le hcard fun i ↦ ⟨1, one_pos, ?_⟩, hsp⟩,
    fun h ↦ ⟨(h.isSimpleSystemUnique.isSimpleSystemRat).card_le, h.2⟩⟩
  simpa using hsp i

end Rank

section Base

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- A sum of roots taken from `s` gives, in `M ⊗ ℚ`, a sum of the corresponding roots of the root
system over `ℚ`. -/
lemma exists_mem_closure_rationalRootSystem {s : Set ι} {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' s)) :
    ∃ y ∈ AddSubmonoid.closure ((rationalRootSystem P).root '' s),
      (y : ℚ ⊗[ℤ] M) = (1 : ℚ) ⊗ₜ[ℤ] x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨(rationalRootSystem P).root j,
      AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hj), rfl⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [Submodule.coe_add, ha', hb', TensorProduct.tmul_add]⟩

/-- XXI.3.1.5 and mathlib's bases: for a reduced root datum, a set of roots is the set of simple
roots of a `RootPairing.Base` if and only if it satisfies 3.1.5 (ii). Mathlib's `Base` also asks
for the conditions on the coroots; they follow (3.1.10, from mathlib's `RootPairing.Base.mk'` over
`ℚ`). -/
theorem exists_base_iff [P.IsReduced] (s : Finset ι) :
    (∃ b : P.Base, b.support = s) ↔ IsSimpleSystemNat P s := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.linearIndepOn_root, b.root_mem_or_neg_mem⟩
  rintro ⟨hli, hsp⟩
  have := isReduced_rationalRootSystem (P := P)
  have hliQ : LinearIndepOn ℚ (rationalRootSystem P).root (s : Set ι) := by
    have h1 : LinearIndependent ℚ (TensorProduct.mk ℤ ℚ M 1 ∘ fun j : (s : Set ι) ↦ P.root j) :=
      hli.of_isLocalizedModule ℚ (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1)
    exact LinearIndependent.of_comp (Submodule.subtype _) h1
  have hspQ (i : ι) : (rationalRootSystem P).root i ∈
        AddSubmonoid.closure ((rationalRootSystem P).root '' s) ∨
      -(rationalRootSystem P).root i ∈ AddSubmonoid.closure ((rationalRootSystem P).root '' s) := by
    rcases hsp i with h | h
    · obtain ⟨y, hy, hy'⟩ := exists_mem_closure_rationalRootSystem h
      left
      convert hy
      exact Subtype.ext hy'.symm
    · obtain ⟨y, hy, hy'⟩ := exists_mem_closure_rationalRootSystem h
      right
      convert hy
      apply Subtype.ext
      rw [hy', TensorProduct.tmul_neg]
      rfl
  let bQ := RootPairing.Base.mk' (rationalRootSystem P) (s : Set ι) hliQ hspQ
  have hliQ' : LinearIndepOn ℚ (rationalRootSystem P).coroot (s : Set ι) := by
    have := bQ.linearIndepOn_coroot
    rwa [show (bQ.support : Set ι) = s from Set.Finite.coe_toFinset _] at this
  have hcoQ := (rationalRootSystem P).coroot_mem_or_neg_mem_closure_of_root (s : Set ι) hliQ hspQ
  let g' : Submodule.span ℚ (range (rationalRootPairing P).coroot) →ₗ[ℚ] ℚ ⊗[ℤ] M' :=
    Submodule.subtype _
  have hcoroot {x : Submodule.span ℚ (range (rationalRootPairing P).coroot)}
      (hx : x ∈ AddSubmonoid.closure ((rationalRootSystem P).coroot '' s)) :
      x.1 ∈ AddSubmonoid.closure ((fun y : M' ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' (P.coroot '' s)) := by
    have h : g' x ∈ (AddSubmonoid.closure ((rationalRootSystem P).coroot '' s)).map g' :=
      ⟨x, hx, rfl⟩
    rw [AddMonoidHom.map_mclosure, image_image] at h
    rw [image_image]
    exact h
  -- the fields of `Base`: support, roots and coroots independent, roots and coroots positive
  refine ⟨⟨s, hli, ?_, hsp, fun i ↦ ?_⟩, rfl⟩
  · have h : LinearIndependent ℚ (g' ∘ fun i : (s : Set ι) ↦ (rationalRootSystem P).coroot i) :=
      hliQ'.map' g' (Submodule.ker_subtype _)
    exact LinearIndependent.of_comp (TensorProduct.mk ℤ ℚ M' 1) (h.restrict_scalars' ℤ)
  · refine (hcoQ i).imp (fun h ↦ mem_closure_of_one_tmul (hcoroot h)) fun h ↦
      mem_closure_of_one_tmul ?_
    rw [TensorProduct.tmul_neg]
    exact hcoroot h

/-- XXI.3.1.5 and mathlib's bases: for a reduced root datum, the supports of mathlib's bases are
the sets satisfying any of the three conditions of 3.1.5. -/
theorem exists_base_iff_isSimpleSystemUnique [P.IsReduced] (s : Finset ι) :
    (∃ b : P.Base, b.support = s) ↔ IsSimpleSystemUnique P s :=
  (exists_base_iff s).trans ((isSimpleSystem_tfae (P := P) s).out 2 3)

/-- XXI.3.1.5 and mathlib's bases, with condition (i). -/
theorem exists_base_iff_isSimpleSystemRat [P.IsReduced] (s : Finset ι) :
    (∃ b : P.Base, b.support = s) ↔ IsSimpleSystemRat P s :=
  (exists_base_iff s).trans ((isSimpleSystem_tfae (P := P) s).out 2 1)

/-- XXI.3.1.10 for reduced data: if `Δ` is a system of simple roots, `Δ^*` is a system of simple
coroots (a system of simple roots of the dual datum). SGA's statement for any datum is about
`ind(Δ^*)`. -/
theorem IsSimpleSystemNat.flip [P.IsReduced] {s : Finset ι} (h : IsSimpleSystemNat P s) :
    IsSimpleSystemNat P.flip s := by
  obtain ⟨b, rfl⟩ := (exists_base_iff s).mpr h
  exact ⟨b.linearIndepOn_coroot, b.coroot_mem_or_neg_mem⟩

open Classical in
/-- For a root `α`: the index of `2 α` if `2 α` is a root, and the index of `α` otherwise. Its coroot
is the indivisible coroot positively proportional to `α^*` (2.1.1: `(2 α)^* = α^* / 2`). -/
noncomputable def indCorootIndex (P : RootDatum ι M M') (i : ι) : ι :=
  if h : ∃ k, P.root k = (2 : ℤ) • P.root i then h.choose else i

omit [Module.Finite ℤ M] [Module.Finite ℤ M'] in
lemma indCorootIndex_cases (i : ι) :
    (P.root (indCorootIndex P i) = (2 : ℤ) • P.root i ∧
      P.coroot i = (2 : ℤ) • P.coroot (indCorootIndex P i)) ∨
    (indCorootIndex P i = i ∧ ∀ k, P.root k ≠ (2 : ℤ) • P.root i) := by
  unfold indCorootIndex
  split_ifs with h
  · left
    have hk := h.choose_spec
    refine ⟨hk, ?_⟩
    have := smul_coroot_eq_of_smul_root_eq (P := P) (i := h.choose) (j := i) (a := 1) (b := 2)
      two_ne_zero (by rw [one_smul, hk])
    rw [one_smul] at this
    exact this.symm
  · right
    push Not at h
    exact ⟨rfl, h⟩

/-- XXI.3.1.10: if `Δ` is a system of simple roots, `ind(Δ^*)` is a system of simple coroots (a
system of simple roots of the dual datum). Here `ind(Δ^*)` consists of the coroots of
`indCorootIndex α`, `α ∈ Δ`: `α^*`, or `(2 α)^* = α^* / 2` if `2 α` is a root. -/
theorem IsSimpleSystemNat.indCoroot [DecidableEq ι] {s : Finset ι} (h : IsSimpleSystemNat P s) :
    IsSimpleSystemNat P.flip (s.image (indCorootIndex P)) := by
  classical
  have hrat : IsSimpleSystemRat P s := ((isSimpleSystem_tfae (P := P) s).out 2 1).mp h
  have hind := hrat.1
  -- `Δ` in the root datum of the indivisible roots, which is reduced
  let t : Finset {i | IsIndivisible P i} := s.subtype fun i ↦ IsIndivisible P i
  have ht : t.map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hind
  have := isReduced_indivisibleDatum P
  have htQ : IsSimpleSystemNat (indivisibleDatum P) t :=
    ((isSimpleSystem_tfae (P := indivisibleDatum P) t).out 1 2).mp
      (isSimpleSystemRat_indivisibleDatum_iff.mpr (ht ▸ hrat))
  obtain ⟨b, hb⟩ := (exists_base_iff t).mpr htQ
  have hcimg : (indivisibleDatum P).coroot '' (t : Set {i | IsIndivisible P i}) =
      P.coroot '' (s : Set ι) := by
    rw [← ht, Finset.coe_map, image_image]
    rfl
  -- the coroots of `Δ` are independent, and every coroot of an indivisible root is in `±ℕ Δ^*`
  have hcli : LinearIndepOn ℤ P.coroot (s : Set ι) := by
    have h1 := b.linearIndepOn_coroot
    rw [hb] at h1
    rw [← ht, Finset.coe_map]
    exact LinearIndepOn.image_of_comp Subtype.val P.coroot h1
  have hccone (j : ι) (hj : IsIndivisible P j) :
      P.coroot j ∈ AddSubmonoid.closure (P.coroot '' s) ∨
        -P.coroot j ∈ AddSubmonoid.closure (P.coroot '' s) := by
    have h1 := b.coroot_mem_or_neg_mem ⟨j, hj⟩
    rw [hb, hcimg] at h1
    exact h1
  -- `σ = indCorootIndex`
  have hcases (k : ι) := indCorootIndex_cases (P := P) k
  set σ := indCorootIndex P with hσ
  have hσs (i : ι) (hi : i ∈ s) : σ i ∈ s.image σ := Finset.mem_image_of_mem σ hi
  have hσinj : InjOn σ (s : Set ι) := by
    intro i hi j hj hij
    have hroot (k : ι) : P.root (σ k) = (2 : ℤ) • P.root k ∨ P.root (σ k) = P.root k := by
      rcases hcases k with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact .inl h1
      · exact .inr (by rw [h1])
    have e : P.root (σ i) = P.root (σ j) := by rw [hij]
    rcases hroot i with hi' | hi' <;> rcases hroot j with hj' | hj' <;> rw [hi', hj'] at e
    · exact P.root.injective (smul_right_injective M two_ne_zero e)
    · exact absurd e.symm (hind j hj i)
    · exact absurd e (hind i hi j)
    · exact P.root.injective e
  -- `2 σ(α)^*` is `α^*` or `2 α^*`
  have he (i : ι) : ∃ e : ℤ, 0 < e ∧ (2 : ℤ) • P.coroot (σ i) = e • P.coroot i := by
    rcases hcases i with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact ⟨1, one_pos, by rw [one_smul, h1]⟩
    · exact ⟨2, two_pos, by rw [h1]⟩
  choose e he0 he using he
  -- `α^*` is in `ℕ ind(Δ^*)`
  have hsub : AddSubmonoid.closure (P.coroot '' s) ≤
      AddSubmonoid.closure (P.coroot '' (s.image σ : Set ι)) := by
    refine AddSubmonoid.closure_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    have hm : P.coroot (σ i) ∈ AddSubmonoid.closure (P.coroot '' (s.image σ : Set ι)) :=
      AddSubmonoid.subset_closure ⟨σ i, by simpa using ⟨i, hi, rfl⟩, rfl⟩
    rcases hcases i with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [SetLike.mem_coe, h1, two_zsmul]
      exact add_mem hm hm
    · rw [← h1]
      exact hm
  have hrat' : IsSimpleSystemRat P.flip (s.image σ) := by
    refine ⟨fun k hk ↦ ?_, ?_, fun m ↦ ?_⟩
    · -- indivisibility of `σ(α)^*`
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      intro m hm
      -- `hm : σ(α)^* = 2 m^*`, so `m = 2 σ(α)`
      have h2 := smul_coroot_eq_of_smul_root_eq (P := P.flip) (i := σ i) (j := m) (a := 1) (b := 2)
        two_ne_zero (by rw [one_smul]; exact hm)
      rw [one_smul] at h2
      change (2 : ℤ) • P.root (σ i) = P.root m at h2
      rcases hcases i with ⟨h1, -⟩ | ⟨h1, h3⟩
      · -- `m = 4 α`
        rw [h1, smul_smul] at h2
        have key (c : ℤ) (hc : c ≠ 2 * 2) (e1 : P.root m = c • P.root i) : False := by
          rw [e1, ← sub_eq_zero, ← sub_smul] at h2
          rcases smul_eq_zero.mp h2 with h0 | h0
          · exact hc (by linarith)
          · exact P.ne_zero i h0
        rcases (hind i hi).cases (not_linearIndependent_of_smul_eq (a := 1) (b := 2 * 2)
            (by norm_num) (by rw [one_smul, h2])) with e1 | e1 | e1 | e1
        · exact key 1 (by norm_num) (by rw [e1, one_smul])
        · exact key (-1) (by norm_num) (by rw [e1, neg_smul, one_smul])
        · exact key 2 (by norm_num) e1
        · exact key (-2) (by norm_num) e1
      · rw [h1] at h2
        exact h3 m h2.symm
    · -- independence
      have hli2 : LinearIndepOn ℤ (P.coroot ∘ σ) (s : Set ι) := by
        have hv : LinearIndependent ℤ (fun j : s ↦ P.coroot j) := hcli
        change LinearIndependent ℤ (fun j : s ↦ P.coroot (σ j))
        rw [Fintype.linearIndependent_iff] at hv ⊢
        intro g hg i
        have key : ∑ j : s, (g j * e j) • P.coroot j = 0 := by
          have h2 := congrArg (fun x ↦ (2 : ℤ) • x) hg
          simp only [smul_zero, Finset.smul_sum, smul_comm (2 : ℤ) (g _), he] at h2
          simpa only [mul_smul] using h2
        have := hv _ key i
        rcases mul_eq_zero.mp this with h0 | h0
        · exact h0
        · exact absurd h0 (he0 i).ne'
      rw [Finset.coe_image]
      exact LinearIndepOn.image_of_comp σ P.coroot hli2
    · -- every coroot has a positive multiple in `±ℕ ind(Δ^*)`
      rcases isIndivisible_or_exists (P := P) m with hm | ⟨k, hk, hmk⟩
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul]
        exact (hccone m hm).imp (fun h ↦ hsub h) fun h ↦ hsub h
      · -- `m = 2 k`, so `2 m^* = k^*`
        have h2 := smul_coroot_eq_of_smul_root_eq (P := P) (i := m) (j := k) (a := 1) (b := 2)
          two_ne_zero (by rw [one_smul, hmk])
        rw [one_smul] at h2
        refine ⟨2, two_pos, ?_⟩
        change (2 : ℕ) • P.coroot m ∈ _ ∨ -((2 : ℕ) • P.coroot m) ∈ _
        rw [← natCast_zsmul, Nat.cast_ofNat, h2]
        exact (hccone k hk).imp (fun h ↦ hsub h) fun h ↦ hsub h
  exact ((isSimpleSystem_tfae (P := P.flip) _).out 1 2).mp hrat'

end Base

end SGA.SGA3.ExposeXXI
