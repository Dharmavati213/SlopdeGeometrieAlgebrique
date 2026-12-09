/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.ProportionalCoroots
import SGA.SGA3.ExposeXXI.Decomposition
import SGA.SGA3.ExposeXXI.IndivisibleRoots

/-!
# SGA 3, Exposé XXI, 7.2.4: lengths in a root datum that is not reduced

* `ell_eq_two_mul_of_two_smul_root`: if `α` and `2 α` are roots and `β` is a root, not proportional
  to `α` and not orthogonal to it, then `ℓ(β) = 2 ℓ(α)`. (`(β, α^*) = 2 (β, (2α)^*)` is even, and
  the bound of 2.3.1 leaves `(β, α^*) = ±2`, `(α, β^*) = ±1`.)
* `pairing_eq_zero_of_two_smul_root` (7.2.4): two non-proportional roots `α`, `β` such that `2 α`
  and `2 β` are roots are orthogonal. In an irreducible datum that is not reduced, these are the
  roots of `R₁` (`ell_eq_iff_exists_two_smul`), so this is SGA's "two non-proportional roots of
  `R₁` are orthogonal".
* The rest of 7.2.4, for an irreducible datum with `2 α₀` a root: the lengths are `ℓ(α₀)`,
  `2 ℓ(α₀)` and `4 ℓ(α₀)` (`ell_cases_of_two_smul_root`); `R₁` is the set of roots whose double is
  a root (`ell_eq_iff_exists_two_smul`), `R₄ = 2 R₁` (`ell_eq_four_mul_iff`) and
  `ind(R) = R₁ ∪ R₂` (`isIndivisible_iff_ell_ne`); if `rgss > 1`, the length `2 ℓ(α₀)` occurs
  (`exists_ell_eq_two_mul`), so `long(R) = {1, 2, 4}`. The key step
  (`ell_cases_of_isIndivisible`): a conjugate of an indivisible root is not orthogonal to `α₀`
  (`exists_pairing_ne_zero_of_isIrreducibleDatum`, Decomposition's `exists_pairing_ne_zero` without
  "reduced": the roots in the saturation of the span of an orbit form a splitting). The converse
  of 7.2.4 (constructing `R ∪ 2 R₁`) is not formalized.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M']

/-- XXI.7.2.4: if `α` and `2 α` are roots and `β` is not proportional to `α` and not orthogonal to
it, then `ℓ(β) = 2 ℓ(α)`. -/
theorem ell_eq_two_mul_of_two_smul_root [Fintype ι] {i j k : ι}
    (hk : P.root k = (2 : ℤ) • P.root i) (hij : LinearIndependent ℤ ![P.root i, P.root j])
    (h0 : P.pairing j i ≠ 0) :
    P.RootForm (P.root j) (P.root j) = 2 * P.RootForm (P.root i) (P.root i) := by
  -- `2 (2α)^* = α^*`
  have hck : (2 : ℤ) • P.coroot k = P.coroot i := by
    have := smul_coroot_eq_of_smul_root_eq (P := P) (i := k) (j := i) (a := 1) (b := 2)
      two_ne_zero (by rw [one_smul, hk])
    rwa [one_smul] at this
  -- so `(β, α^*) = 2 (β, (2α)^*)`
  have hji : P.pairing j i = 2 * P.pairing j k := by
    rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing, ← hck,
      map_zsmul, smul_eq_mul]
  have h1 := pairing_mul_pairing_mem' (P := P) i j hij (fun h ↦ h0 (P.pairing_eq_zero_iff.mp h))
  have hl := ell_mul_pairing (P := P) i j
  have hpos := ell_root_pos P i
  have hpos' := ell_root_pos P j
  rw [hji] at h1 hl
  obtain ⟨h1, h2⟩ := h1
  -- `(α, β^*) (β, α^*) = 2 (α, β^*) (β, (2α)^*) ∈ [1, 3]`, so it is `2`
  have hprod : P.pairing i j * P.pairing j k = 1 := by nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h
  · have h' : P.pairing j k = 1 := by rw [h, one_mul] at hprod; exact hprod
    rw [h, h'] at hl
    linarith
  · have h' : P.pairing j k = -1 := by rw [h] at hprod; linarith
    rw [h, h'] at hl
    linarith

/-- **XXI.7.2.4**: two non-proportional roots `α`, `β` such that `2 α` and `2 β` are roots are
orthogonal. -/
theorem pairing_eq_zero_of_two_smul_root [Fintype ι] {i j k l : ι}
    (hk : P.root k = (2 : ℤ) • P.root i) (hl : P.root l = (2 : ℤ) • P.root j)
    (hij : LinearIndependent ℤ ![P.root i, P.root j]) : P.pairing j i = 0 := by
  by_contra h0
  have h1 := ell_eq_two_mul_of_two_smul_root hk hij h0
  have hji : LinearIndependent ℤ ![P.root j, P.root i] := by
    rw [LinearIndependent.pair_iff] at hij ⊢
    intro s t hst
    obtain ⟨h1, h2⟩ := hij t s (by rw [add_comm]; exact hst)
    exact ⟨h2, h1⟩
  have h2 := ell_eq_two_mul_of_two_smul_root hl hji
    (fun h ↦ h0 (P.pairing_eq_zero_iff.mp h))
  have := ell_root_pos P i
  linarith

section Irreducible

open Set

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Finite ι]

/-- In an irreducible root datum, reduced or not, for any two roots `α`, `β`, some conjugate of
`β` is not orthogonal to `α`. (The roots in the saturation `U` of the span of the conjugates of `β`
form a splitting: a root not in `U` is orthogonal to `U`.) -/
lemma exists_pairing_ne_zero_of_isIrreducibleDatum (hP : IsIrreducibleDatum P) (i j : ι) :
    ∃ w ∈ P.weylGroup, P.pairing (w.indexEquiv j) i ≠ 0 := by
  by_contra! hall
  let H : Submodule ℤ M := Submodule.span ℤ {x | ∃ w ∈ P.weylGroup, x = w • P.root j}
  have hstab (k : ι) (x : M) (hx : x ∈ H) : P.reflection k x ∈ H := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact Submodule.subset_span ⟨RootPairing.Equiv.reflection P k * w,
        mul_mem (P.reflection_mem_weylGroup k) hw,
        by rw [mul_smul, RootPairing.Equiv.reflection_smul]⟩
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
  -- the saturation of `H`
  let U : Set M := {x | ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ H}
  have hkey (x : M) (hx : x ∈ U) (k : ι) (hk : P.toLinearMap x (P.coroot k) ≠ 0) :
      P.root k ∈ U := by
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨n * P.toLinearMap x (P.coroot k), mul_ne_zero hn hk, ?_⟩
    have h1 := hstab k _ hnx
    have h3 : P.reflection k (n • x) = n • x - (n * P.toLinearMap x (P.coroot k)) • P.root k := by
      rw [map_smul, RootPairing.reflection_apply, smul_sub, mul_smul]
      rfl
    have h2 : (n * P.toLinearMap x (P.coroot k)) • P.root k =
        n • x - P.reflection k (n • x) := by rw [h3]; abel
    rw [h2]
    exact sub_mem hnx h1
  let s : Set ι := {k | P.root k ∈ U}
  have hs : IsSplitting P s :=
    { isClosedSet := fun k l m hk hl hm ↦ by
        obtain ⟨n, hn, hnk⟩ := hk
        obtain ⟨n', hn', hnl⟩ := hl
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        rw [hm, smul_add, mul_comm n n', mul_smul, mul_comm, mul_smul]
        exact add_mem (H.smul_mem _ hnk) (H.smul_mem _ hnl)
      isClosedSet_compl := fun k l m hk hl hm hmU ↦ by
        have hk0 : P.pairing k m = 0 := by
          by_contra h0
          exact hk (hkey _ hmU k (pairing_ne_zero_symm h0))
        have hl0 : P.pairing l m = 0 := by
          by_contra h0
          exact hl (hkey _ hmU l (pairing_ne_zero_symm h0))
        have h2 : P.pairing m m = P.pairing k m + P.pairing l m := by
          rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing,
            ← RootPairing.root_coroot_eq_pairing, hm, map_add, LinearMap.add_apply]
        rw [hk0, hl0, add_zero, RootPairing.pairing_same] at h2
        exact two_ne_zero h2
      isSymmetricSet := fun k hk ↦ by
        obtain ⟨n, hn, hnk⟩ := hk
        refine ⟨n, hn, ?_⟩
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, smul_neg]
        exact H.neg_mem hnk }
  rcases hP s hs with h | h
  · have : j ∈ s := ⟨1, one_ne_zero, by
      rw [one_smul]
      exact Submodule.subset_span ⟨1, one_mem _, (one_smul _ _).symm⟩⟩
    rw [h] at this
    exact this
  · have : i ∈ s := h ▸ mem_univ i
    obtain ⟨n, hn, hni⟩ := this
    have e := hzero _ hni
    rw [map_smul, LinearMap.smul_apply, P.root_coroot_two, smul_eq_mul] at e
    omega


section Lengths

variable [Fintype ι] [Module.Free ℤ M] [Module.Free ℤ M']

variable (P) in
/-- The length `ℓ(α) = (α, α)` of a root (for the invariant form `RootForm`). -/
noncomputable abbrev rootLength (k : ι) : ℤ := P.RootForm (P.root k) (P.root k)

omit [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M'] in
lemma ell_of_root_eq_neg {j k : ι} (h : P.root k = -P.root j) :
    rootLength P k = rootLength P j := by
  simp [rootLength, h]

omit [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M'] in
lemma ell_of_root_eq_two_smul {j k : ι} (h : P.root k = (2 : ℤ) • P.root j) :
    rootLength P k = 4 * rootLength P j := by
  simp only [rootLength, h, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- A root whose double is a root is indivisible. -/
lemma isIndivisible_of_two_smul {j k : ι} (h : P.root k = (2 : ℤ) • P.root j) :
    IsIndivisible P j := by
  rcases isIndivisible_or_exists (P := P) j with hj | ⟨m, hm, hjm⟩
  · exact hj
  · exfalso
    have hk4 : P.root k = (4 : ℤ) • P.root m := by rw [h, hjm, smul_smul]; norm_num
    have hlin : ¬ LinearIndependent ℤ ![P.root m, P.root k] :=
      not_linearIndependent_of_smul_eq (a := 1) (b := 4) (by norm_num) (by rw [one_smul, hk4])
    have hne := P.ne_zero m
    have key (c : ℤ) (hc : (4 - c) • P.root m = 0) (hc' : 4 - c ≠ 0) : False :=
      hne ((smul_eq_zero.mp hc).resolve_left hc')
    rcases hm.cases hlin with e | e | e | e
    · exact key 1 (by rw [sub_smul, one_smul, ← hk4, e, sub_self]) (by norm_num)
    · exact key (-1) (by rw [sub_smul, neg_smul, one_smul, ← hk4, e, sub_self]) (by norm_num)
    · exact key 2 (by rw [sub_smul, ← hk4, e, sub_self]) (by norm_num)
    · exact key (-2) (by rw [sub_smul, ← hk4, e, sub_self]) (by norm_num)

variable (hP : IsIrreducibleDatum P) {i₀ k₀ : ι} (hk₀ : P.root k₀ = (2 : ℤ) • P.root i₀)
include hP hk₀

/-- **XXI 7.2.4**, the key step: in an irreducible datum which is not reduced, with `2 α₀` a root,
an indivisible root `β` has length `ℓ(α₀)`, and then `2 β` is a root, or length `2 ℓ(α₀)`, and then
`2 β` is not a root. Some conjugate of `β` is not orthogonal to `α₀`
(`exists_pairing_ne_zero_of_isIrreducibleDatum`); if it is not proportional to `α₀`, it has length
`2 ℓ(α₀)` (`ell_eq_two_mul_of_two_smul_root`). -/
lemma ell_cases_of_isIndivisible {j : ι} (hj : IsIndivisible P j) :
    ((rootLength P j) = rootLength P i₀ ∧ ∃ k, P.root k = (2 : ℤ) • P.root j) ∨
      ((rootLength P j) = 2 * rootLength P i₀ ∧ ∀ k, P.root k ≠ (2 : ℤ) • P.root j) := by
  obtain ⟨w, hw, hpair⟩ := exists_pairing_ne_zero_of_isIrreducibleDatum hP i₀ j
  set γ := w.indexEquiv j
  have hγ : P.root γ = w • P.root j := RootPairing.Equiv.root_indexEquiv_eq_smul (P := P) j w
  have hℓ : (rootLength P γ) = rootLength P j := ell_indexEquiv hw j
  have hpos := ell_root_pos P i₀
  -- doubles move along `w`
  have hdouble (k : ι) (hk : P.root k = (2 : ℤ) • P.root j) :
      P.root (w.indexEquiv k) = (2 : ℤ) • P.root γ := by
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, hk, hγ, smul_comm]
  by_cases hlin : LinearIndependent ℤ ![P.root i₀, P.root γ]
  · have h2 := ell_eq_two_mul_of_two_smul_root hk₀ hlin hpair
    refine Or.inr ⟨hℓ ▸ h2, fun k hk ↦ ?_⟩
    -- otherwise `ℓ(α₀) = 2 ℓ(γ) = 4 ℓ(α₀)`
    have hlin' : LinearIndependent ℤ ![P.root γ, P.root i₀] := by
      rw [LinearIndependent.pair_iff] at hlin ⊢
      exact fun s t hst ↦ (hlin t s (by rw [add_comm]; exact hst)).symm
    have h3 := ell_eq_two_mul_of_two_smul_root (hdouble k hk) hlin'
      (pairing_ne_zero_symm hpair)
    rw [h2] at h3
    linarith
  · -- `γ` and `α₀` are proportional and indivisible, so `γ = ± α₀`
    have hγind : IsIndivisible P γ := by
      intro m hm
      refine hj (w⁻¹.indexEquiv m) ?_
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul]
      have : P.root j = w⁻¹ • P.root γ := by rw [hγ, inv_smul_smul]
      rw [this, hm, smul_comm]
    have hi₀ind : IsIndivisible P i₀ := isIndivisible_of_two_smul hk₀
    have hj' : P.root j = w⁻¹ • P.root γ := by rw [hγ, inv_smul_smul]
    rcases hi₀ind.cases hlin with e | e | e | e
    · refine Or.inl ⟨by rw [← hℓ]; simp only [rootLength, e], w⁻¹.indexEquiv k₀, ?_⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, hk₀, smul_comm, ← e, ← hj']
    · refine Or.inl ⟨by rw [← hℓ]; exact ell_of_root_eq_neg e,
        w⁻¹.indexEquiv (P.reflectionPerm k₀ k₀), ?_⟩
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, P.root_reflectionPerm,
        P.reflection_apply_self, hk₀, ← smul_neg, ← e, smul_comm, ← hj']
    · exact absurd e (hγind i₀)
    · refine absurd ?_ (hγind (P.reflectionPerm i₀ i₀))
      rw [e, P.root_reflectionPerm, P.reflection_apply_self, smul_neg, neg_smul]


/-- A divisible root `2 β` has length `4 ℓ(α₀)`, with `ℓ(β) = ℓ(α₀)`. -/
lemma ell_of_divisible {j m : ι} (hm : IsIndivisible P m) (hjm : P.root j = (2 : ℤ) • P.root m) :
    rootLength P m = rootLength P i₀ ∧ rootLength P j = 4 * rootLength P i₀ := by
  rcases ell_cases_of_isIndivisible hP hk₀ hm with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨h, by rw [ell_of_root_eq_two_smul hjm, h]⟩
  · exact absurd hjm (h j)

/-- **XXI 7.2.4**: in an irreducible root datum which is not reduced (`2 α₀` is a root), the
lengths of the roots are `ℓ(α₀)`, `2 ℓ(α₀)` and `4 ℓ(α₀)`: `long(R) ⊆ {1, 2, 4}`. -/
theorem ell_cases_of_two_smul_root (j : ι) :
    rootLength P j = rootLength P i₀ ∨ rootLength P j = 2 * rootLength P i₀ ∨
      rootLength P j = 4 * rootLength P i₀ := by
  rcases isIndivisible_or_exists (P := P) j with hj | ⟨m, hm, hjm⟩
  · rcases ell_cases_of_isIndivisible hP hk₀ hj with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (ell_of_divisible hP hk₀ hm hjm).2)

/-- **XXI 7.2.4**: `R₁ = long⁻¹(1)` is the set of roots `α` such that `2 α` is a root. -/
theorem ell_eq_iff_exists_two_smul (j : ι) :
    rootLength P j = rootLength P i₀ ↔ ∃ k, P.root k = (2 : ℤ) • P.root j := by
  have hpos := ell_root_pos P i₀
  constructor
  · intro h
    rcases isIndivisible_or_exists (P := P) j with hj | ⟨m, hm, hjm⟩
    · rcases ell_cases_of_isIndivisible hP hk₀ hj with ⟨-, hk⟩ | ⟨h', -⟩
      · exact hk
      · rw [h] at h'
        linarith
    · have := (ell_of_divisible hP hk₀ hm hjm).2
      rw [h] at this
      linarith
  · rintro ⟨k, hk⟩
    rcases ell_cases_of_isIndivisible hP hk₀ (isIndivisible_of_two_smul hk) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd hk (h k)

/-- **XXI 7.2.4**: `R₄ = long⁻¹(4) = 2 R₁`. -/
theorem ell_eq_four_mul_iff (j : ι) : rootLength P j = 4 * rootLength P i₀ ↔
    ∃ m, P.root j = (2 : ℤ) • P.root m ∧ rootLength P m = rootLength P i₀ := by
  have hpos := ell_root_pos P i₀
  constructor
  · intro h
    rcases isIndivisible_or_exists (P := P) j with hj | ⟨m, hm, hjm⟩
    · rcases ell_cases_of_isIndivisible hP hk₀ hj with ⟨h', -⟩ | ⟨h', -⟩ <;>
      · rw [h] at h'
        linarith
    · exact ⟨m, hjm, (ell_of_divisible hP hk₀ hm hjm).1⟩
  · rintro ⟨m, hjm, hm⟩
    rw [ell_of_root_eq_two_smul hjm, hm]

/-- **XXI 7.2.4**: `ind(R) = R₁ ∪ R₂`: a root is indivisible iff its length is not `4 ℓ(α₀)`. -/
theorem isIndivisible_iff_ell_ne (j : ι) :
    IsIndivisible P j ↔ rootLength P j ≠ 4 * rootLength P i₀ := by
  have hpos := ell_root_pos P i₀
  constructor
  · intro hj h
    rcases ell_cases_of_isIndivisible hP hk₀ hj with ⟨h', -⟩ | ⟨h', -⟩ <;>
    · rw [h] at h'
      linarith
  · intro h
    rcases isIndivisible_or_exists (P := P) j with hj | ⟨m, hm, hjm⟩
    · exact hj
    · exact absurd (ell_of_divisible hP hk₀ hm hjm).2 h

/-- **XXI 7.2.4**: if moreover `rgss(𝓡) > 1`, some root has length `2 ℓ(α₀)`, so that
`long(R) = {1, 2, 4}`. Otherwise every root not proportional to `α₀` would be orthogonal to it, and
the roots proportional to `α₀` would form a splitting. -/
theorem exists_ell_eq_two_mul (h : 1 < semisimpleRank P) :
    ∃ j, rootLength P j = 2 * rootLength P i₀ := by
  by_contra! hno
  have hi₀ : IsIndivisible P i₀ := isIndivisible_of_two_smul hk₀
  -- "proportional to `α₀`" means "an integral multiple of `α₀`"
  have hprop (k : ι) : ¬ LinearIndependent ℤ ![P.root i₀, P.root k] ↔
      ∃ n : ℤ, P.root k = n • P.root i₀ := by
    constructor
    · intro hk
      rcases hi₀.cases hk with e | e | e | e
      · exact ⟨1, by rw [e, one_smul]⟩
      · exact ⟨-1, by rw [e, neg_smul, one_smul]⟩
      · exact ⟨2, e⟩
      · exact ⟨-2, e⟩
    · rintro ⟨n, hn⟩
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hn
        exact P.ne_zero k hn
      exact not_linearIndependent_of_smul_eq (a := 1) (b := n) hn0 (by rw [one_smul, hn])
  -- a root which is not proportional to `α₀` is orthogonal to it
  have horth (j : ι) (hj : LinearIndependent ℤ ![P.root i₀, P.root j]) : P.pairing j i₀ = 0 := by
    rcases isIndivisible_or_exists (P := P) j with hj' | ⟨m, hm, hjm⟩
    · rcases ell_cases_of_isIndivisible hP hk₀ hj' with ⟨-, k, hk⟩ | ⟨h', -⟩
      · exact pairing_eq_zero_of_two_smul_root hk₀ hk hj
      · exact absurd h' (hno j)
    · have hlm : LinearIndependent ℤ ![P.root i₀, P.root m] := by
        by_contra hlm
        obtain ⟨n, hn⟩ := (hprop m).1 hlm
        exact ((hprop j).2 ⟨2 * n, by rw [hjm, hn, smul_smul]⟩) hj
      rcases ell_cases_of_isIndivisible hP hk₀ hm with ⟨-, k, hk⟩ | ⟨h', -⟩
      · have h0 := pairing_eq_zero_of_two_smul_root hk₀ hk hlm
        rw [← RootPairing.root_coroot_eq_pairing, hjm, map_zsmul, LinearMap.smul_apply,
          RootPairing.root_coroot_eq_pairing, h0, smul_zero]
      · exact absurd h' (hno m)
  -- the roots proportional to `α₀` form a splitting
  let s : Set ι := {k | ∃ n : ℤ, P.root k = n • P.root i₀}
  have hs : IsSplitting P s :=
    { isClosedSet := fun k l m ⟨a, ha⟩ ⟨b, hb⟩ hm ↦ ⟨a + b, by rw [hm, ha, hb, add_smul]⟩
      isClosedSet_compl := fun k l m hk hl hm ⟨n, hn⟩ ↦ by
        have hk' := horth k (by_contra fun h ↦ hk ((hprop k).1 h))
        have hl' := horth l (by_contra fun h ↦ hl ((hprop l).1 h))
        have e : P.pairing m i₀ = P.pairing k i₀ + P.pairing l i₀ := by
          rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing,
            ← RootPairing.root_coroot_eq_pairing, hm, map_add, LinearMap.add_apply]
        rw [hk', hl', add_zero, ← RootPairing.root_coroot_eq_pairing, hn, map_zsmul,
          LinearMap.smul_apply, RootPairing.root_coroot_two, smul_eq_mul] at e
        have : n = 0 := by omega
        rw [this, zero_smul] at hn
        exact P.ne_zero m hn
      isSymmetricSet := fun k ⟨n, hn⟩ ↦ ⟨-n, by
        rw [P.root_reflectionPerm, P.reflection_apply_self, hn, neg_smul]⟩ }
  rcases hP s hs with h | h
  · have : i₀ ∈ s := ⟨1, by rw [one_smul]⟩
    rw [h] at this
    exact this
  · have hle : P.rootSpan ℤ ≤ Submodule.span ℤ {P.root i₀} := by
      rw [RootPairing.rootSpan, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨n, hn⟩ : k ∈ s := h ▸ mem_univ k
      rw [hn]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 : semisimpleRank P ≤ 1 := by
      refine (Submodule.finrank_mono hle).trans ?_
      have := finrank_span_le_card (R := ℤ) ({P.root i₀} : Set M)
      simpa using this
    omega


end Lengths


end Irreducible

end SGA.SGA3.ExposeXXI
