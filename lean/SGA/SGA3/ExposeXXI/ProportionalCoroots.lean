/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.IndivisibleRoots
import SGA.SGA3.ExposeXXI.SimpleRoots

/-!
# SGA 3, Exposé XXI, 2.1.1 and 2.1.2: the coroots of proportional roots

* `smul_coroot_eq_of_smul_root_eq` (2.1.1, the formula `α^* = k⁻¹ β^*`): if `a α = b β` with
  `a, b` integers and `b ≠ 0`, then `b α^* = a β^*`. Mathlib has the case `a = 1`
  (`RootPairing.smul_coroot_eq_of_root_eq_smul`).
* `range_root_coroot_of_semisimpleRank_eq_one` (2.1.2, with the coroots): a root datum of
  semisimple rank one is of type `A₁` (roots `±α`, coroots `±α^*`) or of type `A₁'` (roots `±α`,
  `±2α`, coroots `±α^*`, `±α^*/2`, where `α^*/2` is the coroot of `2α`).
* `coroot_image_indivisible_ne` (2.1.7): if the datum is not reduced, `ind(R)^* ≠ ind(R^*)`.
* `isPos_flip_iff`, `positive_flip` (3.2.12, the coroots): `𝒫(Δ^*) = 𝒫(Δ)^*`.
* `IsPositiveSystem.flip` (3.2.4): `R₊^*` is a system of positive coroots.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

/-- If two roots are equal, so are their coroots; if they are opposite, so are their coroots. -/
lemma coroot_eq_of_root_eq {i j : ι} (h : P.root i = P.root j) : P.coroot i = P.coroot j := by
  rw [P.root.injective h]

lemma coroot_eq_neg_of_root_eq_neg {i j : ι} (h : P.root i = -P.root j) :
    P.coroot i = -P.coroot j := by
  have h' : P.root i = P.root (P.reflectionPerm j j) := by
    rw [P.root_reflectionPerm, P.reflection_apply_self, h]
  rw [coroot_eq_of_root_eq h', P.coroot_reflectionPerm, P.coreflection_apply_self]

variable [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M']

/-- **XXI.2.1.1**, the formula `α^* = k⁻¹ β^*`: if `a α = b β` for integers `a, b` with `b ≠ 0`
(then `a ≠ 0` too, and `α = k β` with `k = b / a`), then `b α^* = a β^*`. -/
theorem smul_coroot_eq_of_smul_root_eq {i j : ι} {a b : ℤ} (hb : b ≠ 0)
    (h : a • P.root i = b • P.root j) : b • P.coroot i = a • P.coroot j := by
  have : IsAddTorsionFree M := .of_isTorsionFree ℤ M
  have : IsAddTorsionFree M' := .of_isTorsionFree ℤ M'
  have hdep : ¬ LinearIndependent ℤ ![P.root j, P.root i] :=
    not_linearIndependent_of_smul_eq hb h
  -- `t • root j = root i` gives `t • coroot i = coroot j`, and then cancel
  have key (t : ℤ) (ht : P.root i = t • P.root j) : b • P.coroot i = a • P.coroot j := by
    have h₁ : t • P.coroot i = P.coroot j := RootPairing.smul_coroot_eq_of_root_eq_smul j i t ht
    have h₂ : (a * t - b) • P.root j = 0 := by
      rw [sub_smul, mul_smul, ← ht, h, sub_self]
    have hab : b = a * t := by
      have := (smul_eq_zero.mp h₂).resolve_right (P.ne_zero j)
      omega
    rw [hab, ← h₁, smul_smul, mul_comm]
  have key' (t : ℤ) (ht : P.root j = t • P.root i) : b • P.coroot i = a • P.coroot j := by
    have h₁ : t • P.coroot j = P.coroot i := RootPairing.smul_coroot_eq_of_root_eq_smul i j t ht
    have h₂ : (a - b * t) • P.root i = 0 := by
      rw [sub_smul, mul_smul, ← ht, h, sub_self]
    have hab : a = b * t := by
      have := (smul_eq_zero.mp h₂).resolve_right (P.ne_zero i)
      omega
    rw [hab, ← h₁, smul_smul, mul_comm]
  rcases proportional_cases j i hdep with e | e | e | e | e | e
  · exact key' 1 (by rw [e, one_smul])
  · exact key' (-1) (by rw [e, neg_smul, one_smul])
  · exact key' 2 e
  · exact key' (-2) e
  · exact key 2 e
  · exact key (-2) e

/-- **XXI.2.1.2**, with the coroots. A root datum of semisimple rank one is of type `A₁`: the roots
are `α, -α` and the coroots `α^*, -α^*`; or of type `A₁'`: the roots are `α, -α, 2α, -2α` and the
coroots `α^*, -α^*, α^*/2, -α^*/2`, where `α^*/2` is the coroot of `2α` (twice it is `α^*`). -/
theorem range_root_coroot_of_semisimpleRank_eq_one [Module.Finite ℤ M]
    (h : semisimpleRank P = 1) :
    ∃ i, (Set.range P.root = {P.root i, -P.root i} ∧
        Set.range P.coroot = {P.coroot i, -P.coroot i}) ∨
      ∃ j, P.root j = (2 : ℤ) • P.root i ∧ (2 : ℤ) • P.coroot j = P.coroot i ∧
        Set.range P.root = {P.root i, -P.root i, P.root j, -P.root j} ∧
        Set.range P.coroot = {P.coroot i, -P.coroot i, P.coroot j, -P.coroot j} := by
  obtain ⟨i, hi | hi⟩ := range_root_of_semisimpleRank_eq_one (P := P) h
  · refine ⟨i, Or.inl ⟨hi, Set.Subset.antisymm ?_ ?_⟩⟩
    · rintro _ ⟨l, rfl⟩
      have hl : P.root l ∈ ({P.root i, -P.root i} : Set M) := hi ▸ ⟨l, rfl⟩
      rcases hl with e | e
      · exact Or.inl (coroot_eq_of_root_eq e)
      · exact Or.inr (coroot_eq_neg_of_root_eq_neg e)
    · rintro x (rfl | rfl)
      · exact ⟨i, rfl⟩
      · exact P.neg_coroot_mem i
  · have : IsAddTorsionFree M := .of_isTorsionFree ℤ M
    have : IsAddTorsionFree M' := .of_isTorsionFree ℤ M'
    obtain ⟨j, hj⟩ : (2 : ℤ) • P.root i ∈ Set.range P.root := by
      rw [hi]
      exact Or.inr (Or.inr (Or.inl rfl))
    have hcj : (2 : ℤ) • P.coroot j = P.coroot i :=
      RootPairing.smul_coroot_eq_of_root_eq_smul i j 2 hj
    have hneg : (-2 : ℤ) • P.root i = -P.root j := by rw [hj, neg_smul]
    have hi' : Set.range P.root = {P.root i, -P.root i, P.root j, -P.root j} := by
      rw [hi, hneg, hj]
    refine ⟨i, Or.inr ⟨j, hj, hcj, hi', Set.Subset.antisymm ?_ ?_⟩⟩
    · rintro _ ⟨l, rfl⟩
      have hl : P.root l ∈ ({P.root i, -P.root i, P.root j, -P.root j} : Set M) := hi' ▸ ⟨l, rfl⟩
      rcases hl with e | e | e | e
      · exact Or.inl (coroot_eq_of_root_eq e)
      · exact Or.inr (Or.inl (coroot_eq_neg_of_root_eq_neg e))
      · exact Or.inr (Or.inr (Or.inl (coroot_eq_of_root_eq e)))
      · exact Or.inr (Or.inr (Or.inr (coroot_eq_neg_of_root_eq_neg e)))
    · rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨i, rfl⟩
      · exact P.neg_coroot_mem i
      · exact ⟨j, rfl⟩
      · exact P.neg_coroot_mem j

/-- **XXI.2.1.7**: if the root datum is not reduced, the coroots of the indivisible roots are not
the indivisible coroots: `ind(R)^* ≠ ind(R^*)`. If `α` and `2α` are roots, `α` is indivisible but
`α^* = 2 (2α)^*` is not. -/
theorem coroot_image_indivisible_ne (h : ¬ P.IsReduced) :
    P.coroot '' {i | IsIndivisible P i} ≠ P.coroot '' {i | IsIndivisible P.flip i} := by
  have : IsAddTorsionFree M := .of_isTorsionFree ℤ M
  have : IsAddTorsionFree M' := .of_isTorsionFree ℤ M'
  -- a root `α` with `2α` a root
  obtain ⟨k, l, hkl⟩ : ∃ k l, P.root l = (2 : ℤ) • P.root k := by
    by_contra hc
    simp only [not_exists] at hc
    refine h ⟨fun i j hij ↦ ?_⟩
    rcases proportional_cases i j hij with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e (hc j i)
    · refine absurd ?_ (hc (P.reflectionPerm j j) i)
      rw [e, P.root_reflectionPerm, P.reflection_apply_self, neg_smul, smul_neg]
    · exact absurd e (hc i j)
    · refine absurd ?_ (hc (P.reflectionPerm i i) j)
      rw [e, P.root_reflectionPerm, P.reflection_apply_self, neg_smul, smul_neg]
  -- `α` is indivisible
  have hk : IsIndivisible P k := by
    rcases isIndivisible_or_exists (P := P) k with hk | ⟨m, -, hm⟩
    · exact hk
    · exfalso
      rcases isIndivisible_or_exists (P := P) l with hl | ⟨m', hm', hm'l⟩
      · exact hl k hkl
      · have e' : P.root k = P.root m' :=
          smul_right_injective M (two_ne_zero (α := ℤ)) (hkl.symm.trans hm'l)
        exact hm' m (e'.symm.trans hm)
  -- `α^* = 2 (2α)^*` is divisible
  have hck : (2 : ℤ) • P.coroot l = P.coroot k :=
    RootPairing.smul_coroot_eq_of_root_eq_smul k l 2 hkl
  intro he
  have hmem : P.coroot k ∈ P.coroot '' {i | IsIndivisible P.flip i} := he ▸ ⟨k, hk, rfl⟩
  obtain ⟨i, hi, hik⟩ := hmem
  rw [P.coroot.injective hik] at hi
  exact hi l hck.symm

section PositiveCoroots

omit [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M'] in
/-- If `β = ∑ a_α α` and `β^* = ∑ c_α α^*` over a base `Δ`, then `ℓ(β) c_α = a_α ℓ(α)`, where
`ℓ(x) = (p(x), x)` is mathlib's `RootForm`. This is SGA's `β^* = ∑ a_α (ℓ(α)/ℓ(β)) α^*` (proof
of 3.1.10), from `ℓ(α) α^* = 2 p(α)` (1.2.1 (10), `RootPairing.rootForm_self_smul_coroot`). -/
theorem rootForm_mul_coeff [Fintype ι] (b : P.Base) {i : ι} {f g : ι → ℤ}
    (hfi : P.root i = ∑ j ∈ b.support, f j • P.root j)
    (hgi : P.coroot i = ∑ j ∈ b.support, g j • P.coroot j) :
    ∀ j ∈ b.support, P.RootForm (P.root i) (P.root i) * g j =
      f j * P.RootForm (P.root j) (P.root j) := by
  let B : ι → ℤ := fun j ↦ P.RootForm (P.root j) (P.root j)
  have h₁ : B i • P.coroot i = ∑ j ∈ b.support, (f j * B j) • P.coroot j := by
    rw [P.rootForm_self_smul_coroot, hfi, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, smul_comm, ← P.rootForm_self_smul_coroot, smul_smul]
  have h₂ : B i • P.coroot i = ∑ j ∈ b.support, (B i * g j) • P.coroot j := by
    rw [hgi, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  have h₃ : ∑ j ∈ b.support, (B i * g j - f j * B j) • P.coroot j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← h₁, ← h₂, sub_self]
  intro j hj
  exact sub_eq_zero.mp (linearIndepOn_finset_iff.mp b.linearIndepOn_coroot _ h₃ j hj)

omit [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M'] in
/-- **XXI.3.1.11**: if `β = ∑ a_α α` is the expression of a root in a base `Δ`, then `ℓ(β)` divides
`a_α ℓ(α)`.

How this differs from SGA: SGA says that `ℓ(β)` divides `2 a_α ℓ(α)`, and `2 ℓ(β)` does if `α^*` is
indivisible. For a base in mathlib's sense the simple coroots are a base of the coroots, so the
stronger statement holds. -/
theorem rootForm_dvd_coeff_mul [Fintype ι] (b : P.Base) {i : ι} {f : ι → ℤ}
    (hfi : P.root i = ∑ j ∈ b.support, f j • P.root j) {j : ι} (hj : j ∈ b.support) :
    P.RootForm (P.root i) (P.root i) ∣ f j * P.RootForm (P.root j) (P.root j) := by
  obtain ⟨g, -, -, hgi⟩ := b.flip.exists_root_eq_sum_int i
  exact ⟨g j, (rootForm_mul_coeff b hfi hgi j hj).symm⟩

omit [Module.Free ℤ M] [Module.Free ℤ M'] in
/-- **XXI.3.2.12**, the coroots: for a base `Δ`, a coroot is positive for the simple coroots `Δ^*`
exactly when its root is positive for `Δ`; so `𝒫(Δ^*) = 𝒫(Δ)^*`. The proof uses SGA's
`ℓ(α) α^* = 2 p(α)` (1.2.1 (10), mathlib's `RootPairing.rootForm_self_smul_coroot`) with `p` linear:
if `α = ∑ c_β β`, then `ℓ(α) α^* = ∑ c_β ℓ(β) β^*` with `ℓ > 0` on roots.

How this differs from SGA: SGA writes `ind(Δ^*)`, for data that are not reduced. A base in mathlib's
sense is a base for the coroots too (`RootPairing.Base.flip`), so `ind` is not needed. -/
theorem isPos_flip_iff (b : P.Base) (i : ι) : b.flip.IsPos i ↔ b.IsPos i := by
  have := Fintype.ofFinite ι
  obtain ⟨f, -, hf, hfi⟩ := b.exists_root_eq_sum_int i
  obtain ⟨g, -, -, hgi⟩ := b.flip.exists_root_eq_sum_int i
  have hgi' : P.coroot i = ∑ j ∈ b.support, g j • P.coroot j := hgi
  let B : ι → ℤ := fun j ↦ P.RootForm (P.root j) (P.root j)
  have hB (j : ι) : 0 < B j :=
    P.rootForm_pos_of_ne_zero (Submodule.subset_span (Set.mem_range_self j)) (P.ne_zero j)
  have hcoef : ∀ j ∈ b.support, B i * g j = f j * B j := rootForm_mul_coeff b hfi hgi'
  have hflip : b.flip.height i = ∑ j ∈ b.support, g j := RootPairing.Base.height_eq_sum hgi
  have hht : b.height i = ∑ j ∈ b.support, f j := RootPairing.Base.height_eq_sum hfi
  rw [RootPairing.Base.isPos_iff', RootPairing.Base.isPos_iff', hflip, hht]
  rcases hf with hf | hf
  · have hf' : ∀ j, 0 ≤ f j := fun j ↦ hf.le j
    have hg' : ∀ j ∈ b.support, 0 ≤ g j := fun j hj ↦
      nonneg_of_mul_nonneg_right (by rw [hcoef j hj]; exact mul_nonneg (hf' j) (hB j).le) (hB i)
    exact iff_of_true (Finset.sum_nonneg hg') (Finset.sum_nonneg fun j _ ↦ hf' j)
  · have hf' : ∀ j, f j ≤ 0 := fun j ↦ hf.le j
    have hg' : ∀ j ∈ b.support, g j ≤ 0 := by
      intro j hj
      have h₁ : B i * g j ≤ 0 := by
        rw [hcoef j hj]
        exact mul_nonpos_of_nonpos_of_nonneg (hf' j) (hB j).le
      exact nonpos_of_mul_nonpos_left (by rwa [mul_comm] at h₁) (hB i)
    refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · have h0 : ∑ j ∈ b.support, g j = 0 := le_antisymm (Finset.sum_nonpos hg') h
      exact b.flip.height_ne_zero i (hflip.trans h0)
    · have h0 : ∑ j ∈ b.support, f j = 0 := le_antisymm (Finset.sum_nonpos fun j _ ↦ hf' j) h
      exact b.height_ne_zero i (hht.trans h0)

omit [Module.Free ℤ M] [Module.Free ℤ M'] in
/-- **XXI.3.2.12**, `𝒫(Δ^*) = 𝒫(Δ)^*`: the positive coroots for the base of simple coroots are the
coroots of the positive roots. -/
theorem positive_flip (b : P.Base) : positive (P := P.flip) b.flip = positive b :=
  Set.ext fun i ↦ isPos_flip_iff b i

/-- **XXI.3.2.4**: if `R₊` is a system of positive roots of a reduced root datum, `R₊^*` is a system
of positive coroots (a system of positive roots of `𝓡^*`). With `𝒫(Δ^*) = 𝒫(Δ)^*`. -/
theorem IsPositiveSystem.flip [Module.Finite ℤ M] [Module.Finite ℤ M'] [P.IsReduced] {s : Set ι}
    (hs : IsPositiveSystem P s) : IsPositiveSystem P.flip s := by
  obtain ⟨b⟩ := nonempty_base (P := P)
  obtain ⟨b', rfl⟩ := hs.exists_base b
  rw [← positive_flip b']
  exact isPositiveSystem_positive b'.flip

end PositiveCoroots

end SGA.SGA3.ExposeXXI
