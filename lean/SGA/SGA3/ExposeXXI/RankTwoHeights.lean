/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.RankTwoDihedral
import SGA.SGA3.ExposeXXI.PairsOfRoots

/-!
# SGA 3, Exposé XXI, 4.4: the order of `w(γ)` for `w ∈ W_{α,β}`

Let `Δ` be a system of simple roots (a mathlib `RootPairing.Base`), `α = P.root i`, `β = P.root j` two
distinct simple roots, and `γ = P.root k` with `(γ, α^*) > 0` and `(γ, β^*) ≥ 0` (SGA's hypotheses
`ord(s_α γ) < ord γ`, `ord(s_β γ) ≤ ord γ`, as rewritten by the editors). Then for every
`w ∈ W_{α,β} = ⟨s_α, s_β⟩`:

* `γ - w(γ) = a α + b β` with `a + b ≥ 0`, and `a + b > 0` if `w ≠ 1, s_β`
  (`exists_sub_of_mem_closure_reflection`);
* so if `w(γ)` is the root `P.root m`, then `ord_Δ(w γ) ≤ ord_Δ(γ)`, with `<` if `w ≠ 1, s_β`
  (`height_le_of_mem_closure_reflection`; `ord_Δ` is mathlib's `Base.height`).

As in SGA, this is 4.3 for the dual datum (`P.flip`), in each of the four types; two distinct simple
roots are of one of these types, in one order or the other (`simple_pairing_cases`).
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] [Module.Free ℤ M]
  [Module.Free ℤ M'] (P : RootDatum ι M M')

omit [Module.Free ℤ M'] in
/-- Two distinct simple roots form one of the four rank-2 types, in one of the two orders. -/
lemma simple_pairing_cases (b : P.Base) {i j : ι} (hi : i ∈ b.support) (hj : j ∈ b.support)
    (hij : i ≠ j) :
    (P.pairing i j = 0 ∧ P.pairing j i = 0) ∨ (P.pairing i j = -1 ∧ P.pairing j i = -1) ∨
      (P.pairing i j = -1 ∧ P.pairing j i = -2) ∨ (P.pairing i j = -2 ∧ P.pairing j i = -1) ∨
      (P.pairing i j = -1 ∧ P.pairing j i = -3) ∨ (P.pairing i j = -3 ∧ P.pairing j i = -1) := by
  have e (k l : ι) : P.pairingIn ℤ k l = P.pairing k l := by
    simpa using P.algebraMap_pairingIn ℤ k l
  have h1 : P.pairing i j ≤ 0 := e i j ▸ b.pairingIn_le_zero_of_ne hij hi hj
  have h2 : P.pairing j i ≤ 0 := e j i ▸ b.pairingIn_le_zero_of_ne hij.symm hj hi
  by_cases h0 : P.pairing i j = 0
  · exact Or.inl ⟨h0, P.pairing_eq_zero_iff.mp h0⟩
  · have hpair : LinearIndependent ℤ ![P.root i, P.root j] :=
      b.linearIndependent_pair_of_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simpa using hij)
    obtain ⟨h3, h4⟩ := pairing_mul_pairing_mem' i j hpair h0
    have h0' : P.pairing j i ≠ 0 := fun h ↦ h0 (P.pairing_eq_zero_iff.mp h)
    obtain ⟨a, ha⟩ : ∃ a : ℕ, P.pairing i j = -a := ⟨(-P.pairing i j).toNat, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, P.pairing j i = -c := ⟨(-P.pairing j i).toNat, by omega⟩
    rw [ha, hc] at h3 h4 ⊢
    rw [ha] at h0
    rw [hc] at h0'
    have ha1 : 1 ≤ a := by omega
    have hc1 : 1 ≤ c := by omega
    have ha3 : a ≤ 3 := by nlinarith
    have hc3 : c ≤ 3 := by nlinarith
    interval_cases a <;> interval_cases c <;> simp_all


omit [Module.Free ℤ M] [Module.Free ℤ M'] [Finite ι] in
private lemma pair_closure_comm (a b : M ≃ₗ[ℤ] M) :
    Subgroup.closure ({a, b} : Set (M ≃ₗ[ℤ] M)) = Subgroup.closure {b, a} := by
  rw [Set.pair_comm]

omit [Module.Free ℤ M'] in
/-- **XXI.4.4**, first step: for `α, β` distinct simple roots and `γ` with `(γ, α^*) > 0`,
`(γ, β^*) ≥ 0`, every `w ∈ W_{α,β}` gives `γ - w(γ) = a α + b β` with `a + b ≥ 0`, and `a + b > 0` if
`w ≠ 1, s_β`. -/
theorem exists_sub_of_mem_closure_reflection (b : P.Base) {i j k : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) (hk : 0 < P.pairing k i) (hk' : 0 ≤ P.pairing k j)
    (g : M ≃ₗ[ℤ] M) (hg : g ∈ Subgroup.closure {P.reflection i, P.reflection j}) :
    ∃ a c : ℤ, P.root k - g (P.root k) = a • P.root i + c • P.root j ∧ 0 ≤ a + c ∧
      (g ≠ 1 → g ≠ P.reflection j → 0 < a + c) := by
  have hα : 0 ≤ P.flip.toLinearMap (P.flip.root i) (P.root k) := by simpa using hk.le
  have hα' : 0 < P.flip.toLinearMap (P.flip.root i) (P.root k) := by simpa using hk
  have hβ : 0 ≤ P.flip.toLinearMap (P.flip.root j) (P.root k) := by simpa using hk'
  have hg' : g ∈ Subgroup.closure {P.reflection j, P.reflection i} := by
    rwa [pair_closure_comm]
  rcases simple_pairing_cases P b hi hj hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a, c, e, h0, hs, -⟩ := sub_of_mem_closure_A₁A₁ P.flip i j h2 h1 (P.root k) hα hβ g hg
    exact ⟨a, c, e, h0, hs hα'⟩
  · obtain ⟨a, c, e, h0, hs, -⟩ := sub_of_mem_closure_A₂ P.flip i j h2 h1 (P.root k) hα hβ g hg
    exact ⟨a, c, e, h0, hs hα'⟩
  · obtain ⟨a, c, e, h0, -, hs⟩ := sub_of_mem_closure_B₂ P.flip j i h1 h2 (P.root k) hβ hα g hg'
    exact ⟨c, a, by rw [e]; exact add_comm _ _, by omega, fun h₁ h₂ ↦ by
      have := hs hα' h₁ h₂; omega⟩
  · obtain ⟨a, c, e, h0, hs, -⟩ := sub_of_mem_closure_B₂ P.flip i j h2 h1 (P.root k) hα hβ g hg
    exact ⟨a, c, e, h0, hs hα'⟩
  · obtain ⟨a, c, e, h0, -, hs⟩ := sub_of_mem_closure_G₂ P.flip j i h1 h2 (P.root k) hβ hα g hg'
    exact ⟨c, a, by rw [e]; exact add_comm _ _, by omega, fun h₁ h₂ ↦ by
      have := hs hα' h₁ h₂; omega⟩
  · obtain ⟨a, c, e, h0, hs, -⟩ := sub_of_mem_closure_G₂ P.flip i j h2 h1 (P.root k) hα hβ g hg
    exact ⟨a, c, e, h0, hs hα'⟩

omit [Module.Free ℤ M'] in
/-- **XXI.4.4**: let `α, β` be distinct simple roots and `γ` a root with `(γ, α^*) > 0` and
`(γ, β^*) ≥ 0`. For every `w ∈ W_{α,β}`, if `w(γ)` is the root `P.root m`, then
`ord_Δ(w γ) ≤ ord_Δ(γ)`, and `ord_Δ(w γ) < ord_Δ(γ)` if `w ≠ 1, s_β`. -/
theorem height_le_of_mem_closure_reflection (b : P.Base) {i j k : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) (hk : 0 < P.pairing k i) (hk' : 0 ≤ P.pairing k j)
    (g : M ≃ₗ[ℤ] M) (hg : g ∈ Subgroup.closure {P.reflection i, P.reflection j}) (m : ι)
    (hm : g (P.root k) = P.root m) :
    b.height m ≤ b.height k ∧ (g ≠ 1 → g ≠ P.reflection j → b.height m < b.height k) := by
  classical
  obtain ⟨a, c, e, h0, hs⟩ := exists_sub_of_mem_closure_reflection P b hi hj hij hk hk' g hg
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int k
  let f' : ι → ℤ := fun l ↦ f l - (if l = i then a else 0) - (if l = j then c else 0)
  have hm' : P.root m = ∑ l ∈ b.support, f' l • P.root l := by
    simp only [f', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hi, hj, ↓reduceIte, ← hf, ← hm]
    rw [sub_sub, ← e]
    abel
  have hhm : b.height m = b.height k - (a + c) := by
    rw [RootPairing.Base.height_eq_sum hm', RootPairing.Base.height_eq_sum hf]
    simp only [f', Finset.sum_sub_distrib, Finset.sum_ite_eq', hi, hj, ↓reduceIte]
    ring
  rw [hhm]
  exact ⟨by omega, fun h₁ h₂ ↦ by have := hs h₁ h₂; omega⟩

end SGA.SGA3.ExposeXXI
