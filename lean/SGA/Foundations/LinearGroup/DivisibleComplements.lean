/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Complements of a normal subgroup with a uniquely divisible filtration

Let `E` be a group, and `N 0 ≥ N 1 ≥ … ≥ N r = 1` normal subgroups such that `N i / N (i + 1)` is abelian. Let `m` be a number such that
`x ↦ x ^ m` is bijective on these quotients.

* `exists_complement_of_chain`: if `N 0` has the finite index `m`, it has a complement.
* `exists_conj_eq_of_chain`: two homomorphisms from a group of order `m` to `E` which agree modulo `N 0` are conjugate by an element of `N 0`.

This is the theorem of Schur and Zassenhaus, for groups that may be infinite. The first statement is the vanishing of `H²`, the second of `H¹`.
-/

namespace Subgroup

open MulOpposite MulAction leftTransversals
open scoped IsMulCommutative

/-- An abelian normal subgroup of finite index `m` on which `x ↦ x ^ m` is bijective has a complement. -/
theorem exists_isComplement'_of_bijective_pow {E : Type*} [Group E] (A : Subgroup E) [IsMulCommutative A] [A.Normal] [A.FiniteIndex]
    (h : Function.Bijective fun a : A ↦ a ^ A.index) : ∃ K : Subgroup E, IsComplement' A K := by
  have key (α β : A.QuotientDiff) : ∃ a : A, a • α = β := by
    refine Quotient.inductionOn' α (Quotient.inductionOn' β fun β α ↦ ?_)
    obtain ⟨a, ha⟩ := h.2 (diff (MonoidHom.id A) β α)
    refine ⟨a, Quotient.sound' ?_⟩
    refine (diff_inv _ _ _).symm.trans (inv_eq_one.mpr ((smul_diff' β α a⁻¹).trans ?_))
    rw [inv_pow]
    change _ * (a ^ A.index)⁻¹ = 1
    rw [mul_inv_eq_one]
    exact ha.symm
  obtain ⟨α⟩ : Nonempty A.QuotientDiff := inferInstance
  refine ⟨stabilizer E α, isComplement'_stabilizer α (fun a ha ↦ ?_) fun g ↦ key (g • α) α⟩
  revert ha
  refine Quotient.inductionOn' α fun α hα ↦ h.1 ?_
  calc
    a ^ A.index = diff (MonoidHom.id A) (op ((a⁻¹ : A) : E) • α) α := by
      rw [← diff_inv, smul_diff', diff_self, one_mul, inv_pow, inv_inv]
    _ = 1 ^ A.index := (Quotient.exact' hα).trans (one_pow A.index).symm

/-- Two homomorphisms from a finite group which agree modulo an abelian normal subgroup `A` are conjugate, if `x ↦ x ^ m` is bijective on `A`, for `m`
the order of the group. -/
theorem exists_conj_eq_of_bijective_pow {E Q : Type*} [Group E] [Group Q] [Finite Q] (A : Subgroup E) [IsMulCommutative A] [A.Normal]
    (h : Function.Bijective fun a : A ↦ a ^ Nat.card Q) (φ ψ : Q →* E) (hφψ : ∀ q, ψ q * (φ q)⁻¹ ∈ A) : ∃ c ∈ A, ∀ q, c⁻¹ * ψ q * c = φ q := by
  have := Fintype.ofFinite Q
  let a (q : Q) : A := ⟨ψ q * (φ q)⁻¹, hφψ q⟩
  let conj (q : Q) : A →* A :=
    { toFun x := ⟨φ q * x * (φ q)⁻¹, Normal.conj_mem inferInstance _ x.2 _⟩
      map_one' := by ext; simp
      map_mul' x y := by ext; simp }
  have ha (q q' : Q) : a (q * q') = a q * conj q (a q') := Subtype.ext (by
    simp only [a, conj, map_mul, MonoidHom.coe_mk, OneHom.coe_mk, coe_mul]
    group)
  obtain ⟨c, hc⟩ := h.2 (∏ q, a q)
  dsimp only at hc
  refine ⟨c, c.2, fun q ↦ ?_⟩
  have h1 : c = a q * conj q c := h.1 (by
    dsimp only
    rw [mul_pow, ← map_pow, hc, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, map_prod, ← Finset.prod_mul_distrib]
    simp_rw [← ha]
    exact (Fintype.prod_equiv (Equiv.mulLeft q) _ _ fun _ ↦ rfl).symm)
  have h2 : (c : E) = ψ q * (φ q)⁻¹ * (φ q * c * (φ q)⁻¹) := congrArg Subtype.val h1
  have h3 : (c : E) * φ q = ψ q * c := by
    conv_lhs => rw [h2]
    group
  rw [mul_assoc, ← h3]
  group

variable {E : Type*} [Group E]

section Chain

/-- A descending chain of normal subgroups with abelian quotients, on which `x ↦ x ^ m` is bijective. -/
structure IsDivisibleChain (N : ℕ → Subgroup E) (m : ℕ) : Prop where
  normal (i : ℕ) : (N i).Normal
  le (i : ℕ) : N (i + 1) ≤ N i
  comm (i : ℕ) : ∀ x ∈ N i, ∀ y ∈ N i, x * y * x⁻¹ * y⁻¹ ∈ N (i + 1)
  inj (i : ℕ) : ∀ x ∈ N i, x ^ m ∈ N (i + 1) → x ∈ N (i + 1)
  surj (i : ℕ) : ∀ x ∈ N i, ∃ y ∈ N i, y ^ m * x⁻¹ ∈ N (i + 1)

variable {N : ℕ → Subgroup E} {m : ℕ}

lemma IsDivisibleChain.le_zero (h : IsDivisibleChain N m) (i : ℕ) : N i ≤ N 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (h.le i).trans ih

/-- The quotient `N i / N (i + 1)` is abelian, and `x ↦ x ^ m` is bijective on it. -/
lemma IsDivisibleChain.quotient (h : IsDivisibleChain N m) (i : ℕ) : haveI := h.normal (i + 1)
    ∃ _ : IsMulCommutative ((N i).map (QuotientGroup.mk' (N (i + 1)))),
      Function.Bijective fun a : (N i).map (QuotientGroup.mk' (N (i + 1))) ↦ a ^ m := by
  have := h.normal (i + 1)
  let π := QuotientGroup.mk' (N (i + 1))
  have h0 (x : E) : π x = 1 ↔ x ∈ N (i + 1) := QuotientGroup.eq_one_iff x
  have hc : ∀ a ∈ (N i).map π, ∀ b ∈ (N i).map π, a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := (h0 _).mpr (h.comm i x hx y hy)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  have inst : IsMulCommutative ((N i).map π) := ⟨⟨fun a b ↦ Subtype.ext (hc a a.2 b b.2)⟩⟩
  refine ⟨inst, ?_, ?_⟩
  · refine (injective_iff_map_eq_one (powMonoidHom (α := (N i).map π) m)).mpr ?_
    rintro ⟨_, x, hx, rfl⟩ h1
    have h2 : π x ^ m = 1 := congrArg Subtype.val h1
    rw [← map_pow, h0] at h2
    exact Subtype.ext ((h0 x).mpr (h.inj i x hx h2))
  · rintro ⟨_, x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h.surj i x hx
    refine ⟨⟨π y, y, hy, rfl⟩, Subtype.ext ?_⟩
    have h1 := (h0 _).mpr hyx
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h1
    exact h1

/-- The chain of a subgroup `K` with `K ∩ N 0 = N 1`. -/
lemma IsDivisibleChain.subgroupOf (h : IsDivisibleChain N m) {K : Subgroup E} (hK : N 1 ≤ K) :
    IsDivisibleChain (fun i ↦ (N (i + 1)).subgroupOf K) m where
  normal i := (h.normal (i + 1)).subgroupOf K
  le i := fun x hx ↦ h.le (i + 1) hx
  comm i x hx y hy := h.comm (i + 1) x hx y hy
  inj i x hx hxm := h.inj (i + 1) x hx hxm
  surj i x hx := by
    obtain ⟨y, hy, hyx⟩ := h.surj (i + 1) x hx
    have hle : N (i + 1) ≤ N 1 := by
      clear hx hy hyx
      induction i with
      | zero => rfl
      | succ i ih => exact (h.le (i + 1)).trans ih
    exact ⟨⟨y, hK (hle hy)⟩, hy, hyx⟩

/-- A normal subgroup `N 0` of finite index `m` has a complement, if it has a chain of normal subgroups with abelian quotients on which `x ↦ x ^ m` is
bijective. -/
theorem exists_complement_of_chain (r : ℕ) (h : IsDivisibleChain N m) (hr : N r = ⊥) (hm : (N 0).index = m) (hm0 : m ≠ 0) :
    ∃ F : Subgroup E, F ⊓ N 0 = ⊥ ∧ F ⊔ N 0 = ⊤ := by
  induction r generalizing E with
  | zero => exact ⟨⊤, by rw [hr, inf_bot_eq], top_sup_eq _⟩
  | succ r ih =>
    have := h.normal 1
    have hN0 := h.normal 0
    let π := QuotientGroup.mk' (N 1)
    have h0 (x : E) : π x = 1 ↔ x ∈ N 1 := QuotientGroup.eq_one_iff x
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
    have hker : π.ker ≤ N 0 := (QuotientGroup.ker_mk' (N 1)).le.trans (h.le 0)
    let A := (N 0).map π
    have hA : A.Normal := hN0.map π hπ
    have hind : A.index = m := (index_map_eq _ hπ hker).trans hm
    obtain ⟨_, hbij⟩ := h.quotient 0
    have : A.FiniteIndex := ⟨by rwa [hind]⟩
    obtain ⟨K, hK⟩ := exists_isComplement'_of_bijective_pow A (by rw [hind]; exact hbij)
    let K' := K.comap π
    have hK1 : N 1 ≤ K' := fun x hx ↦ by
      change π x ∈ K
      rw [(h0 x).mpr hx]
      exact one_mem K
    have hK0 : K' ⊓ N 0 ≤ N 1 := by
      rintro x ⟨hx, hx0⟩
      have h1 : π x ∈ A ⊓ K := ⟨⟨x, hx0, rfl⟩, hx⟩
      rw [hK.disjoint.eq_bot] at h1
      exact (h0 x).mp h1
    have hKt : K' ⊔ N 0 = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have h1 : π x ∈ K ⊔ A := by
        rw [sup_comm, hK.sup_eq_top]
        trivial
      obtain ⟨k, hk, a, ha, hka⟩ := (mem_sup_of_normal_right (t := A)).mp h1
      obtain ⟨y, hy, rfl⟩ := ha
      refine (mem_sup_of_normal_right (t := N 0)).mpr ⟨x * y⁻¹, ?_, y, hy, by group⟩
      change π (x * y⁻¹) ∈ K
      rw [map_mul, map_inv, ← hka, mul_inv_cancel_right]
      exact hk
    have hidx : ((N 1).subgroupOf K').index = m := by
      have h1 : (N 1).subgroupOf K' = (N 0).subgroupOf K' := by
        ext x
        exact ⟨fun hx ↦ h.le 0 hx, fun hx ↦ hK0 ⟨x.2, hx⟩⟩
      rw [h1]
      change (N 0).relIndex K' = m
      rw [← relIndex_sup_right K' (N 0), hKt, relIndex_top_right, hm]
    obtain ⟨F, hF, hF'⟩ := ih (h.subgroupOf hK1) (by
      rw [hr]
      exact bot_subgroupOf K') hidx
    refine ⟨F.map K'.subtype, ?_, ?_⟩
    · refine eq_bot_iff.mpr ?_
      rintro _ ⟨⟨x, hx, rfl⟩, hx0⟩
      have h1 : x ∈ F ⊓ (N 1).subgroupOf K' := ⟨hx, hK0 ⟨x.2, hx0⟩⟩
      rw [hF] at h1
      rw [show x = 1 from h1]
      exact one_mem _
    · have h1 : K' ≤ F.map K'.subtype ⊔ N 0 := fun x hx ↦ by
        have := (h.normal 1).subgroupOf K'
        have h2 : (⟨x, hx⟩ : K') ∈ F ⊔ (N 1).subgroupOf K' := by
          rw [hF']
          trivial
        obtain ⟨f, hf, n, hn, hfn⟩ := (mem_sup_of_normal_right (t := (N 1).subgroupOf K')).mp h2
        exact (mem_sup_of_normal_right (t := N 0)).mpr ⟨f, ⟨f, hf, rfl⟩, n, h.le 0 hn, congrArg Subtype.val hfn⟩
      rw [← top_le_iff, ← hKt]
      exact sup_le h1 le_sup_right

/-- Two homomorphisms from a group of order `m` which agree modulo `N 0` are conjugate by an element of `N 0`, if `N 0` has a chain of normal
subgroups with abelian quotients on which `x ↦ x ^ m` is bijective. -/
theorem exists_conj_eq_of_chain {Q : Type*} [Group Q] [Finite Q] (r : ℕ) (h : IsDivisibleChain N (Nat.card Q)) (hr : N r = ⊥) (φ ψ : Q →* E)
    (hφψ : ∀ q, ψ q * (φ q)⁻¹ ∈ N 0) : ∃ n ∈ N 0, ∀ q, n⁻¹ * ψ q * n = φ q := by
  have key (i : ℕ) : ∃ n ∈ N 0, ∀ q, n⁻¹ * ψ q * n * (φ q)⁻¹ ∈ N i := by
    induction i with
    | zero => exact ⟨1, one_mem _, fun q ↦ by simpa using hφψ q⟩
    | succ i ih =>
      obtain ⟨n, hn, hni⟩ := ih
      have := h.normal (i + 1)
      let π := QuotientGroup.mk' (N (i + 1))
      have h0 (x : E) : π x = 1 ↔ x ∈ N (i + 1) := QuotientGroup.eq_one_iff x
      have hA : ((N i).map π).Normal := (h.normal i).map π (QuotientGroup.mk'_surjective _)
      obtain ⟨_, hbij⟩ := h.quotient i
      let ψ' : Q →* E := (MulAut.conj n⁻¹).toMonoidHom.comp ψ
      have hψ' (q : Q) : ψ' q = n⁻¹ * ψ q * n := by
        change n⁻¹ * ψ q * n⁻¹⁻¹ = _
        rw [inv_inv]
      obtain ⟨c, hc, hcq⟩ := exists_conj_eq_of_bijective_pow ((N i).map π) hbij (π.comp φ) (π.comp ψ') fun q ↦ ⟨_, hni q, by
        rw [map_mul, map_inv, ← hψ']
        rfl⟩
      obtain ⟨y, hy, rfl⟩ := hc
      refine ⟨n * y, mul_mem hn (h.le_zero i hy), fun q ↦ (h0 _).mp ?_⟩
      have h1 := hcq q
      change (π y)⁻¹ * π (ψ' q) * π y = π (φ q) at h1
      rw [hψ', ← map_inv, ← map_mul, ← map_mul] at h1
      rw [map_mul, map_inv, ← h1, mul_inv_eq_one]
      congr 1
      group
  obtain ⟨n, hn, hnr⟩ := key r
  refine ⟨n, hn, fun q ↦ ?_⟩
  have h1 := hnr q
  rw [hr, mem_bot, mul_inv_eq_one] at h1
  exact h1

end Chain

end Subgroup
