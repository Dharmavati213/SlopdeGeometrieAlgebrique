/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Group algebras and the quotients `M / M ^ n`

Let `M` be a finitely generated commutative group.

* `CommGroup.exists_notMem_range_pow`: an element `m ≠ 1` of `M` is not an `n`-th power, for some `n > 0`.
* `CommGroup.subsingleton_of_forall_range_pow`: if every element of `M` is an `n`-th power for all `n > 0`, `M` is trivial.
* `MonoidAlgebra.eq_zero_of_forall_mapDomain_pow`: an element of `R[M]` which becomes zero in `R[M / M ^ n]` for all `n > 0`
  is zero.
-/

namespace CommGroup

variable {M : Type*} [CommGroup M]

/-- In a finitely generated commutative group, an element `m ≠ 1` is not an `n`-th power for some `n > 0`. -/
theorem exists_notMem_range_pow [Group.FG M] {m : M} (hm : m ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ m ∉ (powMonoidHom n : M →* M).range := by
  by_contra! h
  let V := Additive M
  have hfg : Module.Finite ℤ V := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let x : V := Additive.ofMul m
  have hx (n : ℕ) (hn : 0 < n) : ∃ y : V, (n : ℤ) • y = x := by
    obtain ⟨y, hy⟩ := h n hn
    exact ⟨Additive.ofMul y, (natCast_zsmul _ _).trans hy⟩
  have key (p : ℕ) (hp : p.Prime) : ∃ a : ℤ, ((p : ℤ) * a) • x = x := by
    have h1 : x ∈ (⨅ i : ℕ, (Ideal.span {(p : ℤ)}) ^ i • (⊤ : Submodule ℤ V)) := by
      refine Submodule.mem_iInf _ |>.mpr fun i ↦ ?_
      obtain ⟨y, hy⟩ := hx (p ^ i) (pow_pos hp.pos i)
      rw [← hy, Ideal.span_singleton_pow]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (by simp)) trivial
    obtain ⟨⟨r, hr⟩, hr'⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ x).mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨a, hr'⟩
  have hx0 : x ≠ 0 := fun h0 ↦ hm h0
  have hne : addOrderOf x ≠ 1 := fun h1 ↦ hx0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨a, ha⟩ := key p hp
  have h2 : ((p : ℤ) * a - 1) • x = 0 := by rw [sub_smul, one_smul, ha, sub_self]
  have h3 : (p : ℤ) ∣ (p : ℤ) * a - 1 :=
    (Int.natCast_dvd_natCast.mpr hpd).trans (addOrderOf_dvd_iff_zsmul_eq_zero.mpr h2)
  have h4 : (p : ℤ) ∣ 1 := by simpa using (dvd_sub (dvd_mul_right (p : ℤ) a) h3)
  exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using h4)))

/-- A finitely generated commutative group all of whose elements are `n`-th powers for all `n > 0` is trivial. -/
theorem subsingleton_of_forall_range_pow [Group.FG M]
    (h : ∀ n : ℕ, 0 < n → (powMonoidHom n : M →* M).range = ⊤) : Subsingleton M := by
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨m, hm⟩ := exists_ne (1 : M)
  obtain ⟨n, hn, hnm⟩ := exists_notMem_range_pow hm
  exact hnm (by rw [h n hn]; trivial)

end CommGroup

namespace MonoidAlgebra

variable {R M : Type*} [CommRing R] [CommGroup M]

/-- Finitely many elements of a finitely generated commutative group `M` stay distinct in `M / M ^ n`, for some `n > 0`. -/
lemma exists_injOn_quotient_pow [Group.FG M] (s : Finset M) :
    ∃ n : ℕ, 0 < n ∧ Set.InjOn (QuotientGroup.mk' (powMonoidHom n : M →* M).range) s := by
  classical
  have h (q : M × M) : ∃ n : ℕ, 0 < n ∧ (q.1 ≠ q.2 → q.1⁻¹ * q.2 ∉ (powMonoidHom n : M →* M).range) := by
    by_cases hq : q.1 = q.2
    · exact ⟨1, one_pos, fun h ↦ (h hq).elim⟩
    · obtain ⟨n, hn, hnq⟩ := CommGroup.exists_notMem_range_pow (m := q.1⁻¹ * q.2) (fun h ↦ hq (inv_mul_eq_one.mp h))
      exact ⟨n, hn, fun _ ↦ hnq⟩
  choose n hn hnq using h
  refine ⟨∏ q ∈ s ×ˢ s, n q, Finset.prod_pos fun q _ ↦ hn q, fun a ha b hb hab ↦ ?_⟩
  by_contra hne
  refine hnq (a, b) hne ?_
  obtain ⟨y, hy⟩ : a⁻¹ * b ∈ (powMonoidHom (∏ q ∈ s ×ˢ s, n q) : M →* M).range := QuotientGroup.eq.mp hab
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_product.mpr ⟨ha, hb⟩ : (a, b) ∈ s ×ˢ s)
  refine ⟨y ^ c, ?_⟩
  rw [← hy, powMonoidHom_apply, powMonoidHom_apply, hc, mul_comm, pow_mul]

/-- Let `M` be a finitely generated commutative group. An element of `R[M]` which becomes zero in `R[M / M ^ n]` for all
`n > 0` is zero. -/
theorem eq_zero_of_forall_mapDomain_pow [Group.FG M] (f : MonoidAlgebra R M)
    (h : ∀ n : ℕ, 0 < n → mapDomainRingHom R (QuotientGroup.mk' (powMonoidHom n : M →* M).range) f = 0) : f = 0 := by
  classical
  obtain ⟨n, hn, hinj⟩ := exists_injOn_quotient_pow f.coeff.support
  have h1 := h n hn
  ext m
  by_contra hm
  have hm' : m ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hm
  have h2 := congr(($h1).coeff (QuotientGroup.mk' (powMonoidHom n : M →* M).range m))
  refine hm ((Finsupp.mapDomain_apply' (f.coeff.support : Set M) f.coeff subset_rfl hinj hm').symm.trans ?_)
  exact h2

end MonoidAlgebra
