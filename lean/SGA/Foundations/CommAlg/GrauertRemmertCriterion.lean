/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-!
# The criterion of Grauert and Remmert for integrally closed rings

* `GrauertRemmertCriterion.exists_algebraMap_eq`: let `D` be an element of a ring `R` that is not a zero divisor, and `J` a radical ideal that
  contains `D` and has a power in `(D)`. Suppose that `c J ⊆ D J` implies `c ∈ (D)`. Then every element of `R[1/D]` that is integral over `R` is
  in `R`.
* `GrauertRemmertCriterion.isDomain_and_isIntegrallyClosed`: a reduced noetherian local ring that contains every integral fraction `f / g` (`g`
  not a zero divisor) is an integrally closed domain.

Reference: Grauert–Remmert, *Coherent analytic sheaves*, 6.5.
-/

open Polynomial

namespace GrauertRemmertCriterion

variable {R : Type*} [CommRing R]

/-- **The criterion of Grauert and Remmert.** -/
theorem exists_algebraMap_eq {D : R} (hD : D ∈ nonZeroDivisors R) {J : Ideal R} (hJ : J.IsRadical) (hDJ : D ∈ J) {E : ℕ}
    (hE : J ^ E ≤ Ideal.span {D}) (hhom : ∀ c : R, (∀ j ∈ J, ∃ b ∈ J, c * j = D * b) → D ∣ c) {f : Localization.Away D} (hf : IsIntegral R f) :
    ∃ r, algebraMap R (Localization.Away D) r = f := by
  classical
  let L := Localization.Away D
  have hinj : Function.Injective (algebraMap R L) := IsLocalization.injective L (Submonoid.powers_le.mpr hD)
  have hDu : IsUnit (algebraMap R L D) := IsLocalization.Away.algebraMap_isUnit D
  let S : Submodule R L := Subalgebra.toSubmodule (Algebra.adjoin R {f})
  have hS : S.FG := hf.fg_adjoin_singleton
  -- a power of `D` moves `S` into `R`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ x ∈ S, ∃ r, algebraMap R L r = D ^ k • x := by
    obtain ⟨T, hT⟩ := hS
    have h1 (x : L) : ∃ m : ℕ, ∃ r, algebraMap R L r = D ^ m • x := by
      obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers D) x
      exact ⟨m, r, by rw [Algebra.smul_def, mul_comm]; exact hr.symm⟩
    choose m r hr using h1
    refine ⟨T.sup m, fun x hx ↦ ?_⟩
    rw [← hT] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      refine ⟨D ^ (T.sup m - m y) * r y, ?_⟩
      rw [map_mul, hr, ← Algebra.smul_def, smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (f := m) hy)]
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
    | smul c y _ hy =>
      obtain ⟨a, ha⟩ := hy
      exact ⟨c * a, by rw [map_mul, ha, ← Algebra.smul_def, smul_comm]⟩
  have hex : ∃ m : ℕ, J ^ m • S ≤ (1 : Submodule R L) := by
    refine ⟨E * k, Submodule.smul_le.mpr fun c hc x hx ↦ ?_⟩
    have h1 : c ∈ Ideal.span {D ^ k} := by
      rw [← Ideal.span_singleton_pow]
      rw [pow_mul] at hc
      exact Ideal.pow_right_mono hE k hc
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨r, hr⟩ := hk x hx
    rw [mul_smul, ← hr]
    exact Submodule.smul_mem _ _ (Submodule.algebraMap_mem r)
  by_cases h0 : Nat.find hex = 0
  · have h1 := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top, Submodule.top_smul] at h1
    have h2 : f ∈ (1 : Submodule R L) := h1 (Algebra.self_mem_adjoin_singleton R f)
    exact Submodule.mem_one.mp h2
  · exfalso
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 : ¬ J ^ m • S ≤ 1 := Nat.find_min hex (by omega)
    have h2 : J ^ (m + 1) • S ≤ 1 := by
      have h := Nat.find_spec hex
      rwa [hm] at h
    obtain ⟨h, hh, hh1⟩ := SetLike.not_le_iff_exists.mp h1
    have hhS : h ∈ S := Submodule.smul_le_right hh
    have hhI : IsIntegral R h := by
      have : Algebra.IsIntegral R (Algebra.adjoin R {f}) := Algebra.IsIntegral.adjoin fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact hf
      exact (this.isIntegral (⟨h, hhS⟩ : Algebra.adjoin R {f})).map (Algebra.adjoin R {f}).val
    -- `h J ⊆ J`
    have hJh (j : R) (hj : j ∈ J) : ∃ r ∈ J, algebraMap R L r = j • h := by
      have h3 : j • h ∈ (1 : Submodule R L) := h2 (by
        rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul hj hh)
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp h3
      refine ⟨r, ?_, hr⟩
      obtain ⟨p, hp, hp0⟩ := hhI
      have hdeg : p.natDegree ≠ 0 := by
        intro h4
        rw [eq_one_of_monic_natDegree_zero hp h4, eval₂_one] at hp0
        have : Subsingleton L := subsingleton_of_zero_eq_one hp0.symm
        exact hh1 (Submodule.mem_one.mpr ⟨0, Subsingleton.elim _ _⟩)
      refine hJ ⟨p.natDegree, ?_⟩
      have h5 : r ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * j ^ (p.natDegree - i) * r ^ i := by
        refine hinj ?_
        rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hp0
        have h6 := congrArg (fun z ↦ algebraMap R L j ^ p.natDegree * z) hp0
        rw [mul_zero, mul_add, Finset.mul_sum, ← mul_pow, ← Algebra.smul_def, ← hr, add_comm] at h6
        rw [map_neg, map_sum, map_pow, eq_neg_of_add_eq_zero_left h6]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        rw [map_mul, map_mul, map_pow, map_pow, hr, Algebra.smul_def, mul_pow]
        conv_lhs => rw [← Nat.sub_add_cancel hi'.le, pow_add]
        ring
      rw [h5]
      refine neg_mem (sum_mem fun i hi ↦ ?_)
      have hi' := Finset.mem_range.mp hi
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
      exact Ideal.pow_mem_of_mem _ hj _ (by omega)
    obtain ⟨c, hcJ, hc⟩ := hJh D hDJ
    obtain ⟨b, rfl⟩ := hhom c fun j hj ↦ by
      obtain ⟨r, hrJ, hr⟩ := hJh j hj
      refine ⟨r, hrJ, hinj ?_⟩
      rw [map_mul, map_mul, hc, hr, Algebra.smul_def, Algebra.smul_def]
      ring
    refine hh1 (Submodule.mem_one.mpr ⟨b, ?_⟩)
    rw [map_mul, Algebra.smul_def] at hc
    exact hDu.mul_left_cancel hc

/-- A fraction `f / g` is integral: it satisfies a monic equation, written without denominators. -/
def IsIntegralFraction (f g : R) : Prop :=
  ∃ (n : ℕ) (a : ℕ → R), n ≠ 0 ∧ f ^ n + ∑ i ∈ Finset.range n, a i * f ^ i * g ^ (n - i) = 0

/-- **A reduced noetherian local ring that contains all integral fractions is an integrally closed domain.** -/
theorem isDomain_and_isIntegrallyClosed [IsLocalRing R] [IsNoetherianRing R] [IsReduced R]
    (h : ∀ f g : R, g ∈ nonZeroDivisors R → IsIntegralFraction f g → g ∣ f) : IsDomain R ∧ IsIntegrallyClosed R := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  have hzero {x : R} (hx : ∀ p ∈ minimalPrimes R, x ∈ p) : x = 0 := by
    have h1 : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at h1
    exact (mem_nilradical.mp h1).eq_zero
  have hdom : IsDomain R := by
    obtain ⟨p₁, hp₁⟩ : (minimalPrimes R).Nonempty := Set.nonempty_coe_sort.mp (Ideal.nonempty_minimalPrimes bot_ne_top)
    have hp₁' : p₁.IsPrime := hp₁.1.1
    by_cases hone : ∀ p ∈ minimalPrimes R, p = p₁
    · have hbot : p₁ = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        exact hzero fun p hp ↦ by rw [hone p hp]; exact hx
      rw [hbot] at hp₁'
      exact IsDomain.of_bot_isPrime R
    · exfalso
      push Not at hone
      obtain ⟨p₂, hp₂, hne⟩ := hone
      let T : Finset (Ideal R) := hfin.toFinset.erase p₁
      have hT (p : Ideal R) (hp : p ∈ T) : p ∈ minimalPrimes R ∧ p ≠ p₁ := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hp
        exact ⟨hp.2, hp.1⟩
      have hT' (p : Ideal R) (hp : p ∈ minimalPrimes R) (hpne : p ≠ p₁) : p ∈ T :=
        Finset.mem_erase.mpr ⟨hpne, hfin.mem_toFinset.mpr hp⟩
      have hnot {p q : Ideal R} (hp : p ∈ minimalPrimes R) (hq : q ∈ minimalPrimes R) (hpq : p ≠ q) : ¬ p ≤ q := fun hle ↦
        hpq (le_antisymm hle (hq.2 ⟨hp.1.1, bot_le⟩ hle))
      obtain ⟨f, hfT, hf⟩ : ∃ f, (∀ p ∈ T, f ∈ p) ∧ f ∉ p₁ := by
        have h1 : ¬ T.inf id ≤ p₁ := by
          rw [hp₁'.inf_le']
          rintro ⟨p, hp, hle⟩
          exact hnot (hT p hp).1 hp₁ (hT p hp).2 hle
        obtain ⟨f, hf1, hf2⟩ := SetLike.not_le_iff_exists.mp h1
        refine ⟨f, fun p hp ↦ ?_, hf2⟩
        exact (Finset.inf_le hp : T.inf id ≤ id p) hf1
      obtain ⟨g, hg₁, hg⟩ : ∃ g ∈ p₁, ∀ p ∈ T, g ∉ p := by
        by_contra! hcon
        have h1 : (p₁ : Set R) ⊆ ⋃ p ∈ (T : Set (Ideal R)), (p : Set R) := fun x hx ↦ by
          obtain ⟨p, hp, hxp⟩ := hcon x hx
          exact Set.mem_biUnion hp hxp
        obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime p₁ p₁ fun p hp _ _ ↦ (hT p hp).1.1.1).mp h1
        exact hnot hp₁ (hT p hp).1 (hT p hp).2.symm hle
      have hfg : f * g = 0 := hzero fun p hp ↦ by
        by_cases hpp : p = p₁
        · rw [hpp]
          exact Ideal.mul_mem_left _ _ hg₁
        · exact Ideal.mul_mem_right _ _ (hfT p (hT' p hp hpp))
      have hH (p : Ideal R) (hp : p ∈ minimalPrimes R) : f + g ∉ p := by
        intro hmem
        by_cases hpp : p = p₁
        · subst hpp
          exact hf ((Ideal.add_mem_iff_left _ hg₁).mp hmem)
        · exact hg p (hT' p hp hpp) ((Ideal.add_mem_iff_right _ (hfT p (hT' p hp hpp))).mp hmem)
      have hHn : f + g ∈ nonZeroDivisors R := by
        rw [mem_nonZeroDivisors_iff_right]
        intro u hu
        refine hzero fun p hp ↦ ?_
        have hpp : p.IsPrime := hp.1.1
        refine (hpp.mem_or_mem (show u * (f + g) ∈ p by rw [hu]; exact zero_mem _)).resolve_right (hH p hp)
      obtain ⟨e, he⟩ := h f (f + g) hHn ⟨2, fun i ↦ if i = 1 then -1 else 0, two_ne_zero, by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [zero_ne_one, ite_false, ite_true, zero_mul, zero_add, pow_one]
        have h1 : f ^ 2 + -1 * f * (f + g) ^ (2 - 1) = -(f * g) := by norm_num; ring
        rw [h1, hfg, neg_zero]⟩
      have he2 : e * (1 - e) = 0 := by
        have h1 : (e * (1 - e)) * ((f + g) * (f + g)) = 0 := by
          have h2 : (e * (1 - e)) * ((f + g) * (f + g)) = ((f + g) * e) * (f + g) - ((f + g) * e) * ((f + g) * e) := by ring
          rw [h2, ← he]
          have h3 : f * (f + g) - f * f = f * g := by ring
          rw [h3, hfg]
        exact (mem_nonZeroDivisors_iff_right.mp (mul_mem hHn hHn)) _ h1
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
      · have h1 : 1 - e = 0 := by
          rwa [hu.mul_right_eq_zero] at he2
        have h2 : e = 1 := (sub_eq_zero.mp h1).symm
        rw [h2, mul_one, left_eq_add] at he
        exact hg p₂ (hT' p₂ hp₂ hne) (by rw [he]; exact zero_mem _)
      · rw [hu.mul_left_eq_zero] at he2
        rw [he2, mul_zero] at he
        exact hf (by rw [he]; exact zero_mem _)
  refine ⟨hdom, ?_⟩
  let K := FractionRing R
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx ↦ ?_
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hg0 : algebraMap R K g ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  obtain ⟨p, hp, hp0⟩ := hx
  have hdeg : p.natDegree ≠ 0 := by
    intro h4
    rw [eq_one_of_monic_natDegree_zero hp h4, eval₂_one] at hp0
    exact one_ne_zero hp0
  obtain ⟨y, hy⟩ := h f g hg ⟨p.natDegree, p.coeff, hdeg, by
    refine IsFractionRing.injective R K ?_
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hp0
    have h6 := congrArg (fun z ↦ algebraMap R K g ^ p.natDegree * z) hp0
    rw [mul_zero, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg0, add_comm] at h6
    rw [map_zero, map_add, map_sum, map_pow, ← h6]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hpow : algebraMap R K g ^ p.natDegree = algebraMap R K g ^ (p.natDegree - i) * algebraMap R K g ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi'.le]
    rw [map_mul, map_mul, map_pow, map_pow, hpow, div_pow, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hg0)]
    ring⟩
  exact ⟨y, by rw [hy, map_mul, mul_div_cancel_left₀ _ hg0]⟩

end GrauertRemmertCriterion
