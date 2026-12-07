/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.IntegralClosure.GoingDown
import SGA.Foundations.CommAlg.Normal
import SGA.Foundations.Dimension.Integral
import SGA.Foundations.Ramification.RootKillsInertia

/-!
# After adding a root, the inertia groups in codimension one are trivial

Let a finite group `G` act on two noetherian normal domains `N ⊆ N'`, with `N'` integral over `N`. Let `c ≠ 0` be an element of `N` such that the
inertia groups of `G` are trivial at the points of `N` where `c ≠ 0`. Let `x ∈ N'` be fixed by `G`, with `x ^ n = c`, where `n` is a high power of the
order of `G`, and suppose that this order is invertible. Then the inertia groups of `G` are trivial at all the points of codimension one of `N'`
(`eq_one_of_mem_inertia_of_root`). How high the power has to be depends only on `N` and `c` (`exists_forall_notMem_maximalIdeal_pow`).
-/

open IsLocalRing

namespace Ideal

section Localization

variable {N : Type*} [CommRing N] {G : Type*} [Group G] [MulSemiringAction G N] (P : Ideal N) [P.IsPrime]

/-- An element of the inertia group of `P` acts on the local ring at `P`, trivially on the residue field. -/
theorem exists_ringEquiv_localization_of_mem_inertia {g : G} (hg : g ∈ P.inertia G) :
    ∃ σ : Localization.AtPrime P ≃+* Localization.AtPrime P, (∀ x, σ (algebraMap N _ x) = algebraMap N _ (g • x)) ∧
      ∀ y, σ y - y ∈ maximalIdeal (Localization.AtPrime P) := by
  have hmem : ∀ (h : G), h ∈ P.inertia G → ∀ x, x ∈ P → h • x ∈ P := fun h hh x hx => by
    have := add_mem (hh x) hx
    simpa using this
  have hiff : ∀ x, g • x ∈ P ↔ x ∈ P := fun x => by
    refine ⟨fun h => ?_, hmem g hg x⟩
    have := hmem g⁻¹ (inv_mem hg) _ h
    rwa [inv_smul_smul] at this
  let e : N ≃+* N := MulSemiringAction.toRingEquiv G N g
  have H : P.primeCompl.map e.toMonoidHom = P.primeCompl := by
    ext x
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun h => hy ((hiff y).1 h)
    · intro hx
      refine ⟨g⁻¹ • x, fun h => hx ?_, smul_inv_smul g x⟩
      have := (hiff _).2 h
      rwa [smul_inv_smul] at this
  let σ := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime P) e H
  have hσ : ∀ x, σ (algebraMap N _ x) = algebraMap N _ (g • x) := fun x => IsLocalization.ringEquivOfRingEquiv_eq _ _
  refine ⟨σ, hσ, fun y => ?_⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl y
  have hs1 : σ y * algebraMap N _ (g • (s : N)) = algebraMap N _ (g • a) := by rw [← hσ, ← hσ, ← map_mul, hs]
  have hu1 : IsUnit (algebraMap N (Localization.AtPrime P) s) := IsLocalization.map_units _ s
  have hu2 : IsUnit (algebraMap N (Localization.AtPrime P) (g • (s : N))) := by
    rw [← hσ]
    exact hu1.map σ
  have hP : ∀ z ∈ P, algebraMap N (Localization.AtPrime P) z ∈ maximalIdeal (Localization.AtPrime P) := fun z hz =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P z).2 hz
  have key : (σ y - y) * (algebraMap N _ (g • (s : N)) * algebraMap N _ s) =
      algebraMap N (Localization.AtPrime P) ((g • a - a) * s - a * (g • (s : N) - s)) := by
    have e1 : (σ y - y) * (algebraMap N _ (g • (s : N)) * algebraMap N _ s) =
        (σ y * algebraMap N _ (g • (s : N))) * algebraMap N _ s - (y * algebraMap N _ s) * algebraMap N _ (g • (s : N)) := by ring
    rw [e1, hs1, hs, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    ring
  have h1 : (σ y - y) * (algebraMap N _ (g • (s : N)) * algebraMap N _ s) ∈ maximalIdeal (Localization.AtPrime P) := by
    rw [key]
    exact hP _ (sub_mem (P.mul_mem_right _ (hg a)) (P.mul_mem_left _ (hg s)))
  exact (Ideal.mul_unit_mem_iff_mem _ (hu2.mul hu1)).1 h1

end Localization

/-- A prime of height one which contains `c ≠ 0` is minimal among the primes which contain `c`. -/
theorem mem_minimalPrimes_span_of_height_eq_one {N : Type*} [CommRing N] [IsDomain N] [IsNoetherianRing N] {c : N} (hc : c ≠ 0) (P : Ideal N)
    [P.IsPrime] (hP : P.height = 1) (hcP : c ∈ P) : P ∈ (Ideal.span {c}).minimalPrimes := by
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {c}) (J := P) ((Ideal.span_singleton_le_iff_mem _).2 hcP)
  have hpp := hp.1.1
  rcases hle.lt_or_eq with h | h
  · have h1 := Ideal.height_strict_mono_of_isPrime h
    rw [hP] at h1
    have h2 : p = ⊥ := Ideal.height_eq_zero_iff_eq_bot.1 (Order.lt_one_iff.1 h1)
    rw [h2] at hp
    exact (hc ((Ideal.mem_bot).1 (hp.1.2 (Ideal.mem_span_singleton_self c)))).elim
  · exact h ▸ hp

/-- The local ring of a noetherian normal domain at a prime of height one is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_of_height_eq_one {N : Type*} [CommRing N] [IsDomain N] [IsNoetherianRing N]
    [IsIntegrallyClosed N] (P : Ideal N) [P.IsPrime] (hP : P.height = 1) : IsDiscreteValuationRing (Localization.AtPrime P) := by
  have hP0 : P ≠ ⊥ := fun h => by
    rw [Ideal.height_eq_zero_iff_eq_bot.2 h] at hP
    exact zero_ne_one hP
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  refine IsIntegrallyClosed.isDiscreteValuationRing_localization hb0 P ?_
  refine Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes N (N ⧸ Ideal.span {b}) ?_
  rw [Ideal.annihilator_quotient]
  exact mem_minimalPrimes_span_of_height_eq_one hb0 P hP hb

/-- Let `c ≠ 0` be an element of a noetherian domain. There is a number `M` such that `c` is not in the power `M + 1` of the maximal ideal of
the local ring at any prime of height one. -/
theorem exists_forall_notMem_maximalIdeal_pow {N : Type*} [CommRing N] [IsDomain N] [IsNoetherianRing N] {c : N} (hc : c ≠ 0) :
    ∃ M : ℕ, ∀ (P : Ideal N) [P.IsPrime], P.height = 1 →
      algebraMap N (Localization.AtPrime P) c ∉ maximalIdeal (Localization.AtPrime P) ^ (M + 1) := by
  classical
  have hex : ∀ (P : Ideal N) [P.IsPrime], ∃ m : ℕ,
      algebraMap N (Localization.AtPrime P) c ∉ maximalIdeal (Localization.AtPrime P) ^ (m + 1) := by
    intro P _
    by_contra hcon
    push Not at hcon
    have : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    have h1 : algebraMap N (Localization.AtPrime P) c ∈ (⨅ k : ℕ, maximalIdeal (Localization.AtPrime P) ^ k : Ideal _) := by
      rw [Ideal.mem_iInf]
      intro k
      rcases k with _ | k
      · simp
      · exact hcon k
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance)] at h1
    exact hc (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors (h1.trans (map_zero _).symm))
  have hfin : ((Ideal.span {c}).minimalPrimes).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing N _
  let f : Ideal N → ℕ := fun P => if hP : P.IsPrime then (hex P).choose else 0
  obtain ⟨M, hM⟩ : ∃ M, ∀ P ∈ (Ideal.span {c}).minimalPrimes, f P ≤ M := by
    obtain ⟨M, hM⟩ := (hfin.image f).bddAbove
    exact ⟨M, fun P hP => hM ⟨P, hP, rfl⟩⟩
  refine ⟨M, fun P hP hP1 hmem => ?_⟩
  have hcP : c ∈ P := by
    have h1 := Ideal.pow_le_self (Nat.succ_ne_zero M) hmem
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P c).1 h1
  have hmin : P ∈ (Ideal.span {c}).minimalPrimes := mem_minimalPrimes_span_of_height_eq_one hc P hP1 hcP
  have h2 := hM P hmin
  have h3 : f P = (hex P).choose := dite_eq_left hP
  refine (hex P).choose_spec (Ideal.pow_le_pow_right ?_ hmem)
  rw [← h3]
  exact Nat.succ_le_succ h2

/-- Let a finite group `G`, of invertible order, act on two noetherian normal domains, compatibly with an integral injection `N → N'`. Let `c` be an
element of `N` such that the inertia groups are trivial at the points where `c ≠ 0`, and `M` such that the valuations of `c` in codimension one are at
most `M`. If `x ∈ N'` is fixed by `G`, and `x` to the power `|G| ^ M` is `c`, then the inertia groups of `G` at the points of codimension one of `N'`
are trivial. -/
theorem eq_one_of_mem_inertia_of_root {N N' : Type*} [CommRing N] [IsDomain N] [IsNoetherianRing N] [IsIntegrallyClosed N]
    [CommRing N'] [IsDomain N'] [IsNoetherianRing N'] [IsIntegrallyClosed N'] [Algebra N N'] [Algebra.IsIntegral N N'] [FaithfulSMul N N']
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G N] [MulSemiringAction G N'] [SMulDistribClass G N N'] [FaithfulSMul G N]
    (hGu : IsUnit (Nat.card G : N)) {c : N} (hc : ∀ (P : Ideal N) [P.IsPrime], c ∉ P → ∀ g ∈ P.inertia G, g = 1) {M : ℕ}
    (hM : ∀ (P : Ideal N) [P.IsPrime], P.height = 1 →
      algebraMap N (Localization.AtPrime P) c ∉ maximalIdeal (Localization.AtPrime P) ^ (M + 1))
    {x : N'} (hx : ∀ g : G, g • x = x) (hxc : x ^ (Nat.card G ^ M) = algebraMap N N' c) (Q : Ideal N') [Q.IsPrime] (hQ : Q.height = 1)
    (g : G) (hg : g ∈ Q.inertia G) : g = 1 := by
  let P : Ideal N := Q.under N
  have hsmul : ∀ (g : G) (y : N), algebraMap N N' (g • y) = g • algebraMap N N' y := fun g y => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one]
  have hle : ∀ g ∈ Q.inertia G, g ∈ P.inertia G := fun g hg y => by
    change algebraMap N N' (g • y - y) ∈ Q
    rw [map_sub, hsmul]
    exact hg _
  have hPht : P.height = 1 := (Ideal.height_eq_height_under_of_hasGoingDown (R := N) Q).symm.trans hQ
  by_cases hcP : c ∈ P
  swap
  · exact hc P hcP g (hle g hg)
  have hP : IsDiscreteValuationRing (Localization.AtPrime P) := isDiscreteValuationRing_localization_of_height_eq_one P hPht
  have hQ' : IsDiscreteValuationRing (Localization.AtPrime Q) := isDiscreteValuationRing_localization_of_height_eq_one Q hQ
  by_contra hg1
  -- an element of prime order in the inertia group
  let I := Q.inertia G
  have hI : Nat.card I ≠ 1 := fun h => by
    have : Subsingleton I := (Nat.card_eq_one_iff_unique.1 h).1
    exact hg1 (congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : I) 1))
  obtain ⟨ℓ, hℓ, hℓI⟩ := Nat.exists_prime_and_dvd hI
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨⟨h, hh⟩, hord⟩ := exists_prime_orderOf_dvd_card' (G := I) ℓ hℓI
  have hh1 : h ^ ℓ = 1 := by
    have e := pow_orderOf_eq_one (⟨h, hh⟩ : I)
    rw [hord] at e
    exact congrArg Subtype.val e
  have hhne : h ≠ 1 := by
    rintro rfl
    have e : (⟨1, hh⟩ : I) = 1 := rfl
    rw [e, orderOf_one] at hord
    exact hℓ.one_lt.ne hord
  have hℓG : ℓ ∣ Nat.card G := hℓI.trans (Subgroup.card_subgroup_dvd_card I)
  -- the action on the local rings
  obtain ⟨σ, hσ, hσm⟩ := exists_ringEquiv_localization_of_mem_inertia Q hh
  obtain ⟨τ, hτ, -⟩ := exists_ringEquiv_localization_of_mem_inertia P (hle h hh)
  let i : Localization.AtPrime P →+* Localization.AtPrime Q := Localization.localRingHom P Q (algebraMap N N') rfl
  have hi : ∀ y, i (algebraMap N _ y) = algebraMap N' _ (algebraMap N N' y) := fun y => Localization.localRingHom_to_map P Q _ rfl y
  have hiloc : IsLocalHom i := Localization.isLocalHom_localRingHom P Q _ rfl
  have hiinj : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl y
    have h1 : i (algebraMap N _ a) = 0 := by rw [← hs, map_mul, hy, zero_mul]
    rw [hi] at h1
    have h2 : a = 0 := FaithfulSMul.algebraMap_injective N N'
      ((IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
    simp only [h2, map_zero] at hs
    exact (IsLocalization.map_units (Localization.AtPrime P) s).mul_left_eq_zero.1 hs
  have hστ : ∀ y, σ (i y) = i (τ y) := fun y => by
    have e : (σ : _ →+* _).comp i = i.comp (τ : _ →+* _) := by
      refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun y => ?_)
      change σ (i (algebraMap N _ y)) = i (τ (algebraMap N _ y))
      rw [hi, hσ, hτ, hi, hsmul]
    exact RingHom.congr_fun e y
  have hσℓ : ∀ y, (σ : Localization.AtPrime Q → Localization.AtPrime Q)^[ℓ] y = y := fun y => by
    have hit : ∀ k z, (σ : Localization.AtPrime Q → Localization.AtPrime Q)^[k] (algebraMap N' _ z) = algebraMap N' _ (h ^ k • z) := by
      intro k
      induction k with
      | zero => intro z; simp
      | succ k ih => intro z; rw [Function.iterate_succ_apply', ih, hσ, pow_succ', mul_smul]
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj Q.primeCompl y
    have hu : IsUnit (algebraMap N' (Localization.AtPrime Q) s) := IsLocalization.map_units _ s
    refine hu.mul_right_cancel ?_
    have e := iterate_map_mul σ ℓ y (algebraMap N' _ s)
    rw [hs, hit, hit, hh1, one_smul, one_smul] at e
    rw [hs, ← e]
  have hℓu : IsUnit (ℓ : Localization.AtPrime P) := by
    obtain ⟨k, hk⟩ := hℓG
    have h1 : IsUnit (Nat.card G : Localization.AtPrime P) := by
      have := hGu.map (algebraMap N (Localization.AtPrime P))
      rwa [map_natCast] at this
    rw [hk, Nat.cast_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  refine hhne (FaithfulSMul.eq_of_smul_eq_smul (α := N) fun y => ?_)
  rw [one_smul]
  have e := IsDiscreteValuationRing.ringEquiv_eq_self_of_root i hiinj σ τ hστ hσm hℓ hℓu hσℓ (x := algebraMap N' _ x)
    (by rw [hσ, hx]) (c := algebraMap N _ c) (M := M) (n := Nat.card G ^ M) (pow_dvd_pow_of_dvd hℓG M)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P c).2 hcP) (hM P hPht) (by rw [← map_pow, hxc, hi]) (algebraMap N _ y)
  rw [hτ] at e
  exact IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors e

end Ideal
