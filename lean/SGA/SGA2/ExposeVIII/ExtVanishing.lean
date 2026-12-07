/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.LocalDualityBridge

/-!
# SGA 2, Exposé VIII: vanishing of `Ext^p(T, A)` over a regular ring

Let `A` be a regular ring and `T` a finite `A`-module. If no prime of the support of `T` has
height `p`, then `Ext^p_A(T, A) = 0` (`isZero_ext_of_forall_height_ne`). This is the statement on
modules used in the proof of the finiteness theorem (compare SGA 2 VII.2.3).

Proof. It is enough to see that `Ext^p(T_z, A_z) = 0` for every prime `z` of the support of `T`.
Let `d = dim A_z`. If `p > d` this holds because `A_z` has global dimension `d`. If `p < d`, then
every prime of the support of `T_z` has height `> p`, since a prime of height `≤ p` is contained
in a prime of height `p`. So `dim T_z < d - p`, hence `H^{d-p}(T_z) = 0`, which is dual to
`Ext^p(T_z, A_z)`.
-/

universe u

open CategoryTheory Limits IsLocalRing
open SGA.SGA2.ExposeV

namespace SGA.SGA2.ExposeVIII

private lemma natCast_withBot_le {a b : ℕ} : ((a : ℕ) : WithBot ℕ∞) ≤ ((b : ℕ) : WithBot ℕ∞) ↔
    a ≤ b := Nat.cast_le

/-- In a regular local ring of dimension `d`, a prime of height at most `p ≤ d` is contained in a
prime of height `p`. -/
theorem exists_le_height_eq {B : Type u} [CommRing B] [IsRegularLocalRing B] (d : ℕ)
    (hd : ringKrullDim B = d) (w : Ideal B) [hw : w.IsPrime] (p : ℕ) (hwp : w.height ≤ p)
    (hpd : p ≤ d) : ∃ w' : PrimeSpectrum B, w ≤ w'.asIdeal ∧ w'.asIdeal.height = p := by
  have hform : ∀ q : PrimeSpectrum B,
      (q.asIdeal.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q.asIdeal) = d := fun q => by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal),
      regularLocal_atPrime_dimension_add_quotient, hd]
  obtain ⟨h, hh⟩ : ∃ h : ℕ, w.height = h :=
    ⟨w.height.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top p) hwp)).symm⟩
  have hhp : h ≤ p := by rw [hh] at hwp; exact_mod_cast hwp
  -- the dimension of `B ⧸ w` is `d - h`
  have hquot : ((d - h : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ w) := by
    have h0 := hform ⟨w, hw⟩
    change (w.height : WithBot ℕ∞) + ringKrullDim (B ⧸ w) = d at h0
    rw [hh] at h0
    by_contra hlt
    push Not at hlt
    have hk : ringKrullDim (B ⧸ w) ≠ ⊥ := by
      intro hb
      rw [hb] at h0
      simp at h0
    obtain ⟨k, hk'⟩ := WithBot.ne_bot_iff_exists.mp hk
    rw [← hk'] at h0 hlt
    have hkt : k ≠ ⊤ := by
      rintro rfl
      exact absurd hlt (by simp)
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hkt
    have h1 : h + m = d := by exact_mod_cast h0
    have h2 : m < d - h := by
      by_contra hge
      exact absurd hlt (not_lt.mpr (natCast_withBot_le.mpr (not_lt.mp hge)))
    omega
  rw [ringKrullDim_quotient] at hquot
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp (show (((d - h : ℕ) : ℕ) : WithBot ℕ∞) ≤
    Order.krullDim (PrimeSpectrum.zeroLocus (w : Set B)) from hquot)
  -- the prime number `p - h` of the chain
  have hlt : p - h < l.length + 1 := by omega
  let j : Fin (l.length + 1) := ⟨p - h, hlt⟩
  let q : PrimeSpectrum B := (l j).1
  have hwq : w ≤ q.asIdeal := (l j).2
  refine ⟨q, hwq, le_antisymm ?_ ?_⟩
  · -- `dim B ⧸ q ≥ d - p`
    have hdq : ((d - p : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ q.asIdeal) := by
      rw [ringKrullDim_quotient]
      let l' : LTSeries (PrimeSpectrum.zeroLocus (q.asIdeal : Set B)) :=
        LTSeries.mk (d - p) (fun i => ⟨(l ⟨p - h + i, by omega⟩).1, by
          change q.asIdeal ≤ ((l ⟨p - h + i, _⟩).1).asIdeal
          exact (l.monotone (show j ≤ ⟨p - h + i, by omega⟩ from by simp [j, Fin.le_def]))⟩)
          (fun a b hab => l.strictMono
            (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) (p - h))))
      exact_mod_cast Order.LTSeries.length_le_krullDim l'
    have h0 := hform q
    have hfin : q.asIdeal.height ≠ ⊤ := by
      intro ht
      rw [ht] at h0
      have : ringKrullDim (B ⧸ q.asIdeal) ≠ ⊥ := by
        intro hb; rw [hb] at hdq; simp at hdq
      obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp this
      rw [← hk] at h0
      exact absurd h0 (by norm_cast; simp)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm] at h0 ⊢
    have h1 : ((m + (d - p) : ℕ) : WithBot ℕ∞) ≤ (d : ℕ) := by
      rw [← h0, Nat.cast_add]; exact add_le_add_right hdq _
    have h2 : m + (d - p) ≤ d := natCast_withBot_le.mp h1
    exact_mod_cast (show m ≤ p by omega)
  · -- `height q ≥ h + (p - h)`
    have hstep : ∀ i : ℕ, ∀ hi : i < l.length + 1,
        ((h + i : ℕ) : ℕ∞) ≤ ((l ⟨i, hi⟩).1).asIdeal.height := by
      intro i
      induction i with
      | zero =>
        intro hi
        rw [Nat.add_zero, ← hh]
        exact Ideal.height_mono (l ⟨0, hi⟩).2
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hlt' : ((l ⟨i, by omega⟩).1) < ((l ⟨i + 1, hi⟩).1) :=
          l.strictMono (by simp [Fin.lt_def])
        have h1 := Ideal.height_add_one_le_of_lt_of_isPrime
          (I := ((l ⟨i, by omega⟩).1).asIdeal) (J := ((l ⟨i + 1, hi⟩).1).asIdeal) hlt'
        calc ((h + (i + 1) : ℕ) : ℕ∞) = ((h + i : ℕ) : ℕ∞) + 1 := by push_cast; ring
          _ ≤ ((l ⟨i, by omega⟩).1).asIdeal.height + 1 := add_le_add_left hprev 1
          _ ≤ _ := h1
    have := hstep (p - h) hlt
    rwa [show h + (p - h) = p by omega] at this

/-- Over a regular local ring `B` of dimension `d > p`, if no prime of the support of the finite
module `T` has height `p`, then `Ext^p_B(T, B) = 0`. -/
theorem isZero_ext_of_forall_height_ne_of_lt {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (d : ℕ) (hd : ringKrullDim B = d) (T : ModuleCat.{u} B) [Module.Finite B T] (p : ℕ)
    (hpd : p < d) (h : ∀ z ∈ Module.support B T, z.asIdeal.height ≠ p) :
    IsZero (moduleExtValue T (ModuleCat.of B B) p) := by
  have hform : ∀ q : PrimeSpectrum B,
      (q.asIdeal.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q.asIdeal) = d := fun q => by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal),
      regularLocal_atPrime_dimension_add_quotient, hd]
  -- every prime of the support has height `> p`
  have hgt : ∀ z ∈ Module.support B T, (p : ℕ∞) < z.asIdeal.height := by
    intro z hz
    by_contra hle
    push Not at hle
    obtain ⟨w, hzw, hw⟩ := exists_le_height_eq d hd z.asIdeal p hle hpd.le
    exact h w (Module.mem_support_mono hzw hz) hw
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.length_eq_zero_iff (R := B),
    ← regularLocal_localCohomology_length_eq_ext d hd (d - p) p (by omega) T,
    Module.length_eq_zero_iff, ← ModuleCat.isZero_iff_subsingleton]
  by_cases hT : Subsingleton T
  · exact (localCohomology (maximalIdeal B) (d - p)).map_isZero (ModuleCat.isZero_of_subsingleton T)
  · have hnt : Nontrivial T := not_subsingleton_iff_nontrivial.mp hT
    -- `dim T < d - p`
    have hdim : Module.supportDim B T < ((d - p : ℕ) : WithBot ℕ∞) := by
      rw [← not_le]
      intro hle
      obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp (show (((d - p : ℕ) : ℕ) : WithBot ℕ∞) ≤
        Order.krullDim (Module.support B T) from hle)
      let z := l.head
      have hquot : ((d - p : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ z.1.asIdeal) := by
        rw [ringKrullDim_quotient]
        let l' : LTSeries (PrimeSpectrum.zeroLocus (z.1.asIdeal : Set B)) :=
          LTSeries.mk l.length (fun i => ⟨(l i).1, l.monotone (Fin.zero_le i)⟩)
            (fun a b hab => l.strictMono hab)
        have := Order.LTSeries.length_le_krullDim l'
        change ((l.length : ℕ) : WithBot ℕ∞) ≤ _ at this
        rwa [hl] at this
      have h0 := hform z.1
      have h1 := hgt z.1 z.2
      have h2 : ((p + 1 : ℕ) : WithBot ℕ∞) + ((d - p : ℕ) : WithBot ℕ∞) ≤ d := by
        rw [← h0]
        refine add_le_add ?_ hquot
        have : ((p : ℕ∞) + 1) ≤ z.1.asIdeal.height := Order.add_one_le_of_lt h1
        exact_mod_cast this
      have h3 : p + 1 + (d - p) ≤ d := by exact_mod_cast h2
      omega
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.supportDim B T = n := by
      obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp
        (Module.supportDim_ne_bot_of_nontrivial (R := B) (M := T))
      have hkt : k ≠ ⊤ := by
        rintro rfl
        rw [← hk] at hdim
        exact absurd hdim (by simp)
      obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hkt
      exact ⟨m, hk.symm⟩
    rw [hn] at hdim
    exact localRing_localCohomology_isZero_of_gt_moduleDim T n hn (d - p) (by exact_mod_cast hdim)

/-- Let `A` be a regular ring and `T` a finite `A`-module. If no prime of the support of `T` has
height `p`, then `Ext^p_A(T, A) = 0`. -/
theorem isZero_ext_of_forall_height_ne {A : Type u} [CommRing A] [IsRegularRing A]
    (T : ModuleCat.{u} A) [Module.Finite A T] (p : ℕ)
    (h : ∀ z ∈ Module.support A T, z.asIdeal.height ≠ p) :
    IsZero (moduleExtValue T (ModuleCat.of A A) p) := by
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.support_eq_empty_iff (R := A),
    Set.eq_empty_iff_forall_notMem]
  intro z hz
  refine not_subsingleton_iff_nontrivial.mpr (Module.mem_support_iff.mp hz) ?_
  rw [localizedModule_ext_ring_subsingleton_iff z.asIdeal.primeCompl T p,
    ← ModuleCat.isZero_iff_subsingleton]
  let B := Localization.AtPrime z.asIdeal
  let Tz : ModuleCat.{u} B := T.localizedModule z.asIdeal.primeCompl
  let g := T.localizedModuleMkLinearMap z.asIdeal.primeCompl
  have hg : IsLocalizedModule z.asIdeal.primeCompl g :=
    T.localizedModule_isLocalizedModule z.asIdeal.primeCompl
  have hfin : Module.Finite B Tz := Module.Finite.of_isLocalizedModule z.asIdeal.primeCompl g
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim B = d :=
    ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm⟩
  rcases lt_or_ge d p with hdp | hdp
  · exact regularLocal_moduleExt_isZero_of_gt d hd Tz (ModuleCat.of B B) p hdp
  -- the support of `T_z`
  have hsupp : ∀ w ∈ Module.support B Tz, w.asIdeal.height ≠ p := by
    intro w hw
    have hw' : PrimeSpectrum.comap (algebraMap A B) w ∈ Module.support A T := by
      obtain ⟨t, ht⟩ := Module.mem_support_iff_exists_annihilator.mp hw
      obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj z.asIdeal.primeCompl g t
      have hms' : (s : A) • t = g m := hms
      refine Module.mem_support_iff_exists_annihilator.mpr ⟨m, fun a ha => ?_⟩
      change algebraMap A B a ∈ w.asIdeal
      refine ht ((Submodule.mem_annihilator_span_singleton _ _).mpr ?_)
      have ha' : a • m = 0 := (Submodule.mem_annihilator_span_singleton _ _).mp ha
      refine IsLocalizedModule.smul_injective g s ?_
      change (s : A) • (algebraMap A B a • t) = (s : A) • (0 : Tz)
      rw [smul_zero, algebraMap_smul, smul_comm, hms', ← map_smul, ha', map_zero]
    have := h _ hw'
    rwa [show (PrimeSpectrum.comap (algebraMap A B) w).asIdeal.height = w.asIdeal.height from
      IsLocalization.height_under z.asIdeal.primeCompl w.asIdeal] at this
  rcases hdp.lt_or_eq with hlt | heq
  · exact isZero_ext_of_forall_height_ne_of_lt d hd Tz p hlt hsupp
  · -- `p = d`: then `T_z = 0`
    have hz0 : IsZero Tz := by
      rw [ModuleCat.isZero_iff_subsingleton]
      by_contra hne
      have hzT : z ∈ Module.support A T := by
        rw [Module.mem_support_iff]
        exact (IsLocalizedModule.iso z.asIdeal.primeCompl g).toEquiv.nontrivial_congr.mpr
          (not_subsingleton_iff_nontrivial.mp hne)
      refine h z hzT ?_
      have h1 : (z.asIdeal.height : WithBot ℕ∞) = ((d : ℕ) : WithBot ℕ∞) :=
        (IsLocalization.AtPrime.ringKrullDim_eq_height z.asIdeal B).symm.trans hd
      rw [heq]
      exact_mod_cast h1
    have : HasProjectiveDimensionLT Tz 0 := (hasProjectiveDimensionLT_zero_iff_isZero Tz).mpr hz0
    exact (SGA.SGA2.ExposeIII.isZero_moduleExt_iff_subsingleton_ext Tz (ModuleCat.of B B) p).mpr
      (HasProjectiveDimensionLT.subsingleton Tz 0 p (Nat.zero_le p) (ModuleCat.of B B))

end SGA.SGA2.ExposeVIII
