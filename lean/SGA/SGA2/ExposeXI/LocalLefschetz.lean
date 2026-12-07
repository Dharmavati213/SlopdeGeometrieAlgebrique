/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Parafactorial
import StacksFrontier.AlgebraicGeometry.Algebraization.PuncturedSpectrumPicardInjectivityDepthFour
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersectionPicardTrivial
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PicardSurjectivePuncturedSpectrum

/-!
# SGA 2, Exposé XI, 3.16–3.17: the local Lefschetz theorems for the Picard group

Let `A` be a noetherian local ring, `t ∈ 𝔪` an `A`-regular element, `B = A/tA`, `X` and `Y` the
punctured spectra of `A` and `B` (`Y = X ∩ V(t)`). SGA 2 XI.3.16: if `A` is a quotient of a regular
ring, `t`-adically complete, `depth 𝒪_{X,y} ≥ 2` at the closed points `y` of `X` and
`depth B ≥ 3`, then `Pic(X) → Pic(Y)` is injective; so if `B` is parafactorial, so is `A`.
XI.3.17: if moreover `depth 𝒪_{X,y} ≥ 3` at the closed points of `Y`, `depth B ≥ 4` and `𝒪_{X,y}`
is parafactorial at the closed points `y` of `X` off `Y`, then `Pic(X) → Pic(Y)` is bijective, and
`A` is parafactorial iff `B` is.

SGA derives both from the global theory (XI.2.2, XI.3.12, via `Lef` and `Leff` of Exposé X). The
Stacks Project proves them directly, with fewer hypotheses: injectivity is [Stacks, Tag 0FIX]
(the core, `Stacks.Algebraization.picRestrictionInjective_of_three_le_depth_quotient`, needs only
`depth B ≥ 3`), surjectivity is [Stacks, Tag 0F2F] (with [Stacks, Tag 0F2D]).

`Pic` is the Picard group of the Stacks Project in Lean, `Y` is
`Stacks.Algebraization.puncturedClosedFibre A t` (the part of `Spec B` over `X`, which is the
punctured spectrum of `B`), and `Pic(X) → Pic(Y)` is `Stacks.Picard.schemePullbackClass` of the
restriction `Y ⟶ X` of the closed immersion `Spec B ⟶ Spec A`
(`Stacks.Algebraization.puncturedClosedFibreRestriction`). The depth of `B` is its depth as an
`A`-module, which is its depth as a local ring.

## Hypothesis e) of XI.3.17

Both the translation and the French text (arXiv:math/0511279, p. 107) read "for every closed `y`
of `X`, `y ∈ Y`". The proof applies XI.3.12 3) at the points of `X ∖ U`, `U` an open
neighbourhood of `Y`, which are closed points of `X` *not* in `Y`; and [Stacks, Tag 0F2F] asks
for the hypothesis at the maximal ideals of `A_t`, which are closed points of `X` off `Y`
(`eq_maximalIdeal_of_lt_of_forall_lt`, from Krull's principal ideal theorem). So e) must be read
"`y ∉ Y`", which is what is formalized.

## Main results

* XI.3.16: `injective_schemePullbackClass_puncturedClosedFibre`,
  `isParafactorial_of_isParafactorial_quotient`.
* XI.3.17, with e) read at `y ∉ Y`: `bijective_schemePullbackClass_puncturedClosedFibre`,
  `isParafactorial_iff_isParafactorial_quotient`.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXI

/-! ### The closed points of `X` off `Y` -/

/-- In a noetherian local domain `B` of dimension `≥ 2` (witnessed by a prime `⊥ < q < 𝔪`),
for every nonzero `t ∈ 𝔪` some nonzero prime avoids `t`. -/
theorem exists_isPrime_ne_bot_notMem {B : Type*} [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsNoetherianRing B] {t : B} (ht : t ∈ maximalIdeal B) (ht0 : t ≠ 0) (q : Ideal B)
    [q.IsPrime] (hq0 : ⊥ < q) (hqm : q < maximalIdeal B) :
    ∃ r : Ideal B, r.IsPrime ∧ r ≠ ⊥ ∧ t ∉ r := by
  classical
  have hm2 : (2 : ℕ∞) ≤ (maximalIdeal B).height := by
    have h1 := Ideal.height_strict_mono_of_isPrime hq0
    have h2 := Ideal.height_strict_mono_of_isPrime hqm
    have : (⊥ : Ideal B).height = 0 := by simp
    rw [this] at h1
    have h1' : 1 ≤ q.height := Order.one_le_iff_pos.mpr h1
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ q.height + 1 := by gcongr
      _ ≤ (maximalIdeal B).height := Order.add_one_le_of_lt h2
  set S := (Ideal.span {t}).minimalPrimes with hS
  have hSfin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing B _
  have hSprime : ∀ P ∈ S, P.IsPrime := fun P hP ↦ hP.1.1
  have hSheight : ∀ P ∈ S, P.height ≤ 1 := fun P hP ↦
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  -- some `x ∈ 𝔪` avoids every minimal prime of `t`
  obtain ⟨x, hxm, hxS⟩ : ∃ x ∈ maximalIdeal B, ∀ P ∈ S, x ∉ P := by
    by_contra hcon
    push Not at hcon
    have hsub : (maximalIdeal B : Set B) ⊆ ⋃ P ∈ hSfin.toFinset, (P : Set B) := by
      intro x hx
      obtain ⟨P, hP, hxP⟩ := hcon x hx
      exact Set.mem_biUnion (hSfin.mem_toFinset.2 hP) hxP
    have hsub' : (maximalIdeal B : Set B) ⊆ ⋃ P ∈ (hSfin.toFinset : Set (Ideal B)), id P := by
      simpa using hsub
    obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun P hP _ _ ↦ hSprime P (hSfin.mem_toFinset.1 hP))).1 hsub'
    have hPm : P = maximalIdeal B :=
      ((maximalIdeal.isMaximal B).eq_of_le (hSprime P (hSfin.mem_toFinset.1 hP)).ne_top hle).symm
    have := hSheight P (hSfin.mem_toFinset.1 hP)
    rw [hPm] at this
    exact absurd (hm2.trans this) (by norm_num)
  have hS0 : ∃ P ∈ S, True := by
    obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).2 ht)
    exact ⟨P, hP, trivial⟩
  have hx0 : x ≠ 0 := by
    obtain ⟨P, hP, -⟩ := hS0
    rintro rfl
    exact hxS P hP P.zero_mem
  obtain ⟨r, hr, hrm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 hxm)
  have hrprime : r.IsPrime := hr.1.1
  have hxr : x ∈ r := hr.1.2 (Ideal.mem_span_singleton_self x)
  have hr0 : r ≠ ⊥ := fun h ↦ hx0 (by simpa [h] using hxr)
  refine ⟨r, hrprime, hr0, fun htr ↦ ?_⟩
  obtain ⟨P, hP, hPr⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 htr)
  have hPprime : P.IsPrime := hP.1.1
  have hP0 : ⊥ < P := by
    refine bot_lt_iff_ne_bot.2 fun h ↦ ht0 ?_
    have : t ∈ P := hP.1.2 (Ideal.mem_span_singleton_self t)
    simpa [h] using this
  rcases hPr.lt_or_eq with hlt | heq
  · have h1 := Ideal.height_strict_mono_of_isPrime hP0
    have h2 := Ideal.height_strict_mono_of_isPrime hlt
    have h3 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ r hr
    have : (⊥ : Ideal B).height = 0 := by simp
    rw [this] at h1
    have h1' : 1 ≤ P.height := Order.one_le_iff_pos.mpr h1
    have : 1 + 1 ≤ r.height := (add_le_add h1' le_rfl).trans (Order.add_one_le_of_lt h2)
    exact absurd (this.trans h3) (by norm_num)
  · exact hxS P hP (heq ▸ hxr)

/-- Let `A` be a noetherian local ring and `t ∈ 𝔪`. A prime `𝔭 ∌ t` maximal among the primes not
containing `t` (a maximal ideal of `A_t`) is a closed point of the punctured spectrum: every prime
strictly containing `𝔭` is `𝔪`. (Krull's principal ideal theorem, through
`exists_isPrime_ne_bot_notMem`.) -/
theorem eq_maximalIdeal_of_lt_of_forall_lt {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {t : A} (ht : t ∈ maximalIdeal A) {p : Ideal A} [p.IsPrime]
    (htp : t ∉ p) (hmax : ∀ q : Ideal A, q.IsPrime → p < q → t ∈ q) {q : Ideal A} [q.IsPrime]
    (hpq : p < q) : q = maximalIdeal A := by
  by_contra hqm
  have hqm' : q < maximalIdeal A := lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hqm
  have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.ne_top ‹_›)
  have : IsLocalRing (A ⧸ p) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hmB : (maximalIdeal A).map (Ideal.Quotient.mk p) = maximalIdeal (A ⧸ p) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hcomap : ∀ I : Ideal A, p ≤ I →
      (I.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = I :=
    fun I hI ↦ by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.2 hI]
  have hqB : (q.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hpq.le)
  obtain ⟨r, hr, hr0, htr⟩ := exists_isPrime_ne_bot_notMem (B := A ⧸ p)
    (t := Ideal.Quotient.mk p t) (hmB ▸ Ideal.mem_map_of_mem _ ht)
    (fun h ↦ htp (Ideal.Quotient.eq_zero_iff_mem.1 h)) (q.map (Ideal.Quotient.mk p))
    (bot_lt_iff_ne_bot.2 fun h ↦ hpq.ne' (le_antisymm (by
      have := hcomap q hpq.le
      rw [h, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
      exact this.symm.le) hpq.le))
    (by
      rw [← hmB]
      refine lt_of_le_of_ne (Ideal.map_mono hqm'.le) fun h ↦ hqm ?_
      rw [← hcomap q hpq.le, h, hcomap _ (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))])
  refine htr ?_
  have hpr : p < r.comap (Ideal.Quotient.mk p) := by
    refine lt_of_le_of_ne (fun x hx ↦ ?_) fun h ↦ hr0 ?_
    · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact r.zero_mem
    · rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, h]
      exact hy
  exact hmax _ (Ideal.comap_isPrime _ _) hpr

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {t : A}

/-- `depth A = depth A/tA + 1` for `t ∈ 𝔪` regular ([Stacks, Tag 090R]). -/
theorem depth_quotient_add_one (ht : t ∈ maximalIdeal A) (hreg : IsSMulRegular A t) :
    Module.depth A (maximalIdeal A) (A ⧸ Ideal.span {t}) + 1 =
      Module.depth A (maximalIdeal A) A :=
  Stacks.PuncturedSpectrumPicard.depth_quotient_span_add_one ht hreg

omit [IsNoetherianRing A] in
/-- The depth of the local ring `B = A/tA` is its depth as an `A`-module. -/
theorem depth_quotient_eq [IsLocalRing (A ⧸ Ideal.span {t})] :
    Module.depth A (maximalIdeal A) (A ⧸ Ideal.span {t}) =
      Module.depth (A ⧸ Ideal.span {t}) (maximalIdeal (A ⧸ Ideal.span {t}))
        (A ⧸ Ideal.span {t}) := by
  rw [Module.depth_eq_depth_map_algebraMap (A := A) (B := A ⧸ Ideal.span {t})
    Ideal.Quotient.mk_surjective]
  congr 1
  exact IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

/-- The punctured spectrum of `B = A/tA` has trivial Picard group iff the punctured closed fibre
`Y = Spec B ×_{Spec A} X` has: they are the same open of `Spec B`. -/
theorem subsingleton_picardGroup_puncturedClosedFibre_iff (ht : t ∈ maximalIdeal A)
    [IsLocalRing (A ⧸ Ideal.span {t})] :
    Subsingleton (Stacks.Algebraization.puncturedClosedFibre A t).toScheme.picardGroup ↔
      Subsingleton (Stacks.puncturedSpectrum (A ⧸ Ideal.span {t})).toScheme.picardGroup := by
  have e := Stacks.PuncturedSpectrumPicard.puncturedClosedFibre_eq_puncturedSpectrum_quotient
    A t ht
  exact ⟨subsingleton_picardGroup_of_eq e, subsingleton_picardGroup_of_eq e.symm⟩

/-- XI.3.16: let `A` be a noetherian local ring, `t ∈ 𝔪` an `A`-regular element with
`depth A/tA ≥ 3`, `X` and `Y` the punctured spectra of `A` and `A/tA`. Then `Pic(X) → Pic(Y)` is
injective ([Stacks, Tag 0FIX]).

More general than SGA: `A` need not be a quotient of a regular ring nor `t`-adically complete,
and hypothesis a) (`depth 𝒪_{X,y} ≥ 2` at the closed points of `X`) is not needed. -/
theorem injective_schemePullbackClass_puncturedClosedFibre (ht : t ∈ maximalIdeal A)
    (hreg : IsSMulRegular A t)
    (hb : 3 ≤ Module.depth A (maximalIdeal A) (A ⧸ Ideal.span {t})) :
    Function.Injective (Stacks.Picard.schemePullbackClass
      (Stacks.Algebraization.puncturedClosedFibreRestriction A t)) :=
  Stacks.Algebraization.picRestrictionInjective_of_three_le_depth_quotient A t ht
    (isLeftRegular_iff_isRegular.mp hreg) hb

/-- XI.3.16, second assertion: under the hypotheses of `injective_schemePullbackClass_…`, if
`B = A/tA` is parafactorial, so is `A` (`Pic(Y) = 0` forces `Pic(X) = 0`, and
`depth A = depth B + 1 ≥ 2`; XI.3.5). -/
theorem isParafactorial_of_isParafactorial_quotient (ht : t ∈ maximalIdeal A)
    (hreg : IsSMulRegular A t)
    (hb : 3 ≤ Module.depth A (maximalIdeal A) (A ⧸ Ideal.span {t}))
    [IsLocalRing (A ⧸ Ideal.span {t})] (hB : IsParafactorial (A ⧸ Ideal.span {t})) :
    IsParafactorial A := by
  have h0 : Subsingleton (Stacks.Algebraization.puncturedClosedFibre A t).toScheme.picardGroup :=
    (subsingleton_picardGroup_puncturedClosedFibre_iff ht).2 hB.subsingleton_picardGroup
  have hX : Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup :=
    (injective_schemePullbackClass_puncturedClosedFibre ht hreg hb).subsingleton
  refine isParafactorial_of_depth A ?_ hX
  rw [← depth_quotient_add_one ht hreg]
  calc (2 : ℕ∞) ≤ 3 + 1 := by norm_num
    _ ≤ _ := add_le_add hb le_rfl

open Stacks.PuncturedSpectrumPicard in
/-- XI.3.17: let `A` be a noetherian local ring, `t ∈ 𝔪` an `A`-regular element such that `A` is
`t`-adically complete and `depth A/tA ≥ 4`, `X` and `Y` the punctured spectra of `A` and `A/tA`.
Suppose (e) that `𝒪_{X,y} = A_𝔭` is parafactorial at every closed point `y = 𝔭` of `X` with
`y ∉ Y`. Then `Pic(X) → Pic(Y)` is bijective ([Stacks, Tag 0FIX] and [Stacks, Tag 0F2F]; the
points where 0F2F asks for (e), the maximal ideals of `A_t`, are closed points of `X` off `Y` by
`eq_maximalIdeal_of_lt_of_forall_lt`).

Compared with SGA: hypothesis e) is read at the closed points `y ∉ Y` (see the module docstring:
the source's "`y ∈ Y`" is a slip); `A` need not be a quotient of a regular ring, and hypotheses
a) and c) (depth at the closed points of `X` and `Y`) are not needed. -/
theorem bijective_schemePullbackClass_puncturedClosedFibre (ht : t ∈ maximalIdeal A)
    (hcomplete : IsAdicComplete (Ideal.span {t}) A) (hreg : IsSMulRegular A t)
    (hd : 4 ≤ Module.depth A (maximalIdeal A) (A ⧸ Ideal.span {t}))
    (he : ∀ p : PrimeSpectrum A, p.asIdeal ≠ maximalIdeal A →
      (∀ q : PrimeSpectrum A, p.asIdeal < q.asIdeal → q.asIdeal = maximalIdeal A) →
      t ∉ p.asIdeal → IsParafactorial (Localization.AtPrime p.asIdeal)) :
    Function.Bijective (Stacks.Picard.schemePullbackClass
      (Stacks.Algebraization.puncturedClosedFibreRestriction A t)) := by
  have h5 : 5 ≤ Module.depth A (maximalIdeal A) A := by
    rw [← depth_quotient_add_one ht hreg]
    calc (5 : ℕ∞) = 4 + 1 := by norm_num
      _ ≤ _ := add_le_add hd le_rfl
  refine ⟨injective_schemePullbackClass_puncturedClosedFibre ht hreg (le_trans (by norm_num) hd),
    ?_⟩
  exact surjective_schemePullbackClass_puncturedClosedFibre_of_isNoetherianRing ht
    (picardColimitSurjective A t ht hcomplete hreg
      (finite_localCohomology_quotient_of_five_le_depth ht hreg h5 1 (by norm_num))
      (finite_localCohomology_quotient_of_five_le_depth ht hreg h5 2 (by norm_num))
      (isZero_localCohomology_quotient_of_five_le_depth ht hreg h5 3 (by norm_num)))
    fun p hp hmax ↦ (he p (fun h ↦ hp (h ▸ ht))
      (fun q hpq ↦ eq_maximalIdeal_of_lt_of_forall_lt ht hp
        (fun q' _ hpq' ↦ hmax ⟨q', ‹_›⟩ hpq') hpq) hp).subsingleton_picardGroup

/-- XI.3.17, second assertion: under the hypotheses of
`bijective_schemePullbackClass_puncturedClosedFibre`, `A` is parafactorial if and only if
`B = A/tA` is (both have depth `≥ 2`, and `Pic(X) ≅ Pic(Y)`; XI.3.5). -/
theorem isParafactorial_iff_isParafactorial_quotient (ht : t ∈ maximalIdeal A)
    (hcomplete : IsAdicComplete (Ideal.span {t}) A) (hreg : IsSMulRegular A t)
    (hd : 4 ≤ Module.depth A (maximalIdeal A) (A ⧸ Ideal.span {t}))
    (he : ∀ p : PrimeSpectrum A, p.asIdeal ≠ maximalIdeal A →
      (∀ q : PrimeSpectrum A, p.asIdeal < q.asIdeal → q.asIdeal = maximalIdeal A) →
      t ∉ p.asIdeal → IsParafactorial (Localization.AtPrime p.asIdeal))
    [IsLocalRing (A ⧸ Ideal.span {t})] :
    IsParafactorial A ↔ IsParafactorial (A ⧸ Ideal.span {t}) := by
  have hbij := bijective_schemePullbackClass_puncturedClosedFibre ht hcomplete hreg hd he
  refine ⟨fun hA ↦ ?_, isParafactorial_of_isParafactorial_quotient ht hreg
    (le_trans (by norm_num) hd)⟩
  have : Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup :=
    hA.subsingleton_picardGroup
  have h0 : Subsingleton (Stacks.Algebraization.puncturedClosedFibre A t).toScheme.picardGroup :=
    hbij.2.subsingleton
  refine isParafactorial_of_depth _ ?_ ((subsingleton_picardGroup_puncturedClosedFibre_iff ht).1 h0)
  rw [← depth_quotient_eq]
  exact le_trans (by norm_num) hd

end SGA.SGA2.ExposeXI
