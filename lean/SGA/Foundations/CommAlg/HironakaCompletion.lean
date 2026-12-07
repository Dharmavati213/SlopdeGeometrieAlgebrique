/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HironakaGeneral
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.RingTheory.DimensionFormula.GeneratorInduction
import StacksFrontier.RingTheory.FinitePresentation.FiniteTypeDescent
import StacksFrontier.RingTheory.Flat.FibrewiseCriterion

/-!
# Hironaka's criterion for every regular local ring

`HironakaLemma.lean` proves Hironaka's criterion (EGA IV 5.12.10) for a local homomorphism `A → B`
with `A` a regular local ring that is a Nagata ring. This file drops "Nagata".

EGA uses that the `S₂`-ification of `B` is finite (EGA IV 5.10.17). We do not need it. Let `A'` be
the completion of `A`: it is regular and Nagata. Write `B = D/Q` with `D` a localization of a
polynomial ring over `A`, let `D'` be the same over `A'`, and `B' = D'/QD'`.

1. `B'` is a domain (`isPrime_map_of_height`).
2. So the criterion holds for `A' → B'`.
3. Its conclusions go down from `B'` to `B`: `B'` is faithfully flat over `B`, and `B/𝔪_A B = B'/𝔪_A
  B'`.

* `IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat_of_regular`: the
  criterion for every regular local ring `A`.
-/

open IsLocalRing HironakaGeneral

universe u

namespace HironakaCompletion

variable {A B : Type u} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsLocalRing B]
  [IsDomain B] [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- The hypotheses of Hironaka's criterion, in terms of elements: `p` is the radical of `𝔪_A B`, it
is prime of height `dim A`, the ideals `𝔪_A B` and `p` agree at `p`, and `B/p` is normal. -/
structure Hypotheses (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B]
    (p : Ideal B) : Prop where
  isPrime : p.IsPrime
  le : (maximalIdeal A).map (algebraMap A B) ≤ p
  le_radical : p ≤ ((maximalIdeal A).map (algebraMap A B)).radical
  height_eq : (p.height : WithBot ℕ∞) = ringKrullDim A
  exists_mul_mem : ∀ a ∈ p, ∃ c ∉ p, c * a ∈ (maximalIdeal A).map (algebraMap A B)
  isIntegrallyClosed : IsIntegrallyClosed (B ⧸ p)

omit [IsLocalHom (algebraMap A B)] [IsLocalRing B] in
/-- The hypotheses of Hironaka's criterion imply those in terms of elements. -/
lemma Hypotheses.of_forall_minimalPrimes
    (hmult : ∀ (q : Ideal B) [q.IsPrime],
      q ∈ ((maximalIdeal A).map (algebraMap A B)).minimalPrimes →
      ringKrullDim (Localization.AtPrime q) = ringKrullDim A ∧
      ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q))
    (hrad : ((maximalIdeal A).map (algebraMap A B)).radical.IsPrime)
    (hnorm : IsIntegrallyClosed (B ⧸ ((maximalIdeal A).map (algebraMap A B)).radical)) :
    Hypotheses A B ((maximalIdeal A).map (algebraMap A B)).radical := by
  set J := (maximalIdeal A).map (algebraMap A B) with hJ
  have : J.radical.IsPrime := hrad
  have hpmin : J.radical ∈ J.minimalPrimes :=
    ⟨⟨hrad, Ideal.le_radical⟩, fun q ⟨hq, hJq⟩ _ ↦ (Ideal.IsPrime.radical_le_iff hq).mpr hJq⟩
  obtain ⟨hdim, hmax⟩ := hmult J.radical hpmin
  refine ⟨hrad, Ideal.le_radical, le_rfl, ?_, ?_, hnorm⟩
  · rw [← hdim, IsLocalization.AtPrime.ringKrullDim_eq_height J.radical
      (Localization.AtPrime J.radical)]
  · intro a ha
    have hmem : algebraMap B (Localization.AtPrime J.radical) a ∈
        J.map (algebraMap B (Localization.AtPrime J.radical)) := by
      rw [hmax, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ha
    obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, hjs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff J.radical.primeCompl _).mp hmem
    refine ⟨s, hs, ?_⟩
    have h' : algebraMap B (Localization.AtPrime J.radical) (a * s) =
        algebraMap B (Localization.AtPrime J.radical) j := by
      rw [map_mul]
      exact hjs
    rw [mul_comm, IsLocalization.injective (Localization.AtPrime J.radical)
      J.radical.primeCompl_le_nonZeroDivisors h']
    exact hj

omit [IsLocalHom (algebraMap A B)] [IsLocalRing B] [IsDomain B] in
/-- The hypotheses in terms of elements imply those of Hironaka's criterion. -/
lemma Hypotheses.forall_minimalPrimes {p : Ideal B} (h : Hypotheses A B p) (q : Ideal B) [q.IsPrime]
    (hq : q ∈ ((maximalIdeal A).map (algebraMap A B)).minimalPrimes) :
    ringKrullDim (Localization.AtPrime q) = ringKrullDim A ∧
      ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q) := by
  have hp := h.isPrime
  obtain rfl : q = p := by
    have h1 : p ≤ q := h.le_radical.trans ((Ideal.IsPrime.radical_le_iff hq.1.1).mpr hq.1.2)
    exact le_antisymm (hq.2 ⟨hp, h.le⟩ h1) h1
  refine ⟨?_, ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, h.height_eq]
  · refine le_antisymm ?_ ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono h.le
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨c, hc, hca⟩ := h.exists_mul_mem a ha
      have hu : IsUnit (algebraMap B (Localization.AtPrime q) c) :=
        IsLocalization.map_units _ (⟨c, hc⟩ : q.primeCompl)
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ hca

omit [IsLocalHom (algebraMap A B)] [IsLocalRing B] [IsDomain B] in
lemma Hypotheses.eq_radical {p : Ideal B} (h : Hypotheses A B p) :
    p = ((maximalIdeal A).map (algebraMap A B)).radical :=
  le_antisymm h.le_radical ((Ideal.IsPrime.radical_le_iff h.isPrime).mpr h.le)

end HironakaCompletion

/-! ### From `A' → B'` back to `A → B` -/

namespace HironakaCompletion

/-- The dimension does not change in a flat extension with `𝔪_A A' = 𝔪_{A'}`. -/
lemma ringKrullDim_eq {A A' : Type u} [CommRing A] [CommRing A'] [IsRegularLocalRing A]
    [IsRegularLocalRing A'] [Algebra A A'] [Module.FaithfullyFlat A A']
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A') :
    ringKrullDim A' = ringKrullDim A := by
  have hlies : (maximalIdeal A').LiesOver (maximalIdeal A) :=
    ⟨by rw [← hm]; exact (Ideal.comap_map_eq_self_of_faithfullyFlat _).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal A')
  have h0 : ((maximalIdeal A').map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A A')))) =
      ⊥ := by
    rw [hm, Ideal.map_quotient_self]
  have hlocal : Nontrivial (A' ⧸ (maximalIdeal A).map (algebraMap A A')) :=
    Ideal.Quotient.nontrivial_iff.mpr (hm ▸ (maximalIdeal.isMaximal A').ne_top)
  rw [h0, Ideal.height_bot, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, h]

variable {A B A' B' : Type u} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsLocalRing B]
  [IsDomain B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [CommRing A'] [CommRing B'] [IsRegularLocalRing A'] [Algebra A A']
  [Module.FaithfullyFlat A A'] [Algebra A' B'] [Algebra B B'] [Algebra A B']
  [IsScalarTower A A' B'] [IsScalarTower A B B'] [Module.FaithfullyFlat B B']

omit [IsRegularLocalRing A] [IsLocalRing B] [IsDomain B] [IsLocalHom (algebraMap A B)]
  [IsRegularLocalRing A'] [Module.FaithfullyFlat A A'] [Module.FaithfullyFlat B B'] in
lemma map_maximalIdeal_eq [IsLocalRing A] [IsLocalRing A']
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A') :
    (maximalIdeal A').map (algebraMap A' B') =
      ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B B') := by
  rw [← hm, Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq]

omit [IsLocalRing B] [IsDomain B] [IsLocalHom (algebraMap A B)] in
/-- The hypotheses pass from `A → B` to `A' → B'`. -/
lemma Hypotheses.map [IsNoetherianRing B] [IsNoetherianRing B']
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    (hsplit : IsSplit (S := B') ((maximalIdeal A).map (algebraMap A B))) {p : Ideal B}
    (h : Hypotheses A B p) : Hypotheses A' B' (p.map (algebraMap B B')) := by
  classical
  have hp := h.isPrime
  have hp' : (p.map (algebraMap B B')).IsPrime := isPrime_map hsplit h.le
  have hcomap : (p.map (algebraMap B B')).comap (algebraMap B B') = p :=
    Ideal.comap_map_eq_self_of_faithfullyFlat p
  have hJ := map_maximalIdeal_eq (A := A) (B := B) (A' := A') (B' := B') hm
  have hlerad : p.map (algebraMap B B') ≤ ((maximalIdeal A').map (algebraMap A' B')).radical := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨k, hk⟩ := h.le_radical ha
    refine ⟨k, ?_⟩
    rw [hJ, ← map_pow]
    exact Ideal.mem_map_of_mem _ hk
  have hle : (maximalIdeal A').map (algebraMap A' B') ≤ p.map (algebraMap B B') := by
    rw [hJ]
    exact Ideal.map_mono h.le
  refine ⟨hp', hle, hlerad, ?_, ?_, ?_⟩
  · -- the height
    rw [ringKrullDim_eq hm, ← h.height_eq]
    have hlies : (p.map (algebraMap B B')).LiesOver p := ⟨hcomap.symm⟩
    have h1 : p.height ≤ (p.map (algebraMap B B')).height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p (p.map (algebraMap B B'))]
      exact le_self_add
    obtain ⟨rs, hlen, hrs, -⟩ := IsRegularLocalRing.exists_isRegular_ofList_eq_maximalIdeal (R := A)
    let s : Finset B' := (rs.map (algebraMap A B')).toFinset
    have hs : Ideal.span (s : Set B') = (maximalIdeal A').map (algebraMap A' B') := by
      rw [hJ, Ideal.map_map, ← IsScalarTower.algebraMap_eq, ← hrs, Ideal.map_ofList]
      congr 1
      ext x
      simp [s]
    have hmin : p.map (algebraMap B B') ∈ (Ideal.span (s : Set B')).minimalPrimes := by
      rw [hs]
      exact ⟨⟨hp', hle⟩, fun q ⟨hq, hJq⟩ _ ↦
        hlerad.trans ((Ideal.IsPrime.radical_le_iff hq).mpr hJq)⟩
    have h2 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    have h3 : (p.map (algebraMap B B')).height ≤ p.height := by
      refine h2.trans ?_
      have h4 : (s.card : WithBot ℕ∞) ≤ p.height := by
        rw [h.height_eq, ← hlen]
        have := (List.toFinset_card_le (rs.map (algebraMap A B')))
        rw [List.length_map] at this
        exact_mod_cast this
      exact_mod_cast h4
    rw [le_antisymm h3 h1]
  · -- the two ideals agree at `p`
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨c, hc, hcb⟩ := h.exists_mul_mem b hb
      refine ⟨algebraMap B B' c, fun hc' ↦ hc (hcomap.le hc'), ?_⟩
      rw [hJ, ← map_mul]
      exact Ideal.mem_map_of_mem _ hcb
    | zero => exact ⟨1, fun h1 ↦ hp'.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨d, hd, hdy⟩ := hy
      refine ⟨c * d, hp'.mul_notMem hc hd, ?_⟩
      rw [show c * d * (x + y) = d * (c * x) + c * (d * y) by ring]
      exact add_mem (Ideal.mul_mem_left _ _ hcx) (Ideal.mul_mem_left _ _ hdy)
    | smul r x _ hx =>
      obtain ⟨c, hc, hcx⟩ := hx
      refine ⟨c, hc, ?_⟩
      rw [smul_eq_mul, show c * (r * x) = r * (c * x) by ring]
      exact Ideal.mul_mem_left _ _ hcx
  · have := h.isIntegrallyClosed
    exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ (bijective_quotientMap hsplit h.le))

omit [IsDomain B] [IsLocalHom (algebraMap A B)] in
/-- Hironaka's criterion for `A' → B'` gives it for `A → B`. -/
theorem conclusion_of_extension [IsNoetherianRing B] [IsNagataRing A'] [IsLocalRing B']
    [IsDomain B']
    [IsLocalHom (algebraMap A' B')] [Algebra.EssFiniteType A' B']
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    (hsplit : IsSplit (S := B') ((maximalIdeal A).map (algebraMap A B))) {p : Ideal B}
    (h : Hypotheses A B p) :
    ((maximalIdeal A).map (algebraMap A B)).IsPrime ∧ IsIntegrallyClosed B ∧ Module.Flat A B := by
  have : IsNoetherianRing B' := Algebra.EssFiniteType.isNoetherianRing A' B'
  have h' := h.map (A' := A') (B' := B') hm hsplit
  have hrad : ((maximalIdeal A').map (algebraMap A' B')).radical = p.map (algebraMap B B') :=
    h'.eq_radical.symm
  obtain ⟨h1, h2, h3⟩ :=
    IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat (A := A') (B := B')
      (fun q hq hqm ↦ h'.forall_minimalPrimes q hqm) (hrad ▸ h'.isPrime)
      (by rw [hrad]; exact h'.isIntegrallyClosed)
  refine ⟨?_, ?_, ?_⟩
  · rw [map_maximalIdeal_eq (A := A) (B := B) (A' := A') (B' := B') hm] at h1
    have h4 := Ideal.comap_isPrime (algebraMap B B')
      (((maximalIdeal A).map (algebraMap A B)).map (algebraMap B B'))
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat] at h4
  · exact (_root_.isDomain_and_isIntegrallyClosed_of_faithfullyFlat B B').2
  · have : Module.Flat A B' := Module.Flat.trans A A' B'
    exact Stacks.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat (R := A)
      (S := B) B'

end HironakaCompletion

/-! ### A presentation of `B` as a quotient of a regular local ring -/

namespace HironakaCompletion

variable {A A' D D' B : Type u} [CommRing A] [CommRing A'] [CommRing D] [CommRing D'] [CommRing B]
  [IsRegularLocalRing A] [IsRegularLocalRing A'] [IsRegularLocalRing D] [IsRegularLocalRing D']
  [IsLocalRing B] [IsDomain B] [Algebra A A'] [Module.FaithfullyFlat A A'] [Algebra A D]
  [Algebra D B] [Algebra A B] [IsScalarTower A D B] [Algebra D D'] [Module.FaithfullyFlat D D']
  [Algebra A' D'] [Algebra A D'] [IsScalarTower A A' D'] [IsScalarTower A D D']
  [Algebra.EssFiniteType A' D'] [IsLocalHom (algebraMap A' D')] [IsNagataRing A']

omit [IsLocalRing B] [IsRegularLocalRing D] [IsRegularLocalRing D'] [IsDomain B] in
/-- `D'/QD'` is flat over `D/Q`. -/
lemma flat_quotient (Q : Ideal D) : (algebraMap (D ⧸ Q) (D' ⧸ Q.map (algebraMap D D'))).Flat := by
  have h : Algebra.IsPushout D (D ⧸ Q) D' (D' ⧸ Q.map (algebraMap D D')) :=
    Algebra.isPushout_quotient D D' Q
  exact RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.isBaseChange D (D ⧸ Q) D' (D' ⧸ Q.map (algebraMap D D')) h.out)

/-- Hironaka's criterion for a quotient `B` of a regular local ring `D`, if `D` has a "completion"
`D'` over `A'`. -/
theorem conclusion_of_presentation (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    (hsplit : IsSplit (S := D') ((maximalIdeal A).map (algebraMap A D)))
    (hsurj : Function.Surjective (algebraMap D B)) {p : Ideal B} (h : Hypotheses A B p) :
    ((maximalIdeal A).map (algebraMap A B)).IsPrime ∧ IsIntegrallyClosed B ∧ Module.Flat A B := by
  classical
  have hp := h.isPrime
  have hnoeth : IsNoetherianRing B := isNoetherianRing_of_surjective D B _ hsurj
  obtain ⟨rs, hlen, hrs, -⟩ := IsRegularLocalRing.exists_isRegular_ofList_eq_maximalIdeal (R := A)
  let s : Finset D := (rs.map (algebraMap A D)).toFinset
  have hs : Ideal.span (s : Set D) = (maximalIdeal A).map (algebraMap A D) := by
    rw [← hrs, Ideal.map_ofList]
    congr 1
    ext x
    simp [s]
  have hcard : (s.card : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [← hlen]
    have := List.toFinset_card_le (rs.map (algebraMap A D))
    rw [List.length_map] at this
    exact_mod_cast this
  have hsB : (Ideal.span (s : Set D)).map (algebraMap D B) =
      (maximalIdeal A).map (algebraMap A B) := by
    rw [hs, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let Q : Ideal D := RingHom.ker (algebraMap D B)
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  let q : Ideal D := p.comap (algebraMap D B)
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hQq : Q ≤ q := Ideal.comap_mono bot_le
  have hsq : Ideal.span (s : Set D) ≤ q := by
    rw [← Ideal.map_le_iff_le_comap, hsB]
    exact h.le
  have hcomapJ : ((maximalIdeal A).map (algebraMap A B)).comap (algebraMap D B) =
      Ideal.span (s : Set D) ⊔ Q := by
    rw [← hsB, Ideal.comap_map_of_surjective' _ hsurj]
  have hrad (p₁ : Ideal D) (hp₁ : p₁.IsPrime) (h₁ : Ideal.span (s : Set D) ≤ p₁) (h₂ : Q ≤ p₁) :
      q ≤ p₁ := by
    intro a ha
    obtain ⟨k, hk⟩ := h.le_radical ha
    have : a ^ k ∈ ((maximalIdeal A).map (algebraMap A B)).comap (algebraMap D B) := by
      rw [Ideal.mem_comap, map_pow]
      exact hk
    rw [hcomapJ] at this
    exact hp₁.mem_of_pow_mem k (sup_le h₁ h₂ this)
  have hgen (a : D) (ha : a ∈ q) : ∃ c ∉ q, c * a ∈ Ideal.span (s : Set D) ⊔ Q := by
    obtain ⟨c, hc, hca⟩ := h.exists_mul_mem _ ha
    obtain ⟨c, rfl⟩ := hsurj c
    refine ⟨c, hc, ?_⟩
    rw [← hcomapJ, Ideal.mem_comap, map_mul]
    exact hca
  let e : D ⧸ Q ≃+* B := RingHom.quotientKerEquivOfSurjective hsurj
  have he (d : D) : e (Ideal.Quotient.mk Q d) = algebraMap D B d := rfl
  have hpe : q.map (Ideal.Quotient.mk Q) = p.comap e := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      exact fun a ha ↦ ha
    · intro x hx
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ hx
  have hht : Q.height + s.card ≤ q.height := by
    have h1 := height_map_quotient_add_height_le Q q hQq
    rw [hpe, RingEquiv.height_comap] at h1
    have h2 : (s.card : ℕ∞) ≤ p.height := by
      have h3 := hcard
      rw [← h.height_eq] at h3
      exact_mod_cast h3
    rw [add_comm]
    exact (add_le_add h2 le_rfl).trans h1
  have hsplit' : IsSplit (S := D') (Ideal.span (s : Set D)) := by
    rw [hs]
    exact hsplit
  have hQ' : (Q.map (algebraMap D D')).IsPrime :=
    isPrime_map_of_height hsplit' hsq hQq hrad hht hgen
  -- the ring `B' = D'/QD'`
  let B' := D' ⧸ Q.map (algebraMap D D')
  have hdom : IsDomain B' := Ideal.Quotient.isDomain _
  have hloc : IsLocalRing B' :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let ψ : B →+* B' := (algebraMap (D ⧸ Q) B').comp e.symm.toRingHom
  have hψ (d : D) : ψ (algebraMap D B d) = Ideal.Quotient.mk _ (algebraMap D D' d) := by
    have : e.symm (algebraMap D B d) = Ideal.Quotient.mk Q d := by
      rw [← he, RingEquiv.symm_apply_apply]
    change algebraMap (D ⧸ Q) B' (e.symm _) = _
    rw [this]
    rfl
  let : Algebra B B' := ψ.toAlgebra
  have hflat : Module.Flat B B' :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective e.symm.bijective) (flat_quotient Q)
  have hlocD : IsLocalHom (algebraMap D D') := inferInstance
  have hlocB : IsLocalHom (algebraMap B B') := by
    refine ⟨fun b hb ↦ ?_⟩
    obtain ⟨d, rfl⟩ := hsurj b
    have h1 : IsUnit (Ideal.Quotient.mk (Q.map (algebraMap D D')) (algebraMap D D' d)) := by
      rw [← hψ]
      exact hb
    have h2 := (IsLocalHom.of_surjective (Ideal.Quotient.mk (Q.map (algebraMap D D')))
      Ideal.Quotient.mk_surjective).map_nonunit _ h1
    exact (hlocD.map_nonunit _ h2).map (algebraMap D B)
  have hff : Module.FaithfullyFlat B B' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hT : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change Ideal.Quotient.mk _ (algebraMap A D' a) = ψ (algebraMap A B a)
    rw [IsScalarTower.algebraMap_apply A D B, hψ, IsScalarTower.algebraMap_apply A D D']
  have hT' : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change Ideal.Quotient.mk _ (algebraMap A D' a) =
      Ideal.Quotient.mk _ (algebraMap A' D' (algebraMap A A' a))
    rw [IsScalarTower.algebraMap_apply A A' D']
  have hess : Algebra.EssFiniteType A' B' := inferInstance
  have hlocA : IsLocalHom (algebraMap A' B') := by
    have : IsLocalHom (Ideal.Quotient.mk (Q.map (algebraMap D D'))) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    exact RingHom.isLocalHom_comp (Ideal.Quotient.mk (Q.map (algebraMap D D'))) (algebraMap A' D')
  have hsplitB : IsSplit (S := B') ((maximalIdeal A).map (algebraMap A B)) := by
    intro x
    obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, hd⟩ := hsplit d'
    refine ⟨algebraMap D B d, ?_⟩
    change Ideal.Quotient.mk _ d' - ψ (algebraMap D B d) ∈ _
    rw [hψ, ← map_sub]
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Q.map (algebraMap D D'))) hd
    rw [Ideal.map_map, Ideal.map_map] at h1
    rw [Ideal.map_map]
    have h2 : ((Ideal.Quotient.mk (Q.map (algebraMap D D'))).comp (algebraMap D D')).comp
        (algebraMap A D) = (algebraMap B B').comp (algebraMap A B) := by
      rw [← IsScalarTower.algebraMap_eq A B B', RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
      rfl
    rw [← h2]
    exact h1
  exact conclusion_of_extension (A' := A') (B' := B') hm hsplitB h

end HironakaCompletion

/-! ### The presentation -/

namespace HironakaCompletion

section Polynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] [Module.FaithfullyFlat A A']
  (σ : Type) [Finite σ]

/-- Polynomial rings over a faithfully flat extension are faithfully flat. -/
instance faithfullyFlat_mvPolynomial :
    Module.FaithfullyFlat (MvPolynomial σ A) (MvPolynomial σ A') := by
  have h : Algebra.IsPushout A (MvPolynomial σ A) A' (MvPolynomial σ A') :=
    (inferInstance : Algebra.IsPushout A A' (MvPolynomial σ A) (MvPolynomial σ A')).symm
  exact Module.FaithfullyFlat.of_linearEquiv _ _ h.out.equiv.symm

variable {σ} in
omit [Module.FaithfullyFlat A A'] [Finite σ] in
/-- `A'[t] = A[t] + J A'[t]` if `A' = A + JA'`. -/
lemma isSplit_mvPolynomial {J : Ideal A} (h : IsSplit (S := A') J) :
    IsSplit (S := MvPolynomial σ A') (J.map (algebraMap A (MvPolynomial σ A))) := by
  classical
  intro f
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨b, hb⟩ := h a
    refine ⟨MvPolynomial.monomial u b, ?_⟩
    have e : (MvPolynomial.monomial u a : MvPolynomial σ A') -
        algebraMap (MvPolynomial σ A) (MvPolynomial σ A') (MvPolynomial.monomial u b) =
        MvPolynomial.C (a - algebraMap A A' b) * MvPolynomial.monomial u 1 := by
      rw [MvPolynomial.algebraMap_def, MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial,
        mul_one, ← map_sub]
    rw [e, Ideal.map_map]
    refine Ideal.mul_mem_right _ _ ?_
    have h1 := Ideal.mem_map_of_mem (MvPolynomial.C : A' →+* MvPolynomial σ A') hb
    rw [Ideal.map_map] at h1
    have h2 : (MvPolynomial.C : A' →+* MvPolynomial σ A').comp (algebraMap A A') =
        (algebraMap (MvPolynomial σ A) (MvPolynomial σ A')).comp
          (algebraMap A (MvPolynomial σ A)) :=
      RingHom.ext fun x ↦ (MvPolynomial.map_C (algebraMap A A') x).symm
    rw [← h2]
    exact h1
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    refine ⟨b + c, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hb hc

end Polynomial

section Localization

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  {J : Ideal R} (M : Ideal R) [M.IsPrime] [hM : (M.map (algebraMap R S)).IsPrime]

omit [M.IsPrime] hM in
lemma eq_comap_map : M = (M.map (algebraMap R S)).comap (algebraMap R S) :=
  (Ideal.comap_map_eq_self_of_faithfullyFlat M).symm

/-- The local homomorphism `R_M → S_{MS}`. -/
noncomputable abbrev localMap :
    Localization.AtPrime M →+* Localization.AtPrime (M.map (algebraMap R S)) :=
  Localization.localRingHom M (M.map (algebraMap R S)) (algebraMap R S) (eq_comap_map M)

lemma flat_localMap : (localMap (S := S) M).Flat :=
  RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _ _

lemma localMap_algebraMap (r : R) :
    localMap (S := S) M (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) :=
  Localization.localRingHom_to_map _ _ _ _ _

/-- `S_{MS} = R_M + J S_{MS}` if `S = R + JS` and `J ⊆ M`. -/
lemma exists_sub_localMap_mem (h : IsSplit (S := S) J) (hJM : J ≤ M)
    (x : Localization.AtPrime (M.map (algebraMap R S))) :
    ∃ y : Localization.AtPrime M, x - localMap M y ∈
      (J.map (algebraMap R S)).map
        (algebraMap S (Localization.AtPrime (M.map (algebraMap R S)))) := by
  let T := Localization.AtPrime (M.map (algebraMap R S))
  obtain ⟨a, b, hx⟩ := IsLocalization.exists_mk'_eq (M.map (algebraMap R S)).primeCompl x
  obtain ⟨a₀, ha₀⟩ := h a
  obtain ⟨b₀, hb₀⟩ := h b
  have hb : b₀ ∉ M := fun hb ↦ b.2 (by
    have h1 := Ideal.mem_map_of_mem (algebraMap R S) hb
    have h2 := add_mem (Ideal.map_mono hJM hb₀) h1
    rwa [sub_add_cancel] at h2)
  let y : Localization.AtPrime M := IsLocalization.mk' _ a₀ (⟨b₀, hb⟩ : M.primeCompl)
  refine ⟨y, ?_⟩
  let K := (J.map (algebraMap R S)).map (algebraMap S T)
  have hK {z : S} (hz : z ∈ J.map (algebraMap R S)) : algebraMap S T z ∈ K :=
    Ideal.mem_map_of_mem _ hz
  have hu : IsUnit (algebraMap S T b) := IsLocalization.map_units T b
  have hb' : algebraMap R S b₀ ∉ M.map (algebraMap R S) :=
    fun hb' ↦ hb ((eq_comap_map (S := S) M).ge hb')
  have hu' : IsUnit (algebraMap S T (algebraMap R S b₀)) :=
    IsLocalization.map_units T (⟨_, hb'⟩ : (M.map (algebraMap R S)).primeCompl)
  have e1 : x * algebraMap S T b = algebraMap S T a := by
    rw [← hx]
    exact IsLocalization.mk'_spec T a b
  have e2 : localMap (S := S) M y * algebraMap S T (algebraMap R S b₀) =
      algebraMap S T (algebraMap R S a₀) := by
    rw [← localMap_algebraMap, ← localMap_algebraMap, ← map_mul]
    exact congrArg _ (IsLocalization.mk'_spec _ a₀ (⟨b₀, hb⟩ : M.primeCompl))
  refine (Ideal.mul_unit_mem_iff_mem K (hu.mul hu')).mp ?_
  have e3 : (x - localMap M y) *
      (algebraMap S T b * algebraMap S T (algebraMap R S b₀)) =
      algebraMap S T (a - algebraMap R S a₀) * algebraMap S T (algebraMap R S b₀) -
        algebraMap S T (algebraMap R S a₀) * algebraMap S T (b - algebraMap R S b₀) := by
    rw [map_sub, map_sub, ← e1, ← e2]
    ring
  rw [e3]
  exact sub_mem (Ideal.mul_mem_right _ _ (hK ha₀)) (Ideal.mul_mem_left _ _ (hK hb₀))

end Localization

section Final

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B] [IsRegularLocalRing A]
  [IsRegularLocalRing A'] [IsNagataRing A'] [IsLocalRing B] [IsDomain B] [Algebra A A']
  [Module.FaithfullyFlat A A'] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Algebra.EssFiniteType A B]

/-- Hironaka's criterion for `A → B`, if `A` has an extension `A'` that is regular and Nagata, with
`𝔪_A A' = 𝔪_{A'}` and the same residue field. -/
theorem conclusion_of_regular_extension
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    (hsplit : IsSplit (S := A') (maximalIdeal A)) {p : Ideal B} (h : Hypotheses A B p) :
    ((maximalIdeal A).map (algebraMap A B)).IsPrime ∧ IsIntegrallyClosed B ∧ Module.Flat A B := by
  obtain ⟨n, π₀, hπ₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A (Algebra.EssFiniteType.subalgebra A B))
  let P := MvPolynomial (Fin n) A
  let P' := MvPolynomial (Fin n) A'
  let ρ : P →ₐ[A] B := (Algebra.EssFiniteType.subalgebra A B).val.comp π₀
  let M : Ideal P := (maximalIdeal B).comap ρ
  have hMp : M.IsPrime := Ideal.comap_isPrime _ _
  let J : Ideal P := (maximalIdeal A).map (algebraMap A P)
  have hJM : J ≤ M := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change ρ (algebraMap A P a) ∈ maximalIdeal B
    rw [AlgHom.commutes]
    have h4 : maximalIdeal A ≤ (maximalIdeal B).comap (algebraMap A B) :=
      ((local_hom_TFAE (algebraMap A B)).out 1 4).mp ‹IsLocalHom (algebraMap A B)›
    exact h4 ha
  have hsP : IsSplit (S := P') J := isSplit_mvPolynomial hsplit
  have hM' : (M.map (algebraMap P P')).IsPrime := isPrime_map hsP hJM
  let D := Localization.AtPrime M
  let D' := Localization.AtPrime (M.map (algebraMap P P'))
  let : Algebra D D' := (localMap (S := P') M).toAlgebra
  have : Module.Flat D D' := flat_localMap M
  have : IsLocalHom (algebraMap D D') := Localization.isLocalHom_localRingHom M _ _ (eq_comap_map M)
  have : Module.FaithfullyFlat D D' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hDD' (x : P) : algebraMap D D' (algebraMap P D x) = algebraMap P' D' (algebraMap P P' x) :=
    localMap_algebraMap M x
  -- the surjection `D → B`
  have hu (x : M.primeCompl) : IsUnit ((ρ : P →+* B) x) := by
    by_contra hx
    exact x.2 ((IsLocalRing.mem_maximalIdeal _).mpr hx)
  let π : D →+* B := IsLocalization.lift (M := M.primeCompl) hu
  have hπ (x : P) : π (algebraMap P D x) = ρ x := IsLocalization.lift_eq hu x
  let : Algebra D B := π.toAlgebra
  have hsurj : Function.Surjective (algebraMap D B) := by
    intro b
    obtain ⟨x, y, hxy⟩ := IsLocalization.exists_mk'_eq (Algebra.EssFiniteType.submonoid A B) b
    obtain ⟨x₁, rfl⟩ := hπ₀ x
    obtain ⟨y₁, hy₁⟩ := hπ₀ y.1
    have hy : IsUnit (ρ y₁) := by
      have h1 : ρ y₁ = algebraMap (Algebra.EssFiniteType.subalgebra A B) B y.1 := by
        rw [← hy₁]
        rfl
      rw [h1]
      exact y.2
    have hyM : y₁ ∈ M.primeCompl := fun hyM ↦ (IsLocalRing.mem_maximalIdeal _).mp hyM hy
    refine ⟨IsLocalization.mk' D x₁ (⟨y₁, hyM⟩ : M.primeCompl), ?_⟩
    change π _ = b
    rw [← hy.mul_left_inj]
    have e1 : π (IsLocalization.mk' D x₁ (⟨y₁, hyM⟩ : M.primeCompl)) * ρ y₁ = ρ x₁ := by
      rw [← hπ, ← hπ, ← map_mul]
      exact congrArg π (IsLocalization.mk'_spec D x₁ (⟨y₁, hyM⟩ : M.primeCompl))
    have e2 : b * ρ y₁ = ρ x₁ := by
      have h1 : ρ y₁ = algebraMap (Algebra.EssFiniteType.subalgebra A B) B y.1 := by
        rw [← hy₁]
        rfl
      rw [h1, ← hxy]
      exact IsLocalization.mk'_spec B (π₀ x₁) y
    rw [e1, e2]
  have hT₁ : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change _ = π (algebraMap A D a)
    rw [IsScalarTower.algebraMap_apply A P D, hπ, AlgHom.commutes]
  have hT₂ : IsScalarTower A A' D' := inferInstance
  have hT₃ : IsScalarTower A D D' := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A P D, hDD', IsScalarTower.algebraMap_apply A A' D',
      IsScalarTower.algebraMap_apply A' P' D']
    congr 1
    exact (MvPolynomial.map_C (algebraMap A A') a).symm
  have hess : Algebra.EssFiniteType A' D' :=
    have : Algebra.EssFiniteType P' D' := .of_isLocalization _ (M.map (algebraMap P P')).primeCompl
    Algebra.EssFiniteType.comp A' P' D'
  have hmD : (maximalIdeal A).map (algebraMap A D) ≤ maximalIdeal D := by
    rw [IsScalarTower.algebraMap_eq A P D, ← Ideal.map_map,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hJM
  have hlocA' : IsLocalHom (algebraMap A' D') := by
    refine ((local_hom_TFAE (algebraMap A' D')).out 3 1).mp ?_
    rw [← hm, Ideal.map_map, ← IsScalarTower.algebraMap_eq A A' D',
      IsScalarTower.algebraMap_eq A D D', ← Ideal.map_map]
    exact (Ideal.map_mono hmD).trans
      (((local_hom_TFAE (algebraMap D D')).out 1 3).mp ‹IsLocalHom (algebraMap D D')›)
  have hsplitD : IsSplit (S := D') ((maximalIdeal A).map (algebraMap A D)) := by
    intro x
    obtain ⟨y, hy⟩ := exists_sub_localMap_mem M hsP hJM x
    refine ⟨y, ?_⟩
    have e : ((maximalIdeal A).map (algebraMap A D)).map (algebraMap D D') =
        (J.map (algebraMap P P')).map (algebraMap P' D') := by
      change _ = (((maximalIdeal A).map (algebraMap A P)).map (algebraMap P P')).map
        (algebraMap P' D')
      rw [Ideal.map_map, Ideal.map_map, Ideal.map_map, IsScalarTower.algebraMap_eq A P D]
      congr 1
      ext a
      exact hDD' _
    rw [e]
    exact hy
  exact conclusion_of_presentation (A' := A') (D := D) (D' := D') hm hsplitD hsurj h

end Final

end HironakaCompletion

open HironakaCompletion in
/-- **Hironaka's criterion** (EGA IV 5.12.10 and Stacks 07DY), for every regular local ring `A`: let
`A → B` be a local homomorphism essentially of finite type, `B` a domain, and `J = 𝔪_A B`. Suppose
that for every prime `q` minimal over `J`, `dim B_q = dim A` and `JB_q = qB_q`, and that `√J` is
prime with `B/√J` integrally closed. Then `J` is prime, `B` is integrally closed and `B` is flat
over `A`.

`IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat` is the case where `A`
is a Nagata ring. The proof reduces to that case: the completion of `A` is a Nagata ring. -/
theorem IsRegularLocalRing.isPrime_map_maximalIdeal_and_isIntegrallyClosed_and_flat_of_regular
    {A B : Type u} [CommRing A] [CommRing B] [IsRegularLocalRing A]
    [IsLocalRing B] [IsDomain B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.EssFiniteType A B]
    (hmult : ∀ (q : Ideal B) [q.IsPrime],
      q ∈ ((maximalIdeal A).map (algebraMap A B)).minimalPrimes →
      ringKrullDim (Localization.AtPrime q) = ringKrullDim A ∧
      ((maximalIdeal A).map (algebraMap A B)).map (algebraMap B (Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q))
    (hrad : ((maximalIdeal A).map (algebraMap A B)).radical.IsPrime)
    (hnorm : IsIntegrallyClosed (B ⧸ ((maximalIdeal A).map (algebraMap A B)).radical)) :
    ((maximalIdeal A).map (algebraMap A B)).IsPrime ∧ IsIntegrallyClosed B ∧
      Module.Flat A B := by
  let A' := AdicCompletion (maximalIdeal A) A
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have hloc : IsLocalRing A' := AdicCompletion.isLocalRing_of_fg hfg
  have hreg : IsRegularLocalRing A' :=
    isRegularLocalRing_iff_adicCompletion_maximalIdeal.mp ‹IsRegularLocalRing A›
  have hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A' :=
    (AdicCompletion.maximalIdeal_eq_map_of_fg hfg).symm
  have hcomplete : IsAdicComplete (maximalIdeal A') A' := AdicCompletion.isAdicComplete_of_fg hfg
  have hnag : IsNagataRing A' := IsNagataRing.of_isPrecomplete_maximalIdeal
  have hlocal : IsLocalHom (algebraMap A A') := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have hff : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hsplit : IsSplit (S := A') (maximalIdeal A) := by
    intro x
    have hb := (AdicCompletion.residueField_map_bijective_of_fg hfg).2
    obtain ⟨y, hy⟩ := hb (residue A' x)
    obtain ⟨a, rfl⟩ := residue_surjective y
    refine ⟨a, ?_⟩
    rw [hm, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hy.symm
  exact conclusion_of_regular_extension (A' := A') hm hsplit
    (Hypotheses.of_forall_minimalPrimes hmult hrad hnorm)
