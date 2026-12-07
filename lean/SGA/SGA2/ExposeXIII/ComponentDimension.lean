/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIII.Connectedness
import StacksFrontier.RingTheory.DimensionFormula.OneGeneratorStep
import StacksFrontier.RingTheory.Catenary.Formal
import StacksFrontier.RingTheory.Catenary.Localization

/-!
# SGA 2, XIII.2.1, condition a_{k−m}): the components of a section are large

Let `A` be a complete noetherian local ring whose irreducible components have dimension `≥ k + 2`,
and `f₁, …, f_m ∈ 𝔪` with `m ≤ k`. Every irreducible component of `V(f₁, …, f_m)` has dimension
`≥ k − m + 2` (`componentDimensionStatement`).

A component is `V(P)` with `P` minimal over the `f_i`. Choose a minimal prime `q ⊆ P`. By Krull's
height theorem `P / q` has height at most `m`, and `A / q` is catenary, so
`dim A/P = dim A/q − ht(P/q) ≥ k + 2 − m`.
-/

universe u

open IsLocalRing PrimeSpectrum TopologicalSpace

namespace SGA.SGA2.ExposeXIII

open Stacks.Algebraization (minDimIrreducibleComponent)

section Ring

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A]

/-- In a complete noetherian local ring, `dim A/q = ht(P/q) + dim A/P` for primes `q ⊆ P`. -/
theorem ringKrullDim_quotient_eq_height_add (q P : Ideal A) [q.IsPrime] [P.IsPrime] (hqP : q ≤ P) :
    ringKrullDim (A ⧸ q) =
      ((P.map (Ideal.Quotient.mk q)).height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk q) := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ q) := .of_surjective' _ hsurj
  have hcat : Ring.IsUniversallyCatenary (A ⧸ q) :=
    (Ring.IsUniversallyCatenary.of_surjective hsurj
      (isUniversallyCatenary_of_isPrecomplete_maximalIdeal A))
  let P' := P.map (Ideal.Quotient.mk q)
  have hP' : P'.IsPrime := Ideal.map_isPrime_of_surjective hsurj (by simpa using hqP)
  have hadd := catenary_height_add
    (Ring.isUniversallyCatenary_iff_isUniversallyCatenary.mp hcat) P' (maximalIdeal (A ⧸ q))
    (le_maximalIdeal hP'.ne_top)
  have hsurj' : Function.Surjective (Ideal.Quotient.mk P') := Ideal.Quotient.mk_surjective
  have : IsLocalRing ((A ⧸ q) ⧸ P') := .of_surjective' _ hsurj'
  rw [map_maximalIdeal_of_surjective _ hsurj'] at hadd
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A ⧸ q), hadd, WithBot.coe_add,
    maximalIdeal_height_eq_ringKrullDim,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hqP)]

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] in
/-- The dimension of `V(P)` is that of `A / P`. -/
theorem topologicalKrullDim_zeroLocus (P : Ideal A) :
    topologicalKrullDim (zeroLocus (P : Set A)) = ringKrullDim (A ⧸ P) := by
  have he := (isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective).isEmbedding
  have hr : Set.range (comap (Ideal.Quotient.mk P)) = zeroLocus (P : Set A) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  rw [← hr, ← topologicalKrullDim_eq_ringKrullDim]
  exact (IsHomeomorph.topologicalKrullDim_eq _ he.toHomeomorph.isHomeomorph).symm

/-- A minimal prime `P` over `m` elements has `dim A/P ≥ k + 2 - m` if every irreducible component
of `Spec A` has dimension `≥ k + 2`. -/
theorem le_ringKrullDim_quotient_add (k m : ℕ)
    (hd : k + 2 ≤ minDimIrreducibleComponent (PrimeSpectrum A)) (f : Fin m → A) (P : Ideal A)
    (hP : P ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ((m : ℕ∞) : WithBot ℕ∞) + ringKrullDim (A ⧸ P) := by
  have hPp : P.IsPrime := hP.1.1
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ P)
  have hqp : q.IsPrime := hq.1.1
  have hsurj : Function.Surjective (Ideal.Quotient.mk q) := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ q) := .of_surjective' _ hsurj
  -- the component `V(q)` has dimension at least `k + 2`
  obtain ⟨d, hdq⟩ : ∃ d : ℕ, ringKrullDim (A ⧸ q) = d := by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top
      (Ideal.IsPrime.ne_top (I := maximalIdeal (A ⧸ q)) inferInstance))
    exact ⟨d, by rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]; rfl⟩
  have hdk : k + 2 ≤ d := hd.trans (Nat.sInf_le ⟨zeroLocus (q : Set A), by
    rw [zeroLocus_minimalPrimes A |>.symm]
    exact ⟨q, hq, rfl⟩, (topologicalKrullDim_zeroLocus q).trans hdq⟩)
  -- Krull's height theorem in `A / q`
  have hht : (P.map (Ideal.Quotient.mk q)).height ≤ m := by
    have hmin : P.map (Ideal.Quotient.mk q) ∈
        (Ideal.span ((Ideal.Quotient.mk q) '' Set.range f)).minimalPrimes := by
      have hcm : (P.map (Ideal.Quotient.mk q)).comap (Ideal.Quotient.mk q) = P := by
        rw [Ideal.comap_map_of_surjective' _ hsurj, Ideal.mk_ker, sup_eq_left.mpr hqP]
      refine ⟨⟨Ideal.map_isPrime_of_surjective hsurj (by simpa using hqP), ?_⟩, ?_⟩
      · rw [← Ideal.map_span]
        exact Ideal.map_mono hP.1.2
      · rintro p'' ⟨hp'', hle⟩ hp''P
        have h1 : Ideal.span (Set.range f) ≤ p''.comap (Ideal.Quotient.mk q) := by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_span]
          exact hle
        have h2 : p''.comap (Ideal.Quotient.mk q) ≤ P :=
          (Ideal.comap_mono hp''P).trans hcm.le
        exact Ideal.map_le_iff_le_comap.mpr (hP.2 ⟨hp''.comap _, h1⟩ h2)
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span
      ((Set.finite_range f).image _) hmin).trans ?_
    have hc : ((Ideal.Quotient.mk q) '' Set.range f).ncard ≤ m := by
      rw [← Set.range_comp, ← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp [Set.ncard_univ]
    exact_mod_cast hc
  rw [ringKrullDim_quotient_eq_height_add q P hqP] at hdq
  calc ((k + 2 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by exact_mod_cast hdk
    _ = _ := hdq.symm
    _ ≤ _ := by gcongr; exact_mod_cast hht

omit [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] in
/-- An irreducible component of `V(I)` is `V(P)` for a minimal prime `P` of `I`; its dimension is
that of `A / P`. -/
theorem exists_minimalPrimes_of_mem_irreducibleComponents (I : Ideal A)
    {C : Set (zeroLocus (I : Set A))} (hC : C ∈ irreducibleComponents (zeroLocus (I : Set A))) :
    ∃ P ∈ I.minimalPrimes, topologicalKrullDim C = ringKrullDim (A ⧸ P) := by
  let D : Set (PrimeSpectrum A) := Subtype.val '' C
  have hDirr : IsIrreducible D := hC.1.image _ continuous_subtype_val.continuousOn
  have hDcl : IsClosed D := (isClosed_zeroLocus _).isClosedMap_subtype_val _
    (isClosed_of_mem_irreducibleComponents C hC)
  have hDeq : zeroLocus (vanishingIdeal D : Set A) = D := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hDcl.closure_eq]
  have hPp : (vanishingIdeal D).IsPrime := isIrreducible_iff_vanishingIdeal_isPrime.mp hDirr
  have hIP : I ≤ vanishingIdeal D := by
    rw [← subset_zeroLocus_iff_le_vanishingIdeal]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine ⟨vanishingIdeal D, ⟨⟨hPp, hIP⟩, ?_⟩, ?_⟩
  · rintro p ⟨hp, hIp⟩ hpP
    -- `V(p)` is irreducible and contains the component
    have hirr : IsIrreducible (zeroLocus (p : Set A)) :=
      (isIrreducible_zeroLocus_iff_of_radical p hp.isRadical).mpr hp
    have hsub : zeroLocus (p : Set A) ⊆ zeroLocus (I : Set A) := zeroLocus_anti_mono hIp
    let C' : Set (zeroLocus (I : Set A)) := Subtype.val ⁻¹' zeroLocus (p : Set A)
    have hC' : IsIrreducible C' := by
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := hirr.1
        exact ⟨⟨x, hsub hx⟩, hx⟩
      · rintro U V hU hV ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
        obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
        obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
        obtain ⟨z, hz, hzUV⟩ := hirr.2 U' V' hU' hV' ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
        exact ⟨⟨z, hsub hz⟩, hz, hzUV⟩
    have hCC' : C ≤ C' := fun x hx => by
      have hxD : (x : PrimeSpectrum A) ∈ zeroLocus (vanishingIdeal D : Set A) :=
        hDeq.symm ▸ ⟨x, hx, rfl⟩
      exact zeroLocus_anti_mono hpP hxD
    have hC'C : C' ≤ C := hC.2 hC' hCC'
    have hpD : (⟨p, hp⟩ : PrimeSpectrum A) ∈ D :=
      ⟨⟨⟨p, hp⟩, hIp⟩, hC'C (show (p : Set A) ⊆ p from Set.Subset.rfl),
        rfl⟩
    rw [← hDeq] at hpD
    exact hpD
  · rw [← topologicalKrullDim_zeroLocus, hDeq]
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph)

end Ring

/-- **SGA 2 XIII.2.1, a_{k−m})**, in the form recorded as `ComponentDimensionStatement`: if every
irreducible component of the spectrum of a complete noetherian local ring `A` has dimension
`≥ k + 2`, every irreducible component of `V(f₁, …, f_m)` has dimension `≥ k − m + 2`, for `m ≤ k`
and `f_i ∈ 𝔪`. SGA's condition a_k) on `X' = Spec A ∖ {𝔪}` is read as in `Connectedness`. -/
theorem componentDimensionStatement : ComponentDimensionStatement.{u} := by
  intro A _ _ _ _ k m hmk hd f hf
  let I : Ideal A := Ideal.span (Set.range f)
  have hdim : ∀ P ∈ I.minimalPrimes, ∃ d : ℕ, ringKrullDim (A ⧸ P) = d := by
    intro P hP
    have hPp : P.IsPrime := hP.1.1
    have : IsLocalRing (A ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top
      (Ideal.IsPrime.ne_top (I := maximalIdeal (A ⧸ P)) inferInstance))
    exact ⟨d, by rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]; rfl⟩
  refine le_csInf ?_ ?_
  · have hI : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hf)
    have : Nonempty (zeroLocus (I : Set A)) := ⟨⟨closedPoint A, hI⟩⟩
    let x : zeroLocus (I : Set A) := Classical.arbitrary _
    obtain ⟨P, hP, hPd⟩ := exists_minimalPrimes_of_mem_irreducibleComponents I
      (irreducibleComponent_mem_irreducibleComponents x)
    obtain ⟨d, hd⟩ := hdim P hP
    exact ⟨d, _, irreducibleComponent_mem_irreducibleComponents x, hPd.trans hd⟩
  · rintro n ⟨C, hC, hn⟩
    obtain ⟨P, hP, hPd⟩ := exists_minimalPrimes_of_mem_irreducibleComponents I hC
    have h := le_ringKrullDim_quotient_add k m hd f P hP
    rw [← hPd, hn] at h
    have h' : ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
      refine h.trans_eq ?_
      push_cast
      rfl
    have h'' : k + 2 ≤ m + n := Nat.cast_le.mp h'
    omega

end SGA.SGA2.ExposeXIII
