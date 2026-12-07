/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormalMixed

/-!
# Tameness is automatic over a base of characteristic zero

Let `A` be a noetherian local ring with étale coordinates `fᵢ`, `h_k` over a noetherian normal domain
`O` of characteristic `0` (the residue characteristic may be positive). Every finite étale algebra
over `A[1/∏ fᵢ]` is tamely ramified along `Σ div fᵢ`
(`isTamelyRamifiedAlong_of_formallyEtale_aeval_of_charZero`): no nonzero integer is divisible by
`fⱼ` (`eq_zero_of_algebraMap_mem_span_singleton`), so the residue field at `(fⱼ)` has characteristic
`0`.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

variable {O A : Type u} [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] {I K : Type}
  (f : I → A) (h : K → A)

/-- With étale coordinates over `O`, the ideal `(fᵢ)` meets `O` in `0`: `A/(fᵢ)` is flat over `O`. -/
theorem eq_zero_of_algebraMap_mem_span_singleton
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (i : I) (r : O)
    (hr : algebraMap O A r ∈ Ideal.span {f i}) : r = 0 := by
  have hfs' : Algebra.FormallySmooth O (A ⧸ Ideal.span {f i}) := by
    have : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallySmooth := by
      algebraize [(MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom]
      have : Algebra.FormallyEtale (MvPolynomial (I ⊕ K) O) A := hφ
      exact inferInstanceAs (Algebra.FormallySmooth (MvPolynomial (I ⊕ K) O) A)
    exact formallySmooth_quotient_span_of_formallySmooth_aeval (O := O) (Sum.elim f h) this
      (Sum.inl i)
  have hne : Ideal.span {f i} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (hf i))
  let C := A ⧸ Ideal.span {f i}
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing C :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let P := maximalIdeal C
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  obtain ⟨hflat, -⟩ := Algebra.FormallySmooth.flat_and_isGeometricallyRegular_atPrime (O := O) P
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime (P.under O))
      (Localization.AtPrime P)) := inferInstance
  have : Module.FaithfullyFlat (Localization.AtPrime (P.under O)) (Localization.AtPrime P) :=
    .of_flat_of_isLocalHom
  have hinj := FaithfulSMul.algebraMap_injective (Localization.AtPrime (P.under O))
    (Localization.AtPrime P)
  have h₁ : algebraMap O C r = 0 := by
    rw [IsScalarTower.algebraMap_apply O A C]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have h₂ : algebraMap O (Localization.AtPrime (P.under O)) r = 0 := by
    apply hinj
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O C, h₁, map_zero,
      map_zero]
  exact (IsLocalization.injective _ (P.under O).primeCompl_le_nonZeroDivisors)
    (h₂.trans (map_zero _).symm)

/-- Over a discrete valuation ring `A_(aⱼ)` with residue field of characteristic `0`, every prime is
tamely ramified. Same as `isTamelyRamifiedAlong_of_charZero_of_isPrime`, at one `aⱼ`. -/
theorem isTamelyRamifiedAt_of_ringChar_eq_zero (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsDomain A] {I : Type} [Fintype I]
    (a : I → A) (hne : ∀ i, a i ≠ 0) (j : I) [hp : (Ideal.span {a j}).IsPrime]
    (hchar : ringChar (ResidueField (Localization.AtPrime (Ideal.span {a j}))) = 0) (Aₕ : Type u)
    [CommRing Aₕ] [Algebra A Aₕ] [IsLocalization.Away (∏ i, a i) Aₕ] (B : Type u) [CommRing B]
    [Algebra A B] [Algebra Aₕ B] [IsScalarTower A Aₕ B] [Module.Finite Aₕ B]
    [Algebra.Etale Aₕ B] (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime]
    (hQ : Q.LiesOver (Ideal.span {a j})) : IsTamelyRamifiedAt A Q := by
  classical
  have := isDiscreteValuationRing_localization_span_singleton (hne j)
  set p := Ideal.span {a j}
  let R := Localization.AtPrime p
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra R (FractionRing A) := (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A R (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing R (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have hπK : IsUnit (algebraMap A (FractionRing A) (∏ i, a i)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i))
  let _ : Algebra Aₕ (FractionRing A) := (IsLocalization.Away.lift _ hπK).toAlgebra
  have : IsScalarTower A Aₕ (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq _ hπK x).symm
  let eE : FractionRing A ⊗[Aₕ] B ≃ₐ[FractionRing A] FractionRing A ⊗[A] B :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers (∏ i, a i))
      Aₕ (FractionRing A) B).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B) := Algebra.Etale.of_equiv eE
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.equiv eE.toLinearEquiv
  have hT : IsTameAlgebra R (K := FractionRing A) (FractionRing A ⊗[A] B) :=
    isTameAlgebra_of_ringChar_eq_zero R hchar _
  exact isTamelyRamifiedAt_of_isTameAlgebra p R (FractionRing A) (FractionRing A ⊗[A] B) hT B
    AlgEquiv.refl Q hQ

/-- Let `A` be noetherian local with étale coordinates `fᵢ ∈ 𝔪_A`, `h_k` over a noetherian normal
domain `O` of characteristic `0`. Every finite étale algebra over `A[1/∏ fᵢ]` is tamely ramified
along `Σ div fᵢ`. The residue characteristic of `A` is arbitrary. -/
theorem isTamelyRamifiedAlong_of_formallyEtale_aeval_of_charZero [CharZero O] [Fintype I]
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, f i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B] :
    IsTamelyRamifiedAlong f B := by
  obtain ⟨⟨_, _⟩, hne, hp, -⟩ := isDomain_and_isPrime_of_formallyEtale_aeval f h hφ hf
  intro j Q _ hQ
  have := hp j
  refine isTamelyRamifiedAt_of_ringChar_eq_zero A f hne j ?_ Aₕ B Q hQ
  have : CharZero (ResidueField (Localization.AtPrime (Ideal.span {f j}))) :=
    charZero_of_inj_zero fun n hn ↦ by
      by_contra hn0
      have h₁ : (n : A) ∉ Ideal.span {f j} := fun hmem ↦ by
        have h₂ := eq_zero_of_algebraMap_mem_span_singleton f h hφ hf j (n : O)
          (by rwa [map_natCast])
        exact hn0 (Nat.cast_eq_zero.mp h₂)
      have hu : IsUnit (residue _ (algebraMap A (Localization.AtPrime (Ideal.span {f j}))
          (n : A))) :=
        (IsLocalization.map_units (M := (Ideal.span {f j}).primeCompl) _ ⟨(n : A), h₁⟩).map _
      rw [map_natCast, map_natCast, hn] at hu
      exact not_isUnit_zero hu
  exact ringChar.eq_zero

end SGA.SGA1.ExposeXIII
