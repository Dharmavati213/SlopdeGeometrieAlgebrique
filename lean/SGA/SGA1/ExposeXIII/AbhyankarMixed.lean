/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.FactorDomain
import SGA.Foundations.HenselianDegree
import SGA.SGA1.ExposeXIII.Abhyankar
import SGA.SGA1.ExposeXIII.AbhyankarMixedKummer
import SGA.SGA1.ExposeXIII.RelativeAbhyankarField
import SGA.SGA1.ExposeXIII.TameRamificationAscent

/-!
# SGA 1, Exposé XIII, 5.2 in every characteristic: the `nᵢ` are prime to `p`

Let `A` be a regular local ring with residue characteristic `p`, `f₁, …, f_r` part of a regular
system of parameters and `B` a finite étale `A[1/∏ fᵢ]`-algebra tamely ramified along
`D = Σ div fᵢ`. XIII.5.2 says that the l.c.m. `nᵢ` of the ramification indices above `(fᵢ)` is
prime to `p`. When `κ((fᵢ))` has characteristic `p` this is the tameness at `(fᵢ)`; the difficulty
(TAME-8) is the mixed-characteristic case where `κ((fᵢ))` has characteristic `0`, so that
tameness at `(fᵢ)` says nothing and the bound comes from the étaleness of `B` at the points of
characteristic `p` of `U`. SGA reduces to a strictly local `X`, where the descent argument
(radicial modulo `p`) is already formalized: XIII.5.3,
`exists_injective_kummerAlgebra_of_isStrictlyHenselian`. This file does the reduction.

* `not_dvd_ramificationIdx_of_isStrictlyHenselian`: over a strictly henselian `A₁`, for a field
  factor `F` of `Frac A₁ ⊗ B'` (`B'` finite étale over `A₁[1/∏ fᵢ]`) tamely ramified along the
  `fⱼ`, the ramification indices over `A₁_(fᵢ)` are prime to `p`: the image `B₁` of `B'` in `F`
  is a finite étale domain with fraction field `F`
  (`Algebra.Etale.finite_etale_isFractionRing_range_of_surjective`), XIII.5.3 embeds it in a
  Kummer algebra with exponents prime to `p`, so `F` embeds in a Galois extension of degree
  dividing `∏ nⱼ` (`exists_algHom_isGalois_of_kummerAlgebra`) and the ramification indices
  divide that degree (`ramificationIdx_dvd_finrank_of_algHom`).
* `not_dvd_ramificationIdx_of_faithfullyFlat`: the reduction along a faithfully flat local map
  `A → A₁` with `𝔪_A A₁ = 𝔪_{A₁}` and `A₁` strictly henselian: a prime of the normalization of
  `A` over `(fᵢ)` gives a prime of the normalization of `R = A_(fᵢ)` in a factor `L` of
  `Frac A ⊗_A B` (`exists_factor_prime_ramificationIdx_eq`), whose ramification index divides
  that of a prime of the normalization of `R₁ = A₁_(fᵢ)` in a factor of `Frac A₁ ⊗ L`
  (XIII 2.0.2, `exists_ramificationIdx_dvd_tensorProduct`); tameness passes along `R → R₁`
  (`isTameAlgebra_of_forall_isTamelyRamifiedAt`, `isTameAlgebra_tensorProduct_localization`).
* `not_dvd_ramificationIdx_of_isTamelyRamifiedAlong`: the case `A₁ = A^{sh}`.
* XIII.5.2: `exists_ramificationIdx_dvd_notMem_maximalIdeal`, `absoluteAbhyankarAt`,
  `absoluteAbhyankarStatement`.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Correspondence

variable {A : Type u} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
  (E : Type u) [CommRing E] [Algebra (FractionRing A) E] [Algebra A E]
  [Module.Finite (FractionRing A) E]
  [Algebra.Etale (FractionRing A) E]
  [Algebra (Localization.AtPrime p) E] [IsScalarTower (Localization.AtPrime p) (FractionRing A) E]
  [IsScalarTower A (Localization.AtPrime p) E]

/-- The inclusion of the normalization of `A` in `E` into the normalization of `A_p` in `E`. -/
def integralClosureToLocalization :
    integralClosure A E →+* integralClosure (Localization.AtPrime p) E where
  toFun x := ⟨x.1, x.2.tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsDomain A] [Algebra (FractionRing A) E] [Module.Finite (FractionRing A) E]
  [Algebra.Etale (FractionRing A) E]
  [IsScalarTower (Localization.AtPrime p) (FractionRing A) E] in
/-- The normalization of `A_p` in `E` is the localization at `A - p` of that of `A`. -/
lemma isLocalization_integralClosureToLocalization :
    letI := (integralClosureToLocalization p E).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A E) p.primeCompl)
      (integralClosure (Localization.AtPrime p) E) := by
  let := (integralClosureToLocalization p E).toAlgebra
  have : IsScalarTower (integralClosure A E) (integralClosure (Localization.AtPrime p) E) E :=
    ⟨fun x y z ↦ mul_assoc (x : E) (y : E) z⟩
  have : IsScalarTower A (integralClosure A E) (integralClosure (Localization.AtPrime p) E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid E p.primeCompl) E := by
    refine IsLocalization.of_le_isUnit ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p) E]
    exact (IsLocalization.map_units (Localization.AtPrime p) (⟨a, ha⟩ : p.primeCompl)).map _
  exact IsLocalization.integralClosure (R := A) (S := E) (Rf := Localization.AtPrime p) (Sf := E)
    p.primeCompl

/-- The decomposition of the normalization of `R` in the reduced artinian ring `E` into the
normalizations of `R` in the factors `E/M`. -/
noncomputable def integralClosureFactorsAlgEquiv (R : Type*) [CommRing R] [Algebra R E] :
    integralClosure R E ≃ₐ[R]
      Π M : MaximalSpectrum E, integralClosure R (E ⧸ M.asIdeal) :=
  have : IsArtinianRing E := IsArtinianRing.of_finite (FractionRing A) E
  have : IsReduced E := Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) E
  ((IsArtinianRing.equivPi E).restrictScalars R).mapIntegralClosure.trans
    (integralClosure.piAlgEquiv R (fun M : MaximalSpectrum E ↦ E ⧸ M.asIdeal))

omit [IsScalarTower (Localization.AtPrime p) (FractionRing A) E] in
/-- XIII.5.2, bookkeeping: a prime of the normalization of `A` in `E` over `p` gives a prime of
the normalization of `R = A_p` in a factor `E/M` of `E` over `𝔪_R`, with the same ramification
index. -/
theorem exists_factor_prime_ramificationIdx_eq (P : Ideal (integralClosure A E)) [P.IsPrime]
    [P.LiesOver p] :
    ∃ (M : MaximalSpectrum E) (Q : Ideal (integralClosure (Localization.AtPrime p) (E ⧸ M.asIdeal)))
      (_ : Q.IsPrime), Q.LiesOver (maximalIdeal (Localization.AtPrime p)) ∧
        Q.ramificationIdx (Localization.AtPrime p) = P.ramificationIdx A := by
  let := (integralClosureToLocalization p E).toAlgebra
  have : IsScalarTower (integralClosure A E) (integralClosure (Localization.AtPrime p) E) E :=
    ⟨fun x y z ↦ mul_assoc (x : E) (y : E) z⟩
  have : IsScalarTower A (integralClosure A E) (integralClosure (Localization.AtPrime p) E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.AtPrime p) (integralClosure (Localization.AtPrime p) E) :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A _ E a)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A E) p.primeCompl)
      (integralClosure (Localization.AtPrime p) E) :=
    isLocalization_integralClosureToLocalization p E
  have : IsArtinianRing E := IsArtinianRing.of_finite (FractionRing A) E
  -- `P S` is a prime of `S` over `𝔪_R` with the same ramification index
  have hP := IsLocalization.AtPrime.isPrime_map_of_liesOver (integralClosure A E) p
    (integralClosure (Localization.AtPrime p) E) P
  have hPl := IsLocalization.AtPrime.liesOver_map_of_liesOver p (Localization.AtPrime p)
    (integralClosure (Localization.AtPrime p) E) P
  have he := IsLocalization.AtPrime.ramificationIdx_map_eq_ramificationIdx p
    (Localization.AtPrime p) (integralClosure (Localization.AtPrime p) E) P
  set R := Localization.AtPrime p
  set P₁ := P.map (algebraMap (integralClosure A E) (integralClosure R E))
  -- the factor
  let Φ := integralClosureFactorsAlgEquiv (A := A) E R
  obtain ⟨M, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    ⟨P₁.comap Φ.symm.toAlgHom, Ideal.comap_isPrime _ _⟩
  have hPq : P₁ = (q.asIdeal.comap (Pi.evalAlgHom R
      (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M)).comap Φ.toAlgHom := by
    have hq' : q.asIdeal.comap (Pi.evalAlgHom R
        (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M) =
        P₁.comap Φ.symm.toAlgHom :=
      congrArg PrimeSpectrum.asIdeal hq
    rw [hq']
    ext x
    simp
  have hb1 := Ideal.bijective_localAlgHom_evalAlgHom (A := R)
    (L := fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M q.asIdeal
  have hb2 := bijective_localAlgHom_algEquiv R Φ (q.asIdeal.comap (Pi.evalAlgHom R
    (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M))
  refine ⟨M, q.asIdeal, q.isPrime, ⟨?_⟩, ?_⟩
  · rw [Ideal.over_def P₁ (maximalIdeal R), hPq, Ideal.under_comap_algHom,
      Ideal.under_comap_algHom]
  · rw [← he, hPq, Ideal.ramificationIdx_comap_of_bijective _ _ hb2,
      Ideal.ramificationIdx_comap_of_bijective _ _ hb1]

/-- XIII.2.3 c) implies XIII 2.0 at `p`: if every prime of the normalization of `A` in `E` over
`p` is tamely ramified, then `E` is tamely ramified over the discrete valuation ring `A_p`
(`IsTameAlgebra`). -/
theorem isTameAlgebra_of_forall_isTamelyRamifiedAt
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    (h : ∀ (P : Ideal (integralClosure A E)) [P.IsPrime], P.LiesOver p → IsTamelyRamifiedAt A P) :
    IsTameAlgebra (Localization.AtPrime p) (K := FractionRing A) E := by
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  let := (integralClosureToLocalization p E).toAlgebra
  have : IsScalarTower (integralClosure A E) (integralClosure (Localization.AtPrime p) E) E :=
    ⟨fun x y z ↦ mul_assoc (x : E) (y : E) z⟩
  have : IsScalarTower A (integralClosure A E) (integralClosure (Localization.AtPrime p) E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.AtPrime p) (integralClosure (Localization.AtPrime p) E) :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A _ E a)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A E) p.primeCompl)
      (integralClosure (Localization.AtPrime p) E) :=
    isLocalization_integralClosureToLocalization p E
  have : IsArtinianRing E := IsArtinianRing.of_finite (FractionRing A) E
  set R := Localization.AtPrime p
  intro M hM
  let := Ideal.Quotient.field M
  have : Module.Finite (FractionRing A) (E ⧸ M) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ (FractionRing A) M).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.FormallyUnramified (FractionRing A) (E ⧸ M) :=
    Algebra.FormallyUnramified.comp (FractionRing A) E _
  have : Algebra.IsSeparable (FractionRing A) (E ⧸ M) :=
    Algebra.FormallyUnramified.isSeparable (FractionRing A) _
  rw [isTameExtension_iff_isTamelyRamifiedOver R (E ⧸ M)]
  intro Q _ hQ
  let M' : MaximalSpectrum E := ⟨M, hM⟩
  let Φ := integralClosureFactorsAlgEquiv (A := A) E R
  set P₁ := (Q.comap (Pi.evalAlgHom R
    (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M')).comap Φ.toAlgHom
  have hb1 := Ideal.bijective_localAlgHom_evalAlgHom (A := R)
    (L := fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M' Q
  have : (Q.comap (Pi.evalAlgHom R
      (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M')).IsPrime :=
    Ideal.comap_isPrime _ _
  have hb2 := bijective_localAlgHom_algEquiv R Φ (Q.comap (Pi.evalAlgHom R
    (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M'))
  have : P₁.IsPrime := Ideal.comap_isPrime _ _
  have hP₁ : P₁.LiesOver (maximalIdeal R) := ⟨by
    rw [Ideal.under_comap_algHom, Ideal.under_comap_algHom, ← Ideal.over_def Q (maximalIdeal R)]⟩
  refine (isTamelyRamifiedAt_comap_iff_of_bijective R _ _ hb1).mp
    ((isTamelyRamifiedAt_comap_iff_of_bijective R _ _ hb2).mp ?_)
  -- `P₁` comes from the prime `P = P₁ ∩ A_E` over `p`
  set P := P₁.comap (algebraMap (integralClosure A E) (integralClosure R E))
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hPp : P.LiesOver p := IsLocalization.AtPrime.liesOver_comap_of_liesOver p R P₁
  have hmap : P.map (algebraMap (integralClosure A E) (integralClosure R E)) = P₁ :=
    IsLocalization.map_under (Algebra.algebraMapSubmonoid (integralClosure A E) p.primeCompl) _ P₁
  have := (isTamelyRamifiedAt_map_iff_of_isLocalization A p R (integralClosure R E) P).mpr (h P hPp)
  convert this using 2
  exact hmap.symm

end Correspondence


/-- A subring `B` of a field `F` with `F = Frac B`, integral over `A[1/g]` (`A` a domain injecting
into `F`), has `F` as its localization at the nonzero elements of `A`: a nonzero `b ∈ B` divides
a nonzero element of `A[1/g]`. -/
theorem isLocalization_algebraMapSubmonoid_of_isFractionRing {A : Type u} [CommRing A] [IsDomain A]
    (g : A) (F : Type u) [Field F] [Algebra A F]
    [Algebra (Localization.Away g) F] [IsScalarTower A (Localization.Away g) F]
    (hinj : Function.Injective (algebraMap A F))
    (B : Subalgebra (Localization.Away g) F) [IsFractionRing B F]
    [Algebra.IsIntegral (Localization.Away g) B] :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) F where
  map_units y := by
    obtain ⟨_, ⟨a, ha, rfl⟩⟩ := y
    rw [isUnit_iff_ne_zero, ← IsScalarTower.algebraMap_apply A B F]
    exact (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ha)
  surj z := by
    obtain ⟨⟨b₁, b₂⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors B) z
    have hb₂ : (b₂ : B) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    obtain ⟨c, hc0, d, hcd⟩ := IsIntegral.exists_dvd_algebraMap
      (Algebra.IsIntegral.isIntegral (R := Localization.Away g) (b₂ : B)) hb₂
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) c
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hc0 (IsLocalization.mk'_zero _)
    have hcF : algebraMap (Localization.Away g) F (IsLocalization.mk' (Localization.Away g) a t) =
        ((b₂ : B) : F) * (d : F) := by
      have := congrArg (fun x : B ↦ (x : F)) hcd
      simpa using this
    have haF : algebraMap A F a = ((b₂ : B) : F) * (d : F) * algebraMap A F (t : A) := by
      rw [IsScalarTower.algebraMap_apply A (Localization.Away g) F a,
        ← IsLocalization.mk'_spec (Localization.Away g) a t, map_mul, hcF,
        ← IsScalarTower.algebraMap_apply]
    have hzF : z * ((b₂ : B) : F) = (b₁ : F) := hz
    refine ⟨⟨b₁ * d * algebraMap A B (t : A),
      ⟨algebraMap A B a, a, mem_nonZeroDivisors_of_ne_zero ha0, rfl⟩⟩, ?_⟩
    change z * ((algebraMap A B a : B) : F) = ((b₁ * d * algebraMap A B (t : A) : B) : F)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [haF, ← hzF]
    ring
  exists_of_eq {x y} h := ⟨1, by rw [show x = y from Subtype.ext h]⟩

/-- `Frac A ⊗_A B ≅ F` for a subring `B` of a field `F` with `F = Frac B`, integral over `A[1/g]`
(`A` a domain injecting into `F`). -/
noncomputable def fractionRingTensorAlgEquivOfIsFractionRing {A : Type u} [CommRing A]
    [IsDomain A] (g : A) (F : Type u) [Field F] [Algebra A F]
    [Algebra (Localization.Away g) F] [IsScalarTower A (Localization.Away g) F]
    (hinj : Function.Injective (algebraMap A F))
    (B : Subalgebra (Localization.Away g) F) [IsFractionRing B F]
    [Algebra.IsIntegral (Localization.Away g) B] :
    FractionRing A ⊗[A] B ≃ₐ[A] F :=
  letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := FractionRing A) (B := B)
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
      (FractionRing A ⊗[A] B) := IsLocalization.tensorRight _ _
  haveI := isLocalization_algebraMapSubmonoid_of_isFractionRing g F hinj B
  (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
    (FractionRing A ⊗[A] B) F).restrictScalars A

section StrictlyHenselian

variable (A : Type u) [CommRing A] [IsRegularLocalRing A] [HenselianLocalRing A]
  [IsSepClosed (ResidueField A)] {r : ℕ} (f : Fin r → A)

/-- XIII.5.2 over a strictly henselian `A` (the input of the reduction): let `B` be a finite étale
`A[1/∏ fᵢ]`-algebra and `F` a field factor of `Frac A ⊗_{A[1/∏ fᵢ]} B` (`π` surjective), tamely
ramified over every `A_(fⱼ)` (`IsTameAlgebra`). Then the primes of the normalization of `A_(fᵢ)` in
`F` have ramification index prime to the residue characteristic of `A`. -/
theorem not_dvd_ramificationIdx_of_isStrictlyHenselian (hf : IsPartOfRegularSystemOfParameters f)
    [Algebra (Localization.Away (∏ i, f i)) (FractionRing A)]
    [IsScalarTower A (Localization.Away (∏ i, f i)) (FractionRing A)]
    (B : Type u) [CommRing B] [Algebra (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B]
    (F : Type u) [Field F] [Algebra (FractionRing A) F] [FiniteDimensional (FractionRing A) F]
    [Algebra.IsSeparable (FractionRing A) F] [∀ j, (Ideal.span {f j}).IsPrime]
    [∀ j, Algebra (Localization.AtPrime (Ideal.span {f j})) F]
    [∀ j, IsScalarTower (Localization.AtPrime (Ideal.span {f j})) (FractionRing A) F]
    (π : FractionRing A ⊗[Localization.Away (∏ i, f i)] B →ₐ[FractionRing A] F)
    (hπ : Function.Surjective π)
    (htame : ∀ j, IsTameAlgebra (Localization.AtPrime (Ideal.span {f j})) (K := FractionRing A) F)
    (i : Fin r) (Q : Ideal (integralClosure (Localization.AtPrime (Ideal.span {f i})) F))
    [Q.IsPrime] [Q.LiesOver (maximalIdeal (Localization.AtPrime (Ideal.span {f i})))] :
    ¬ ringChar (ResidueField A) ∣ Q.ramificationIdx (Localization.AtPrime (Ideal.span {f i})) := by
  classical
  have hg0 : ∏ i, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf.ne_zero i
  have hgD : Submonoid.powers (∏ i, f i) ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg0
  have : IsDomain (Localization.Away (∏ i, f i)) := IsLocalization.isDomain_localization hgD
  have : IsIntegrallyClosed (Localization.Away (∏ i, f i)) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (∏ i, f i)) hgD
  have : IsFractionRing (Localization.Away (∏ i, f i)) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (∏ i, f i))
      (Localization.Away (∏ i, f i)) (FractionRing A)
  let : Algebra (Localization.Away (∏ i, f i)) F :=
    ((algebraMap (FractionRing A) F).comp
      (algebraMap (Localization.Away (∏ i, f i)) (FractionRing A))).toAlgebra
  have : IsScalarTower (Localization.Away (∏ i, f i)) (FractionRing A) F :=
    .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra A F :=
    ((algebraMap (FractionRing A) F).comp (algebraMap A (FractionRing A))).toAlgebra
  have : IsScalarTower A (FractionRing A) F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.Away (∏ i, f i)) F := .of_algebraMap_eq fun a ↦ by
    change algebraMap (FractionRing A) F (algebraMap A (FractionRing A) a) =
      algebraMap (FractionRing A) F (algebraMap (Localization.Away (∏ i, f i)) (FractionRing A)
        (algebraMap A (Localization.Away (∏ i, f i)) a))
    rw [← IsScalarTower.algebraMap_apply A (Localization.Away (∏ i, f i)) (FractionRing A)]
  have hinjF : Function.Injective (algebraMap A F) :=
    (algebraMap (FractionRing A) F).injective.comp (IsFractionRing.injective A (FractionRing A))
  -- the image `B₁` of `B` in `F`: a finite étale domain over `D` with fraction field `F`
  obtain ⟨hfin, het, hfrac⟩ := Algebra.Etale.finite_etale_isFractionRing_range_of_surjective π hπ
  have : Algebra.IsIntegral (Localization.Away (∏ i, f i))
      ((π.restrictScalars (Localization.Away (∏ i, f i))).comp
        Algebra.TensorProduct.includeRight).range :=
    Algebra.IsIntegral.of_finite _ _
  -- tameness of `B₁` along the `fⱼ`
  have hB₁ : IsTamelyRamifiedAlong f ((π.restrictScalars (Localization.Away (∏ i, f i))).comp
        Algebra.TensorProduct.includeRight).range := by
    intro j Q' _ hQ'
    obtain ⟨_, _⟩ := hf.isDiscreteValuationRing_localization j
    have : IsFractionRing (Localization.AtPrime (Ideal.span {f j})) (FractionRing A) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {f j}).primeCompl _ _
    have : IsScalarTower A (Localization.AtPrime (Ideal.span {f j})) F :=
      .of_algebraMap_eq fun a ↦ by
        change algebraMap (FractionRing A) F (algebraMap A (FractionRing A) a) = _
        rw [IsScalarTower.algebraMap_apply (Localization.AtPrime (Ideal.span {f j}))
          (FractionRing A) F, ← IsScalarTower.algebraMap_apply A
            (Localization.AtPrime (Ideal.span {f j})) (FractionRing A)]
    have : Algebra.FormallyEtale (FractionRing A) F := .of_isSeparable _ F
    have : Algebra.FinitePresentation (FractionRing A) F :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.Etale (FractionRing A) F := ⟨inferInstance, inferInstance⟩
    exact isTamelyRamifiedAt_of_isTameAlgebra (Ideal.span {f j})
      (Localization.AtPrime (Ideal.span {f j})) (FractionRing A) F (htame j) _
      (fractionRingTensorAlgEquivOfIsFractionRing (∏ i, f i) F hinjF _) Q' hQ'
  -- XIII.5.3: `B₁` embeds into a Kummer algebra with exponents prime to `p`
  obtain ⟨n, hn, ψ, -⟩ := exists_injective_kummerAlgebra_of_isStrictlyHenselian A f hf _ hB₁
  obtain ⟨L, _, _, hgal, hdeg, ⟨σ⟩⟩ :=
    exists_algHom_isGalois_of_kummerAlgebra A f hf n hn (FractionRing A) F _ ψ
  have hprod : ∏ j, n j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hn j).1.ne'
  have : FiniteDimensional (FractionRing A) L :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ hprod (by
      rw [h] at hdeg; exact Nat.eq_zero_of_zero_dvd hdeg))
  let : Algebra (Localization.AtPrime (Ideal.span {f i})) L :=
    ((algebraMap (FractionRing A) L).comp
      (algebraMap (Localization.AtPrime (Ideal.span {f i})) (FractionRing A))).toAlgebra
  have : IsScalarTower (Localization.AtPrime (Ideal.span {f i})) (FractionRing A) L :=
    .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := hf.isDiscreteValuationRing_localization i
  have : IsFractionRing (Localization.AtPrime (Ideal.span {f i})) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {f i}).primeCompl _ _
  have he := (ramificationIdx_dvd_finrank_of_algHom (Localization.AtPrime (Ideal.span {f i}))
    F L σ Q).trans hdeg
  intro hp
  have h0 : ((∏ j, n j : ℕ) : ResidueField A) = 0 := (ringChar.spec _ _).mpr (hp.trans he)
  rw [Nat.cast_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨j, -, hj⟩ := h0
  refine (hn j).2 ?_
  rw [← residue_eq_zero_iff, map_natCast]
  exact hj

end StrictlyHenselian


section Reduction

/-- An `R`-algebra map between algebras over a localization `S` of `R` is `S`-linear. -/
def algHomOfIsLocalization {R S B C : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] [Algebra R C] [Algebra S C] [IsScalarTower R S C] (φ : B →ₐ[R] C) :
    B →ₐ[S] C :=
  { φ with
    commutes' := fun s ↦ by
      have h : (φ.toRingHom.comp (algebraMap S B)) = algebraMap S C :=
        IsLocalization.ringHom_ext M (RingHom.ext fun r ↦ by
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, φ.commutes])
      exact RingHom.congr_fun h s }

variable {A : Type u} [CommRing A] [IsDomain A] {A₁ : Type u} [CommRing A₁] [IsDomain A₁]
  [Algebra A A₁] [FaithfulSMul A A₁]

/-- XIII 2.0.2 along `A_p → A₁_q` for `q ∩ A = p`: `Frac A₁ ⊗_{Frac A} E` is tamely ramified over
the discrete valuation ring `A₁_q` if `E` is tamely ramified over `A_p`. -/
theorem isTameAlgebra_tensorProduct_localization (p : Ideal A) [p.IsPrime] (q : Ideal A₁)
    [q.IsPrime] (hpq : p = q.comap (algebraMap A A₁))
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    [IsDiscreteValuationRing (Localization.AtPrime q)]
    (E : Type u) [CommRing E] [Algebra (FractionRing A) E] [Algebra.Etale (FractionRing A) E]
    [Algebra (Localization.AtPrime p) E]
    [IsScalarTower (Localization.AtPrime p) (FractionRing A) E]
    (h : IsTameAlgebra (Localization.AtPrime p) (K := FractionRing A) E) :
    letI : FaithfulSMul A (FractionRing A₁) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq A A₁ (FractionRing A₁)]
      exact (IsFractionRing.injective A₁ _).comp (FaithfulSMul.algebraMap_injective A A₁))
    letI := FractionRing.liftAlgebra A (FractionRing A₁)
    IsTameAlgebra (Localization.AtPrime q) (K := FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] E) := by
  let : FaithfulSMul A (FractionRing A₁) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq A A₁ (FractionRing A₁)]
      exact (IsFractionRing.injective A₁ _).comp (FaithfulSMul.algebraMap_injective A A₁))
  let := FractionRing.liftAlgebra A (FractionRing A₁)
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q (algebraMap A A₁) hpq).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q (algebraMap A A₁) hpq
  have : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have : IsFractionRing (Localization.AtPrime q) (FractionRing A₁) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ _
  let : Algebra (Localization.AtPrime p) (FractionRing A₁) :=
    ((algebraMap (FractionRing A) (FractionRing A₁)).comp
      (algebraMap (Localization.AtPrime p) (FractionRing A))).toAlgebra
  have : IsScalarTower (Localization.AtPrime p) (FractionRing A) (FractionRing A₁) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.AtPrime p) (FractionRing A₁) := .of_algebraMap_eq fun a ↦ by
    change _ = algebraMap (FractionRing A) _
      (algebraMap (Localization.AtPrime p) (FractionRing A) (algebraMap A _ a))
    rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (FractionRing A),
      ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing A₁)]
  have : IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) (FractionRing A₁) := by
    refine .of_algebraMap_eq' (IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun a ↦ ?_))
    simp only [RingHom.coe_comp, Function.comp_apply]
    change algebraMap (FractionRing A) (FractionRing A₁) (algebraMap (Localization.AtPrime p)
      (FractionRing A) (algebraMap A _ a)) = algebraMap (Localization.AtPrime q) (FractionRing A₁)
        (Localization.localRingHom p q (algebraMap A A₁) hpq (algebraMap A _ a))
    rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A A₁ (FractionRing A₁)]
  exact IsTameAlgebra.baseChange (R := Localization.AtPrime p) (R' := Localization.AtPrime q) h


/-- Surjectivity of `K₁ ⊗_R B → F = (K₁ ⊗_K (K ⊗_A B)/M)/m₁`: the image of `B` and `K₁` generate. -/
theorem surjective_tensorProductLift_quotient {A R K K₁ B : Type*} [CommRing A] [CommRing R]
    [Field K] [Field K₁] [CommRing B] [Algebra A K] [Algebra A B] [Algebra K K₁] [Algebra R B]
    [Algebra R K₁] (M : Ideal (K ⊗[A] B)) (m₁ : Ideal (K₁ ⊗[K] (K ⊗[A] B ⧸ M)))
    (β : B →ₐ[R] (K₁ ⊗[K] (K ⊗[A] B ⧸ M) ⧸ m₁))
    (hβ : ∀ b, β b = Ideal.Quotient.mk m₁ ((1 : K₁) ⊗ₜ Ideal.Quotient.mk M ((1 : K) ⊗ₜ b))) :
    Function.Surjective (Algebra.TensorProduct.lift (Algebra.ofId K₁ _) β
      fun _ _ ↦ Commute.all _ _ : K₁ ⊗[R] B →ₐ[K₁] _) := by
  set ρ : K₁ ⊗[R] B →ₐ[K₁] _ := Algebra.TensorProduct.lift (Algebra.ofId K₁ _) β
      fun _ _ ↦ Commute.all _ _
  have hρt (x : K₁) (b : B) : ρ (x ⊗ₜ b) = Ideal.Quotient.mk m₁
      (x ⊗ₜ Ideal.Quotient.mk M ((1 : K) ⊗ₜ b)) := by
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, hβ]
    change Ideal.Quotient.mk m₁ (algebraMap K₁ _ x) * Ideal.Quotient.mk m₁
      ((1 : K₁) ⊗ₜ Ideal.Quotient.mk M ((1 : K) ⊗ₜ b)) = _
    rw [← map_mul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hmem : ∀ y : K₁ ⊗[K] (K ⊗[A] B ⧸ M), Ideal.Quotient.mk m₁ y ∈ ρ.range := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | tmul c l =>
      obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective (I := M) l
      induction e using TensorProduct.induction_on with
      | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero]; exact zero_mem _
      | add e₁ e₂ h₁ h₂ =>
        rw [map_add, TensorProduct.tmul_add, map_add]
        exact add_mem h₁ h₂
      | tmul k b =>
        refine ⟨(algebraMap K K₁ k * c) ⊗ₜ b, ?_⟩
        change ρ _ = _
        rw [hρt]
        have h1 : (k ⊗ₜ[A] b : K ⊗[A] B) = k • ((1 : K) ⊗ₜ[A] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : Ideal.Quotient.mk M (k ⊗ₜ[A] b) = k • Ideal.Quotient.mk M ((1 : K) ⊗ₜ[A] b) := by
          rw [h1]
          exact map_smul (Ideal.Quotient.mkₐ K M) k _
        rw [h2, ← TensorProduct.smul_tmul, Algebra.smul_def]
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := m₁) x
  exact hmem y

set_option maxHeartbeats 400000 in
-- many instance problems over `A`, `A₁`, their localizations and fraction fields
/-- XIII.5.2, the `nᵢ` are prime to `p`, at one prime: let `A → A₁` be a faithfully flat local
map of local rings with `𝔪_A A₁ = 𝔪_{A₁}`, `A₁` strictly henselian (e.g. the strict henselization).
Every prime of the normalization of `A` in `Frac A ⊗_A B` over `(fᵢ)` has ramification index prime
to the residue characteristic `p`: by XIII 2.0.2 its ramification index divides that of a prime
over `(fᵢ)` in a factor `F` of `Frac A₁ ⊗_A B` (`exists_ramificationIdx_dvd_tensorProduct`), and
over the strictly henselian `A₁` this is prime to `p` (XIII.5.3,
`not_dvd_ramificationIdx_of_isStrictlyHenselian`). -/
theorem not_dvd_ramificationIdx_of_faithfullyFlat {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (A₁ : Type u) [CommRing A₁] [IsNoetherianRing A₁] [HenselianLocalRing A₁]
    [IsSepClosed (ResidueField A₁)] [Algebra A A₁] [Module.FaithfullyFlat A A₁]
    [IsLocalHom (algebraMap A A₁)]
    (hm : (maximalIdeal A).map (algebraMap A A₁) = maximalIdeal A₁)
    {r : ℕ} (f : Fin r → A) (hf : IsPartOfRegularSystemOfParameters f)
    (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away (∏ i, f i)) B]
    [IsScalarTower A (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B] (hB : IsTamelyRamifiedAlong f B) (i : Fin r)
    (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {f i})] :
    ¬ ringChar (ResidueField A) ∣ Q.ramificationIdx A := by
  classical
  obtain ⟨hreg₁, hf₁'⟩ := hf.map_of_flat hm
  obtain ⟨f₁, hf₁e⟩ : ∃ f₁ : Fin r → A₁, algebraMap A A₁ ∘ f = f₁ := ⟨_, rfl⟩
  rw [hf₁e] at hf₁'
  have hf₁ (j : Fin r) : f₁ j = algebraMap A A₁ (f j) := (congrFun hf₁e j).symm
  have : IsDomain A₁ := inferInstance
  have hinj : Function.Injective (algebraMap A A₁) := FaithfulSMul.algebraMap_injective A A₁
  have hprime (j : Fin r) : (Ideal.span {f₁ j}).IsPrime := hf₁'.isPrime_span_singleton j
  have hcomap (j : Fin r) : Ideal.span {f j} = (Ideal.span {f₁ j}).comap (algebraMap A A₁) := by
    rw [hf₁ j, show ({algebraMap A A₁ (f j)} : Set A₁) = algebraMap A A₁ '' {f j} from
      Set.image_singleton.symm, ← Ideal.map_span, Ideal.comap_map_eq_self_of_faithfullyFlat]
  -- `E = Frac A ⊗_A B` is finite étale over `K = Frac A`
  have hg0 : ∏ i, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf.ne_zero i
  have hπK : IsUnit (algebraMap A (FractionRing A) (∏ i, f i)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr hg0)
  let : Algebra (Localization.Away (∏ i, f i)) (FractionRing A) :=
    (IsLocalization.Away.lift _ hπK).toAlgebra
  have : IsScalarTower A (Localization.Away (∏ i, f i)) (FractionRing A) :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq _ hπK a).symm
  let eE : FractionRing A ⊗[Localization.Away (∏ i, f i)] B ≃ₐ[FractionRing A]
      FractionRing A ⊗[A] B :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers (∏ i, f i))
      (Localization.Away (∏ i, f i)) (FractionRing A) B).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B) := Algebra.Etale.of_equiv eE
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.equiv eE.toLinearEquiv
  -- the factor `L = E/M` and the prime `q` of the normalization of `R = A_(fᵢ)` in `L`
  have := hf.isPrime_span_singleton i
  obtain ⟨_, _⟩ := hf.isDiscreteValuationRing_localization i
  obtain ⟨M, q, _, hq, hqe⟩ :=
    exists_factor_prime_ramificationIdx_eq (Ideal.span {f i}) (FractionRing A ⊗[A] B) Q
  let := Ideal.Quotient.field M.asIdeal
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (FractionRing A) M.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    inferInstance
  -- `R = A_(fᵢ) → R₁ = A₁_(fᵢ)`, a local map of discrete valuation rings with `𝔪_R R₁ = 𝔪_{R₁}`
  have : FaithfulSMul A (FractionRing A₁) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq A A₁ (FractionRing A₁)]
      exact (IsFractionRing.injective A₁ _).comp hinj)
  let := FractionRing.liftAlgebra A (FractionRing A₁)
  obtain ⟨_, _⟩ := hf₁'.isDiscreteValuationRing_localization i
  let : Algebra (Localization.AtPrime (Ideal.span {f i}))
      (Localization.AtPrime (Ideal.span {f₁ i})) :=
    (Localization.localRingHom _ _ (algebraMap A A₁) (hcomap i)).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime (Ideal.span {f i}))
      (Localization.AtPrime (Ideal.span {f₁ i}))) :=
    Localization.isLocalHom_localRingHom _ _ (algebraMap A A₁) (hcomap i)
  have : IsFractionRing (Localization.AtPrime (Ideal.span {f i})) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {f i}).primeCompl _ _
  have : IsFractionRing (Localization.AtPrime (Ideal.span {f₁ i})) (FractionRing A₁) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {f₁ i}).primeCompl _ _
  let : Algebra (Localization.AtPrime (Ideal.span {f i})) (FractionRing A₁) :=
    ((algebraMap (FractionRing A) (FractionRing A₁)).comp
      (algebraMap (Localization.AtPrime (Ideal.span {f i})) (FractionRing A))).toAlgebra
  have : IsScalarTower (Localization.AtPrime (Ideal.span {f i})) (FractionRing A)
      (FractionRing A₁) := .of_algebraMap_eq fun _ ↦ rfl
  have hRA : ∀ a : A, algebraMap (Localization.AtPrime (Ideal.span {f₁ i})) (FractionRing A₁)
      (algebraMap (Localization.AtPrime (Ideal.span {f i}))
        (Localization.AtPrime (Ideal.span {f₁ i})) (algebraMap A _ a)) =
      algebraMap (FractionRing A) (FractionRing A₁) (algebraMap A (FractionRing A) a) := by
    intro a
    change algebraMap (Localization.AtPrime (Ideal.span {f₁ i})) (FractionRing A₁)
      (Localization.localRingHom _ _ (algebraMap A A₁) (hcomap i) (algebraMap A _ a)) = _
    rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing A₁),
      ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower (Localization.AtPrime (Ideal.span {f i}))
      (Localization.AtPrime (Ideal.span {f₁ i})) (FractionRing A₁) := by
    refine .of_algebraMap_eq' (IsLocalization.ringHom_ext (Ideal.span {f i}).primeCompl
      (RingHom.ext fun a ↦ ?_))
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hRA]
    change algebraMap (FractionRing A) (FractionRing A₁) (algebraMap
      (Localization.AtPrime (Ideal.span {f i})) (FractionRing A) (algebraMap A _ a)) = _
    rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime (Ideal.span {f i}))
      (FractionRing A)]
  have hmi : (maximalIdeal (Localization.AtPrime (Ideal.span {f i}))).map
      (algebraMap (Localization.AtPrime (Ideal.span {f i}))
        (Localization.AtPrime (Ideal.span {f₁ i}))) =
      maximalIdeal (Localization.AtPrime (Ideal.span {f₁ i})) := by
    have hcomp : (algebraMap (Localization.AtPrime (Ideal.span {f i}))
        (Localization.AtPrime (Ideal.span {f₁ i}))).comp (algebraMap A _) =
        (algebraMap A₁ (Localization.AtPrime (Ideal.span {f₁ i}))).comp (algebraMap A A₁) :=
      RingHom.ext fun a ↦ Localization.localRingHom_to_map _ _ (algebraMap A A₁) (hcomap i) a
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {f i}),
      ← Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {f₁ i}), Ideal.map_map, hcomp,
      ← Ideal.map_map, Ideal.map_span, Set.image_singleton, ← hf₁ i]
  -- XIII 2.0.2: `e(q)` divides `e(Q')` for a prime `Q'` over `𝔪_{R₁}` of the normalization of `R₁`
  -- in a factor `F` of `Frac A₁ ⊗_{Frac A} L`
  obtain ⟨m₁, hm₁, Q', _, hQ', hdvd⟩ := exists_ramificationIdx_dvd_tensorProduct
    (R := Localization.AtPrime (Ideal.span {f i})) (R' := Localization.AtPrime (Ideal.span {f₁ i}))
    (K := FractionRing A) (K' := FractionRing A₁) hmi q
  let := Ideal.Quotient.field m₁
  have : Algebra.FormallyEtale (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    .of_isSeparable _ _
  have : Algebra.FinitePresentation (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B ⧸ M.asIdeal) :=
    ⟨inferInstance, inferInstance⟩
  have : Module.Finite (FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (FractionRing A₁) m₁).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable (FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    inferInstance
  -- tameness of the factor `F` over the `A₁_(fⱼ)` (XIII 2.0.2)
  have htame : ∀ j, IsTameAlgebra (Localization.AtPrime (Ideal.span {f₁ j}))
      (K := FractionRing A₁)
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) := by
    intro j
    have := hf.isPrime_span_singleton j
    obtain ⟨_, _⟩ := hf.isDiscreteValuationRing_localization j
    obtain ⟨_, _⟩ := hf₁'.isDiscreteValuationRing_localization j
    have h₀ := isTameAlgebra_of_forall_isTamelyRamifiedAt (Ideal.span {f j})
      (FractionRing A ⊗[A] B) (fun P _ hP ↦ hB j P hP)
    have h₁ := isTameAlgebra_tensorProduct_localization (Ideal.span {f j}) (Ideal.span {f₁ j})
      (hcomap j) _ h₀
    let φ : FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B) →ₐ[FractionRing A₁]
        (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
      (Ideal.Quotient.mkₐ (FractionRing A₁) m₁).comp (Algebra.TensorProduct.map
        (AlgHom.id (FractionRing A₁) (FractionRing A₁))
        (Ideal.Quotient.mkₐ (FractionRing A) M.asIdeal))
    have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp
      (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
        Ideal.Quotient.mk_surjective)
    exact IsTameAlgebra.of_surjective φ hφ h₁
  -- `A₁[1/g]` and `B' = A₁[1/g] ⊗_{A[1/g]} B`
  have hg₁ : ∏ j, f₁ j = algebraMap A A₁ (∏ j, f j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hf₁ j
  have hu₁ : IsUnit (((algebraMap A₁ (Localization.Away (∏ j, f₁ j))).comp (algebraMap A A₁))
      (∏ j, f j)) := by
    rw [RingHom.comp_apply, ← hg₁]
    exact IsLocalization.Away.algebraMap_isUnit _
  let : Algebra (Localization.Away (∏ j, f j)) (Localization.Away (∏ j, f₁ j)) :=
    (IsLocalization.Away.lift _ hu₁).toAlgebra
  have : IsScalarTower A (Localization.Away (∏ j, f j)) (Localization.Away (∏ j, f₁ j)) :=
    .of_algebraMap_eq fun a ↦ by
      change _ = IsLocalization.Away.lift _ hu₁ (algebraMap A _ a)
      rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hg₁0 : ∏ j, f₁ j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hf₁'.ne_zero j
  have hπK₁ : IsUnit (algebraMap A₁ (FractionRing A₁) (∏ j, f₁ j)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A₁ _)).mpr hg₁0)
  let : Algebra (Localization.Away (∏ j, f₁ j)) (FractionRing A₁) :=
    (IsLocalization.Away.lift _ hπK₁).toAlgebra
  have : IsScalarTower A₁ (Localization.Away (∏ j, f₁ j)) (FractionRing A₁) :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq _ hπK₁ a).symm
  let : Algebra (Localization.Away (∏ j, f j)) (FractionRing A₁) :=
    ((algebraMap (Localization.Away (∏ j, f₁ j)) (FractionRing A₁)).comp
      (algebraMap (Localization.Away (∏ j, f j)) (Localization.Away (∏ j, f₁ j)))).toAlgebra
  have : IsScalarTower (Localization.Away (∏ j, f j)) (Localization.Away (∏ j, f₁ j))
      (FractionRing A₁) := .of_algebraMap_eq fun _ ↦ rfl
  -- the map `π : Frac A₁ ⊗_{A₁[1/g]} B' → F`
  have : IsScalarTower A (Localization.Away (∏ j, f j)) (FractionRing A₁) :=
    .of_algebraMap_eq fun a ↦ by
      change _ = algebraMap (Localization.Away (∏ j, f₁ j))
        (FractionRing A₁) (algebraMap (Localization.Away (∏ j, f j))
          (Localization.Away (∏ j, f₁ j)) (algebraMap A _ a))
      rw [← IsScalarTower.algebraMap_apply A (Localization.Away (∏ j, f j))
          (Localization.Away (∏ j, f₁ j)),
        IsScalarTower.algebraMap_apply A A₁ (Localization.Away (∏ j, f₁ j)),
        ← IsScalarTower.algebraMap_apply A₁ (Localization.Away (∏ j, f₁ j)) (FractionRing A₁),
        ← IsScalarTower.algebraMap_apply A A₁ (FractionRing A₁)]
  let β₀ : B →ₐ[A]
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    (((Ideal.Quotient.mkₐ (FractionRing A₁) m₁).restrictScalars A).comp
      ((Algebra.TensorProduct.includeRight (R := FractionRing A) (A := FractionRing A₁)
        (B := FractionRing A ⊗[A] B ⧸ M.asIdeal)).restrictScalars A)).comp
      (((Ideal.Quotient.mkₐ (FractionRing A) M.asIdeal).restrictScalars A).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := FractionRing A) (B := B)))
  let β := algHomOfIsLocalization (S := Localization.Away (∏ j, f j))
    (Submonoid.powers (∏ j, f j)) β₀
  let ρ : FractionRing A₁ ⊗[Localization.Away (∏ j, f j)] B →ₐ[FractionRing A₁]
      (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) β fun _ _ ↦ Commute.all _ _
  let π := ρ.comp (Algebra.TensorProduct.cancelBaseChange (Localization.Away (∏ j, f j))
    (Localization.Away (∏ j, f₁ j)) (FractionRing A₁) (FractionRing A₁) B).toAlgHom
  have hρ : Function.Surjective ρ :=
    surjective_tensorProductLift_quotient (A := A) M.asIdeal m₁ β fun _ ↦ rfl
  have hπ : Function.Surjective π := hρ.comp (AlgEquiv.surjective _)
  have hcore := not_dvd_ramificationIdx_of_isStrictlyHenselian A₁ f₁ hf₁'
    (Localization.Away (∏ j, f₁ j) ⊗[Localization.Away (∏ j, f j)] B)
    (FractionRing A₁ ⊗[FractionRing A] (FractionRing A ⊗[A] B ⧸ M.asIdeal) ⧸ m₁) π hπ htame i Q'
  have hchar : ringChar (ResidueField A₁) = ringChar (ResidueField A) :=
    ringChar_eq_of_ringHom (ResidueField.map (algebraMap A A₁))
  intro hp
  rw [← hqe] at hp
  exact hcore (hchar ▸ hp.trans hdvd)

/-- XIII.5.2 (TAME-8), at one prime: over a regular local ring `A`, every prime of the
normalization of `A` in `Frac A ⊗_A B` over `(fᵢ)` has ramification index prime to the residue
characteristic of `A`. Proved through the strict henselization `A^{sh}`
(`not_dvd_ramificationIdx_of_faithfullyFlat`). -/
theorem not_dvd_ramificationIdx_of_isTamelyRamifiedAlong {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {r : ℕ} (f : Fin r → A) (hf : IsPartOfRegularSystemOfParameters f)
    (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away (∏ i, f i)) B]
    [IsScalarTower A (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B] (hB : IsTamelyRamifiedAlong f B) (i : Fin r)
    (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {f i})] :
    ¬ ringChar (ResidueField A) ∣ Q.ramificationIdx A := by
  have : IsLocalHom (algebraMap A (AlgebraicClosure (ResidueField A))) :=
    IsLocalRing.isLocalHom_algebraMap_of_isScalarTower
  exact not_dvd_ramificationIdx_of_faithfullyFlat
    (StrictHenselization A (AlgebraicClosure (ResidueField A))) StrictHenselization.map_maximalIdeal
    f hf B hB i Q

/-- XIII.5.2: the ramification indices above `(fᵢ)` have a common multiple prime to the residue
characteristic of the regular local ring `A` (the prime-to-`p` part of the common multiple of
`exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong`, by
`not_dvd_ramificationIdx_of_isTamelyRamifiedAlong`). -/
theorem exists_ramificationIdx_dvd_notMem_maximalIdeal {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {r : ℕ} (f : Fin r → A) (hf : IsPartOfRegularSystemOfParameters f)
    (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away (∏ i, f i)) B]
    [IsScalarTower A (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B] (hB : IsTamelyRamifiedAlong f B) (i : Fin r) :
    ∃ n : ℕ, 0 < n ∧ (n : A) ∉ maximalIdeal A ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ n := by
  have := hf.isPrime_span_singleton i
  obtain ⟨_, _⟩ := hf.isDiscreteValuationRing_localization i
  obtain ⟨N, hNf, hNdvd⟩ :=
    exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong f hf.ne_zero B hB i
  have hN0 : N ≠ 0 := fun h ↦ hNf (by rw [h, Nat.cast_zero]; exact zero_mem _)
  have hmem (m : ℕ) : (m : A) ∈ maximalIdeal A ↔ ringChar (ResidueField A) ∣ m := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec]
  rcases CharP.char_is_prime_or_zero (ResidueField A) (ringChar (ResidueField A)) with hpr | h0
  · set p := ringChar (ResidueField A)
    refine ⟨N / p ^ N.factorization p, Nat.ordCompl_pos p hN0, ?_, fun Q _ hQ ↦ ?_⟩
    · rw [hmem]
      exact Nat.not_dvd_ordCompl hpr hN0
    · -- the ramification indices are prime to `p`, so divide the prime-to-`p` part of `N`
      have hcop : Nat.Coprime (Q.ramificationIdx A) (p ^ N.factorization p) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpr).mpr
          (not_dvd_ramificationIdx_of_isTamelyRamifiedAlong f hf B hB i Q))))
      refine hcop.dvd_of_dvd_mul_left ?_
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact hNdvd Q hQ
  · refine ⟨N, Nat.pos_of_ne_zero hN0, ?_, fun Q _ hQ ↦ hNdvd Q hQ⟩
    rw [hmem, h0, zero_dvd_iff]
    exact hN0

/-- XIII.5.2 (absolute Abhyankar lemma, existence part) for every regular local ring `A`: the
`nᵢ` are prime to the residue characteristic (they divide the common multiples of
`exists_ramificationIdx_dvd_notMem_maximalIdeal`), and the extension exists
(`absoluteAbhyankar_extension`). -/
theorem absoluteAbhyankarAt (A : Type u) [CommRing A] [IsRegularLocalRing A] (r : ℕ) :
    AbsoluteAbhyankarAt A r := by
  intro f hf B _ _ _ _ _ _ hB n hn
  refine ⟨fun i hi ↦ ?_, absoluteAbhyankar_extension A f hf B hB n hn⟩
  obtain ⟨N, -, hNm, hNdvd⟩ := exists_ramificationIdx_dvd_notMem_maximalIdeal f hf B hB i
  obtain ⟨c, hc⟩ := (hn i).2 N fun Q _ hQ ↦ hNdvd Q hQ
  exact hNm (by rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hi)

/-- XIII.5.2 (absolute Abhyankar lemma; existence part), for every regular local ring: the `nᵢ`
are prime to the residue characteristic and `V'` extends to an étale covering of `X'`. -/
theorem absoluteAbhyankarStatement : AbsoluteAbhyankarStatement.{u} :=
  fun A _ _ r ↦ absoluteAbhyankarAt A r

end Reduction

end SGA.SGA1.ExposeXIII
