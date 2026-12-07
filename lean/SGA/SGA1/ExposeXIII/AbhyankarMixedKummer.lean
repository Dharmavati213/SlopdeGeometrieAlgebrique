/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.Abhyankar
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# SGA 1, Exposé XIII, 5.2: the Kummer step in mixed characteristic

Two ingredients of the proof of XIII.5.2 (`AbsoluteAbhyankarStatement`) in mixed characteristic,
where the exponents `nᵢ` are shown to be prime to the residue characteristic by passing to a
strict henselization and comparing with a Kummer covering.

* `ramificationIdx_dvd_finrank_of_algHom`: for a discrete valuation ring `R` with fraction field
  `K` and a field `F` embedded over `K` in a finite Galois extension `L/K`, the ramification
  indices of the normalization of `R` in `F` over `𝔪_R` divide `[L : K]`.
* `exists_algHom_isGalois_of_kummerAlgebra`: over a strictly henselian regular local ring `A`,
  the fraction field `F` of a domain `B` finite over `A[1/∏ fᵢ]` mapping to the Kummer algebra
  `A[1/∏ fᵢ][Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` (`nᵢ` prime to the residue characteristic) embeds over
  `K = Frac A` into a Galois extension of `K` of degree dividing `∏ nᵢ`.

The second uses that `A` contains the `nᵢ`-th roots of unity (Hensel's lemma,
`exists_isPrimitiveRoot_of_henselianLocalRing`), so that the splitting field of
`∏ (X^{nᵢ} - fᵢ)` over `K` is a Kummer extension, Galois of degree dividing `∏ nᵢ`
(`isGalois_and_finrank_dvd_prod_of_isSplittingField`).
-/

universe u

open IsLocalRing Polynomial
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

/-- Ramification indices in a subextension of a Galois extension divide the degree: for a discrete
valuation ring `R` with fraction field `K`, a field `F` embedded over `K` in a finite Galois
extension `L/K`, every prime of the normalization of `R` in `F` over `𝔪_R` has ramification
index dividing `[L : K]`. -/
theorem ramificationIdx_dvd_finrank_of_algHom (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (F L : Type*) [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra R F] [Algebra R L]
    [IsScalarTower R K F] [IsScalarTower R K L] [FiniteDimensional K L] [IsGalois K L]
    (σ : F →ₐ[K] L) (Q : Ideal (integralClosure R F)) [Q.IsPrime]
    [Q.LiesOver (maximalIdeal R)] :
    Q.ramificationIdx R ∣ Module.finrank K L := by
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  have : IsScalarTower R F L := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R K F, IsScalarTower.algebraMap_apply R K L,
      ← IsScalarTower.algebraMap_apply K F L]
  have : FiniteDimensional K F := FiniteDimensional.of_injective σ.toLinearMap σ.injective
  have : Algebra.IsSeparable K F := Algebra.IsSeparable.of_algHom K L σ
  let := integralClosure.algebraOfTower R F L
  have := integralClosure.flat_of_tower R F L K
  have : Algebra.IsIntegral (integralClosure R F) (integralClosure R L) :=
    ⟨fun x ↦ (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
  obtain ⟨P, -, _, hPQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := integralClosure R L) Q ⊥ (by
      rw [Ideal.comap_bot_of_injective _
        (integralClosure.algebraMap_algebraOfTower_injective R F L)]
      exact bot_le)
  have : P.LiesOver Q := ⟨hPQ.symm⟩
  have : P.LiesOver (maximalIdeal R) := Ideal.LiesOver.trans P Q (maximalIdeal R)
  exact (Ideal.ramificationIdx_below_dvd Q P).trans (ramificationIdx_dvd_finrank R L P)

/-- Hensel's lemma for `X^n - 1`: a henselian local ring with separably closed residue field
contains a primitive `n`-th root of unity for every `n` invertible in it. -/
theorem exists_isPrimitiveRoot_of_henselianLocalRing (A : Type*) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] {n : ℕ}
    (hn : (n : A) ∉ maximalIdeal A) : ∃ ζ : A, IsPrimitiveRoot ζ n := by
  have hn0 : (n : ResidueField A) ≠ 0 := by
    rwa [← map_natCast (residue A), Ne, residue_eq_zero_iff]
  have : NeZero (n : ResidueField A) := ⟨hn0⟩
  have : NeZero n := ⟨by rintro rfl; exact hn0 Nat.cast_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ResidueField A) n
  obtain ⟨a₀, rfl⟩ := residue_surjective ζ₀
  obtain ⟨ζ, hζ, hζa⟩ := HenselianLocalRing.is_henselian (X ^ n - C 1 : A[X])
    (monic_X_pow_sub_C 1 (NeZero.ne n)) a₀ (by
      rw [← residue_eq_zero_iff]
      simp [hζ₀.pow_eq_one]) (by
      rw [← residue_ne_zero_iff_isUnit]
      have : residue A (eval a₀ (derivative (X ^ n - C 1 : A[X]))) =
          n * residue A a₀ ^ (n - 1) := by simp [derivative_X_pow]
      rw [this]
      exact mul_ne_zero hn0 (pow_ne_zero _ (hζ₀.ne_zero (NeZero.ne n))))
  have hres : residue A ζ = residue A a₀ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hζa
  refine ⟨ζ, ?_, fun l hl ↦ hζ₀.dvd_of_pow_eq_one l ?_⟩
  · simpa [sub_eq_zero] using hζ
  · rw [← hres, ← map_pow, hl, map_one]

/-- If `K` contains a primitive `n`-th root of unity and `t ≠ 0` in an extension `L` of `K` has
`tⁿ ∈ K`, then `σ ↦ σ t / t` is a homomorphism `Gal(L/K) → μₙ(L)` (the `n`-th roots of unity of
`L` lie in `K`, so are fixed by `Gal(L/K)`). -/
theorem exists_monoidHom_rootsOfUnity_mul_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) {t : L} (ht0 : t ≠ 0)
    (ht : ∃ a : K, t ^ n = algebraMap K L a) :
    ∃ χ : Gal(L/K) →* rootsOfUnity n L, ∀ σ, ((χ σ : Lˣ) : L) * t = σ t := by
  obtain ⟨a, ha⟩ := ht
  have hfix : ∀ (σ : Gal(L/K)) (η : rootsOfUnity n L), σ ((η : Lˣ) : L) = ((η : Lˣ) : L) := by
    intro σ η
    rw [← rootsOfUnityEquivOfPrimitiveRoots_symm_apply (algebraMap K L).injective hζ η,
      AlgEquiv.commutes]
  have hpow : ∀ σ : Gal(L/K), (σ t / t) ^ n = 1 := by
    intro σ
    rw [div_pow, ← map_pow, ha, AlgEquiv.commutes, ← ha, div_self (pow_ne_zero _ ht0)]
  have hfix' : ∀ σ τ : Gal(L/K), σ (τ t / t) = τ t / t := fun σ τ ↦ by
    simpa only [rootsOfUnity.coe_mkOfPowEq] using hfix σ (rootsOfUnity.mkOfPowEq _ (hpow τ))
  refine ⟨
    { toFun := fun σ ↦ rootsOfUnity.mkOfPowEq (σ t / t) (hpow σ)
      map_one' := ?_
      map_mul' := ?_ }, fun σ ↦ ?_⟩
  · apply Subtype.ext
    apply Units.ext
    simp [div_self ht0]
  · intro σ τ
    apply Subtype.ext
    apply Units.ext
    simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul, AlgEquiv.mul_apply]
    calc σ (τ t) / t = σ (τ t / t * t) / t := by rw [div_mul_cancel₀ _ ht0]
      _ = σ t / t * (τ t / t) := by rw [map_mul, hfix']; ring
  · simp [div_mul_cancel₀ _ ht0]

/-- Kummer theory: if `K` contains primitive `nᵢ`-th roots of unity, `nᵢ ≠ 0` in `K` and
`gᵢ ≠ 0`, then in the splitting field `L` of `∏ (X^{nᵢ} - gᵢ)` each `gᵢ` has an `nᵢ`-th root, and
`L/K` is Galois of degree dividing `∏ nᵢ` (`Gal(L/K)` embeds in `∏ μ_{nᵢ}`). -/
theorem isGalois_and_finrank_dvd_prod_of_isSplittingField {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype ι] (n : ι → ℕ) (g : ι → K) (hn : ∀ i, (n i : K) ≠ 0)
    (hg : ∀ i, g i ≠ 0) (hζ : ∀ i, (primitiveRoots (n i) K).Nonempty)
    [IsSplittingField K L (∏ i, (X ^ n i - C (g i)))] :
    (∀ i, ∃ t : L, t ^ n i = algebraMap K L (g i)) ∧ IsGalois K L ∧
      Module.finrank K L ∣ ∏ i, n i := by
  classical
  set p : K[X] := ∏ i, (X ^ n i - C (g i)) with hp
  have hn0 : ∀ i, NeZero (n i) := fun i ↦ ⟨fun h ↦ hn i (by simp [h])⟩
  have hp0 : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_pow_sub_C_ne_zero (NeZero.pos (n i)) _
  have hroot : ∀ i, ∃ t : L, t ^ n i = algebraMap K L (g i) := by
    intro i
    have hs : Splits ((X ^ n i - C (g i)).map (algebraMap K L)) :=
      (IsSplittingField.splits L p).of_dvd (Polynomial.map_ne_zero hp0)
        (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    obtain ⟨t, ht⟩ := hs.exists_eval_eq_zero (by
      rw [degree_map, degree_X_pow_sub_C (NeZero.pos (n i))]
      exact_mod_cast NeZero.ne (n i))
    exact ⟨t, by simpa [sub_eq_zero] using ht⟩
  refine ⟨hroot, ?_⟩
  choose t ht using hroot
  have ht0 : ∀ i, t i ≠ 0 := fun i h ↦ hg i <| (algebraMap K L).injective <| by
    rw [← ht i, h, zero_pow (NeZero.ne _), map_zero]
  -- every root of `p` is a root of some `X^{nᵢ} - gᵢ`, hence separable and of the form `ζ tᵢ`
  have hrootSet : ∀ s ∈ p.rootSet L, ∃ i, s ^ n i = algebraMap K L (g i) := by
    intro s hs
    rw [mem_rootSet, hp, map_prod, Finset.prod_eq_zero_iff] at hs
    obtain ⟨i, -, hi⟩ := hs.2
    exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  have hsep : ∀ s ∈ p.rootSet L, IsSeparable K s := by
    intro s hs
    obtain ⟨i, hi⟩ := hrootSet s hs
    exact (separable_X_pow_sub_C (g i) (hn i) (hg i)).of_dvd (minpoly.dvd K s (by simp [hi]))
  have hmem : ∀ s ∈ p.rootSet L, s ∈ Algebra.adjoin K (Set.range t) := by
    intro s hs
    obtain ⟨i, hi⟩ := hrootSet s hs
    have h1 : (s / t i) ^ n i = 1 := by rw [div_pow, hi, ← ht i, div_self (pow_ne_zero _ (ht0 i))]
    have hz := rootsOfUnityEquivOfPrimitiveRoots_symm_apply (algebraMap K L).injective (hζ i)
      (rootsOfUnity.mkOfPowEq _ h1)
    rw [rootsOfUnity.coe_mkOfPowEq] at hz
    obtain ⟨z, hz⟩ : ∃ z : K, algebraMap K L z = s / t i := ⟨_, hz⟩
    have : s = algebraMap K L z * t i := by rw [hz, div_mul_cancel₀ _ (ht0 i)]
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ z)
      (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hadj : Algebra.adjoin K (Set.range t) = ⊤ := by
    rw [eq_top_iff, ← IsSplittingField.adjoin_rootSet L p]
    exact Algebra.adjoin_le hmem
  have : Algebra.IsSeparable K L := by
    rw [← separableClosure.eq_top_iff, eq_top_iff]
    intro x _
    have hx : x ∈ (⊤ : Subalgebra K L) := Algebra.mem_top
    rw [← IsSplittingField.adjoin_rootSet L p] at hx
    exact (Algebra.adjoin_le (S := (separableClosure K L).toSubalgebra)
      fun s hs ↦ mem_separableClosure_iff.mpr (hsep s hs)) hx
  have := Normal.of_isSplittingField (E := L) p
  have := IsSplittingField.finiteDimensional L p
  have hGal : IsGalois K L := ⟨⟩
  refine ⟨hGal, ?_⟩
  -- `Gal(L/K) → ∏ μ_{nᵢ}(L)`, `σ ↦ (σ tᵢ / tᵢ)ᵢ`, is injective
  choose χ hχ using fun i ↦
    exists_monoidHom_rootsOfUnity_mul_eq (hζ i) (ht0 i) ⟨g i, ht i⟩
  have hinj : Function.Injective (MonoidHom.pi χ) := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hσt : ∀ i, σ (t i) = t i := fun i ↦ by
      rw [← hχ i σ, show χ i σ = 1 from congrFun hσ i]
      simp
    refine AlgEquiv.ext fun x ↦ ?_
    have := AlgHom.ext_of_adjoin_eq_top hadj (φ₁ := (σ : L →ₐ[K] L)) (φ₂ := AlgHom.id K L)
      (by rintro _ ⟨i, rfl⟩; exact hσt i)
    exact AlgHom.congr_fun this x
  have hcard : ∀ i, Nat.card (rootsOfUnity (n i) L) = n i := by
    intro i
    obtain ⟨ζ, hζi⟩ := hζ i
    rw [mem_primitiveRoots (NeZero.pos (n i))] at hζi
    exact (hζi.map_of_injective (algebraMap K L).injective).card_rootsOfUnity
  rw [← IsGalois.card_aut_eq_finrank, ← Finset.prod_congr rfl fun i _ ↦ hcard i, ← Nat.card_pi]
  exact Subgroup.card_dvd_of_injective _ hinj

/-- XIII.5.2, the Kummer step: over a strictly henselian regular local ring `A`, if an integral
domain `B` integral over `A[1/∏ fᵢ]` with fraction field `F` maps to the Kummer algebra
`A[1/∏ fᵢ][Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` with `nᵢ` prime to the residue characteristic, then `F` embeds over
`K = Frac A` into a Galois extension of `K` of degree dividing `∏ nᵢ` (`K` contains the `nᵢ`-th
roots of unity, by Hensel's lemma, so `K(fᵢ^{1/nᵢ})` is a Kummer extension). Of the hypothesis
`hf` only `fᵢ ≠ 0` is used. -/
theorem exists_algHom_isGalois_of_kummerAlgebra
    (A : Type u) [CommRing A] [IsRegularLocalRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] {r : ℕ} (f : Fin r → A)
    (hf : IsPartOfRegularSystemOfParameters f)
    (n : Fin r → ℕ) (hn : ∀ i, 0 < n i ∧ (n i : A) ∉ maximalIdeal A)
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra (Localization.Away (∏ i, f i)) K] [IsScalarTower A (Localization.Away (∏ i, f i)) K]
    (F : Type u) [Field F] [Algebra K F] [Algebra (Localization.Away (∏ i, f i)) F]
    [IsScalarTower (Localization.Away (∏ i, f i)) K F]
    (B : Subalgebra (Localization.Away (∏ i, f i)) F) [IsFractionRing B F]
    [Algebra.IsIntegral (Localization.Away (∏ i, f i)) B]
    (ψ : B →ₐ[Localization.Away (∏ i, f i)]
      KummerAlgebra n (fun i ↦ algebraMap A (Localization.Away (∏ i, f i)) (f i))) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsGalois K L ∧
      Module.finrank K L ∣ ∏ i, n i ∧ Nonempty (F →ₐ[K] L) := by
  classical
  -- the field part: `K` contains the roots of unity, and the Kummer extension `L`
  have hg : ∀ i, algebraMap A K (f i) ≠ 0 := fun i ↦
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (hf.ne_zero i)
  have hnK : ∀ i, (n i : K) ≠ 0 := fun i ↦ by
    have hu : IsUnit (n i : A) := by
      by_contra h
      exact (hn i).2 ((mem_maximalIdeal _).mpr h)
    rw [← map_natCast (algebraMap A K)]
    exact (hu.map (algebraMap A K)).ne_zero
  have hζ : ∀ i, (primitiveRoots (n i) K).Nonempty := fun i ↦ by
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_henselianLocalRing A (hn i).2
    exact ⟨algebraMap A K ζ, (mem_primitiveRoots (hn i).1).mpr
      (hζ.map_of_injective (IsFractionRing.injective A K))⟩
  let L := (∏ i, (X ^ n i - C (algebraMap A K (f i)))).SplittingField
  obtain ⟨hroot, hGal, hdvd⟩ := isGalois_and_finrank_dvd_prod_of_isSplittingField (L := L) n
    (fun i ↦ algebraMap A K (f i)) hnK hg hζ
  refine ⟨L, inferInstance, inferInstance, hGal, hdvd, ?_⟩
  -- the map `B → Kummer → L`, `Tᵢ ↦ tᵢ`
  choose t ht using hroot
  have ht' : ∀ i, t i ^ n i = algebraMap (Localization.Away (∏ i, f i)) L
      (algebraMap A (Localization.Away (∏ i, f i)) (f i)) := fun i ↦ by
    rw [ht i, IsScalarTower.algebraMap_apply (Localization.Away (∏ i, f i)) K L,
      ← IsScalarTower.algebraMap_apply A (Localization.Away (∏ i, f i)) K]
  let φ : B →ₐ[Localization.Away (∏ i, f i)] L := (KummerAlgebra.lift t ht').comp ψ
  have hAfL : Function.Injective (algebraMap (Localization.Away (∏ i, f i)) L) := by
    have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (∏ i, f i)) (Localization.Away (∏ i, f i)) K
    rw [IsScalarTower.algebraMap_eq (Localization.Away (∏ i, f i)) K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  -- it is injective: a nonzero prime of `B` does not lie over `0`
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hP : (RingHom.ker φ).comap (algebraMap (Localization.Away (∏ i, f i)) B) = ⊥ := by
      ext a
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, Ideal.mem_bot]
      exact ⟨fun h ↦ hAfL (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
    have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have := RingHom.domain_nontrivial (algebraMap (Localization.Away (∏ i, f i)) L)
    have := Ideal.eq_bot_of_comap_eq_bot hP
    rwa [← RingHom.mem_ker, this, Ideal.mem_bot] at hx
  -- extend to `F = Frac B`, and check `K`-linearity on `A`
  let Φ : F →ₐ[Localization.Away (∏ i, f i)] L := IsFractionRing.liftAlgHom (K := F) hφ
  have hcomm : (Φ : F →+* L).comp (algebraMap K F) = algebraMap K L := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [IsScalarTower.algebraMap_apply A (Localization.Away (∏ i, f i)) K,
      ← IsScalarTower.algebraMap_apply (Localization.Away (∏ i, f i)) K F, AlgHom.commutes,
      IsScalarTower.algebraMap_apply (Localization.Away (∏ i, f i)) K L]
  exact ⟨{ (Φ : F →+* L) with commutes' := fun k ↦ RingHom.congr_fun hcomm k }⟩

end SGA.SGA1.ExposeXIII
