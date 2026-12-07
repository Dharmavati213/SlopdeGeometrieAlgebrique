/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.BaseChange
import SGA.Foundations.CommAlg.GaloisDualBasis

/-!
# The étale neighbourhood given by a model of a Galois covering

Let `Ω/Q` be a Galois extension with a dual basis up to the factor `c` (`GaloisDualBasis`), `R` a normal domain with fraction field `Q`, and `N` a finite
algebra over a smaller ring `R₂`, contained in `Ω`, which contains the dual basis. If `N` is étale over `R₂` near a point, then there is an étale neighbourhood
`R'` of this point over `R`, and the integral closure of `R` in `Ω` maps to `R'` as soon as `c` is inverted (`GaloisDualBasis.exists_etale_ringHom`).
-/

universe u

open scoped TensorProduct

namespace GaloisDualBasis

open Classical in
/-- Let `N` be an `R₂`-algebra contained in `Ω`, which contains the dual basis, and such that the traces of the products of the `b i` with the elements of `N` are in
`R₂`. The integral closure of `R` in `Ω` maps to every `R`-algebra with a map from `N` in which `c` is invertible. -/
theorem exists_ringHom_of_tensor {Q Ω : Type u} [Field Q] [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω] {ι : Type*} [Fintype ι]
    {a b : ι → Ω} {c : Ω} (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then c else 0)
    {R R₂ N : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R Q] [IsFractionRing R Q] [Algebra R Ω] [IsScalarTower R Q Ω]
    [CommRing R₂] [Algebra R₂ R] [CommRing N] [Algebra R₂ N] (j : N →+* Ω) (hj : Function.Injective j)
    (hjR : ∀ r, j (algebraMap R₂ N r) = algebraMap R Ω (algebraMap R₂ R r)) {c₂ : R₂} (hc₂ : algebraMap R Ω (algebraMap R₂ R c₂) = c)
    (ha : ∀ i, a i ∈ j.range) (hb : ∀ i, IsIntegral R (b i))
    (htr : ∀ (n : N) i, ∃ r : R₂, algebraMap R Ω (algebraMap R₂ R r) = algebraMap Q Ω (Algebra.trace Q Ω (b i * j n)))
    (T : Type u) [CommRing T] (θ : R ⊗[R₂] N →+* T) (hθc : IsUnit (θ (algebraMap R _ (algebraMap R₂ R c₂)))) :
    ∃ φ : integralClosure R Ω →+* T, ∀ r, φ (algebraMap R _ r) = θ (algebraMap R _ r) := by
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R Q Ω]
    exact (algebraMap Q Ω).injective.comp (IsFractionRing.injective R Q)
  have hQ : ∀ r : R, algebraMap R Ω r = algebraMap Q Ω (algebraMap R Q r) := fun r => IsScalarTower.algebraMap_apply _ _ _ _
  choose α hα using ha
  let : Algebra R₂ Ω := ((algebraMap R Ω).comp (algebraMap R₂ R)).toAlgebra
  have : IsScalarTower R₂ R Ω := .of_algebraMap_eq fun _ => rfl
  let j' : N →ₐ[R₂] Ω := { j with commutes' := hjR }
  let M := R ⊗[R₂] N
  let ψ : M →ₐ[R] Ω := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R Ω) j'
  have hψ : ∀ (r : R) (n : N), ψ (r ⊗ₜ n) = algebraMap R Ω r * j n := fun r n => Algebra.TensorProduct.lift_tmul _ _ _ _ _
  let cR : R := algebraMap R₂ R c₂
  -- the elements of `N`
  choose ρ hρ using htr
  have hN : ∀ n : N, algebraMap R₂ N c₂ * n = ∑ i, algebraMap R₂ N (ρ n i) * α i := fun n => hj (by
    rw [map_mul, hjR, hc₂, mul_eq_sum_trace hab (j n), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul j, hjR, hρ, hα, mul_comm])
  -- the elements of `M`
  have hM : ∀ z : M, ∃ r : ι → R, cR • z = ∑ i, r i ⊗ₜ α i ∧ ∀ i, algebraMap R Ω (r i) = algebraMap Q Ω (Algebra.trace Q Ω (b i * ψ z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, fun i => by simp⟩
    | tmul r n =>
      refine ⟨fun i => r * algebraMap R₂ R (ρ n i), ?_, fun i => ?_⟩
      · have e : cR • (r ⊗ₜ[R₂] n : M) = r ⊗ₜ[R₂] (algebraMap R₂ N c₂ * n) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
        rw [e, hN, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      · rw [hψ, map_mul, hρ, hQ r, ← map_mul]
        congr 1
        rw [mul_left_comm, ← Algebra.smul_def (algebraMap R Q r), map_smul, smul_eq_mul]
    | add x y hx hy =>
      obtain ⟨r, hr, hr'⟩ := hx
      obtain ⟨s, hs, hs'⟩ := hy
      refine ⟨r + s, ?_, fun i => ?_⟩
      · rw [smul_add, hr, hs, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (TensorProduct.add_tmul _ _ _).symm
      · rw [Pi.add_apply, map_add, hr', hs', map_add, mul_add, map_add, map_add]
  have hker : ∀ z : M, ψ z = 0 → cR • z = 0 := by
    intro z hz
    obtain ⟨r, hr, hr'⟩ := hM z
    rw [hr]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : r i = 0 := hRΩ (by rw [hr', hz, mul_zero, map_zero, map_zero, map_zero])
    rw [h1, TensorProduct.zero_tmul]
  -- the elements of the integral closure
  have hint : ∀ x : integralClosure R Ω, ∃ z : M, ψ z = algebraMap R Ω cR * (x : Ω) := by
    intro x
    have h1 : ∀ i, ∃ r : R, algebraMap R Ω r = algebraMap Q Ω (Algebra.trace Q Ω (b i * x)) := by
      intro i
      have h2 : IsIntegral R (Algebra.trace Q Ω (b i * x)) := Algebra.isIntegral_trace ((hb i).mul x.2)
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
      exact ⟨r, by rw [hQ, hr]⟩
    choose r hr using h1
    refine ⟨∑ i, r i ⊗ₜ α i, ?_⟩
    rw [map_sum, hc₂, mul_eq_sum_trace hab (x : Ω)]
    exact Finset.sum_congr rfl fun i _ => by rw [hψ, hr, hα, mul_comm]
  choose Λ hΛ using hint
  -- the map
  have hθ : ∀ z w : M, ψ z = ψ w → θ z = θ w := by
    intro z w h
    have h1 := hker (z - w) (by rw [map_sub, h, sub_self])
    have h2 := congrArg θ h1
    rw [Algebra.smul_def, map_mul, map_zero, map_sub] at h2
    exact sub_eq_zero.1 ((hθc.mul_right_eq_zero).1 h2)
  obtain ⟨v, hv⟩ := hθc
  have hcancel : ∀ x y : T, (v : T) * x = v * y → x = y := fun x y h => v.isUnit.mul_left_cancel h
  have hΛ' : ∀ (x : integralClosure R Ω) (z : M), ψ z = x → θ (Λ x) = v * θ z := by
    intro x z hz
    have h1 := hθ (Λ x) (algebraMap R M cR * z) (by rw [hΛ, map_mul, AlgHom.commutes, hz])
    rw [h1, map_mul, hv]
  let φ : integralClosure R Ω →+* T :=
    { toFun := fun x => ↑v⁻¹ * θ (Λ x)
      map_one' := by rw [hΛ' 1 1 (by rw [map_one]; rfl), map_one, mul_one, Units.inv_mul]
      map_zero' := by rw [hΛ' 0 0 (by rw [map_zero]; rfl), map_zero, mul_zero, mul_zero]
      map_mul' := fun x y => by
        have h1 := hθ (algebraMap R M cR * Λ (x * y)) (Λ x * Λ y) (by
          rw [map_mul, AlgHom.commutes, hΛ, map_mul, hΛ, hΛ]
          change algebraMap R Ω cR * (algebraMap R Ω cR * ((x : Ω) * y)) = _
          ring)
        rw [map_mul, map_mul, ← hv] at h1
        refine hcancel _ _ (hcancel _ _ ?_)
        calc (v : T) * (v * (↑v⁻¹ * θ (Λ (x * y)))) = v * θ (Λ (x * y)) := by rw [Units.mul_inv_cancel_left]
          _ = θ (Λ x) * θ (Λ y) := h1
          _ = (v * (↑v⁻¹ * θ (Λ x))) * (v * (↑v⁻¹ * θ (Λ y))) := by rw [Units.mul_inv_cancel_left, Units.mul_inv_cancel_left]
          _ = _ := by ring
      map_add' := fun x y => by
        have h1 := hθ (Λ (x + y)) (Λ x + Λ y) (by
          rw [hΛ, map_add, hΛ, hΛ, ← mul_add]
          rfl)
        rw [h1, map_add, mul_add] }
  refine ⟨φ, fun r => ?_⟩
  change ↑v⁻¹ * θ (Λ (algebraMap R _ r)) = _
  rw [hΛ' (algebraMap R _ r) (algebraMap R M r) (by rw [AlgHom.commutes]; rfl), Units.inv_mul_cancel_left]

open Classical in
/-- Let `N` be a finite `R₂`-algebra contained in `Ω`, which contains the dual basis, and such that the traces of the products of the `b i` with the elements of
`N` are in `R₂`. Let `𝔮` be a prime of `R` and `f ∈ R₂` be not in `𝔮`, such that `N` is étale over `R₂` where `f` is invertible. Then there are an étale
`R`-algebra `R'` and a prime `𝔮'` over `𝔮`, such that the integral closure of `R` in `Ω` maps to every `R'`-algebra in which `c` is invertible. -/
theorem exists_etale_ringHom {Q Ω : Type u} [Field Q] [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω] {ι : Type*} [Fintype ι]
    {a b : ι → Ω} {c : Ω} (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then c else 0)
    {R R₂ N : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R Q] [IsFractionRing R Q] [Algebra R Ω] [IsScalarTower R Q Ω]
    [CommRing R₂] [Algebra R₂ R] [CommRing N] [Algebra R₂ N] [Module.Finite R₂ N] (j : N →+* Ω) (hj : Function.Injective j)
    (hjR : ∀ r, j (algebraMap R₂ N r) = algebraMap R Ω (algebraMap R₂ R r)) {c₂ : R₂} (hc₂ : algebraMap R Ω (algebraMap R₂ R c₂) = c)
    (ha : ∀ i, a i ∈ j.range) (hb : ∀ i, IsIntegral R (b i))
    (htr : ∀ (n : N) i, ∃ r : R₂, algebraMap R Ω (algebraMap R₂ R r) = algebraMap Q Ω (Algebra.trace Q Ω (b i * j n)))
    (𝔮 : Ideal R) [𝔮.IsPrime] (f : R₂) (hf : algebraMap R₂ R f ∉ 𝔮) [Algebra.Etale R₂ (Localization.Away (algebraMap R₂ N f))] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (𝔮' : Ideal R') (_ : 𝔮'.IsPrime),
      𝔮'.comap (algebraMap R R') = 𝔮 ∧ ∀ (T : Type u) [CommRing T] (τ : R' →+* T), IsUnit (τ (algebraMap R R' (algebraMap R₂ R c₂))) →
        ∃ φ : integralClosure R Ω →+* T, ∀ r, φ (algebraMap R _ r) = τ (algebraMap R R' r) := by
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R Q Ω]
    exact (algebraMap Q Ω).injective.comp (IsFractionRing.injective R Q)
  let : Algebra R₂ Ω := ((algebraMap R Ω).comp (algebraMap R₂ R)).toAlgebra
  have : IsScalarTower R₂ R Ω := .of_algebraMap_eq fun _ => rfl
  let j' : N →ₐ[R₂] Ω := { j with commutes' := hjR }
  let M := R ⊗[R₂] N
  let ψ : M →ₐ[R] Ω := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R Ω) j'
  -- the étale algebra
  let Nf := Localization.Away (algebraMap R₂ N f)
  let R' := R ⊗[R₂] Nf
  let μ : M →ₐ[R] R' := Algebra.TensorProduct.map (AlgHom.id R R) (IsScalarTower.toAlgHom R₂ N Nf)
  let : Algebra M R' := μ.toRingHom.toAlgebra
  have : IsScalarTower R M R' := .of_algebraMap_eq fun r => (μ.commutes r).symm
  let Sf : Submonoid N := Submonoid.powers (algebraMap R₂ N f)
  have hloc : IsLocalization (Sf.map (Algebra.TensorProduct.includeRight (R := R₂) (A := R))) R' :=
    IsLocalization.tensorProduct_tensorProduct_right R₂ R Sf Nf (by
      ext n
      change μ ((1 : R) ⊗ₜ[R₂] n) = (1 : R) ⊗ₜ[R₂] algebraMap N Nf n
      rfl)
  -- the prime
  have hinjM : Function.Injective (algebraMap R M) := fun r s h => hRΩ (by
    have h1 := congrArg ψ h
    rwa [AlgHom.commutes, AlgHom.commutes] at h1)
  obtain ⟨𝔫, -, h𝔫, h𝔫𝔮⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := M) 𝔮 ⊥ (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinjM]
    exact bot_le)
  have hdisj : Disjoint (Sf.map (Algebra.TensorProduct.includeRight (R := R₂) (A := R)) : Set M) 𝔫 := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ hmem
    refine hf ?_
    have e : (Algebra.TensorProduct.includeRight : N →ₐ[R₂] M) (algebraMap R₂ N f ^ k) = algebraMap R M (algebraMap R₂ R f) ^ k := by
      rw [map_pow, AlgHom.commutes, ← IsScalarTower.algebraMap_apply R₂ R M]
    have h1 : algebraMap R M (algebraMap R₂ R f) ^ k ∈ 𝔫 := e ▸ hmem
    rw [← h𝔫𝔮]
    exact h𝔫.mem_of_pow_mem k h1
  have hp : (𝔫.map (algebraMap M R')).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ R' 𝔫 h𝔫 hdisj
  have hu : (𝔫.map (algebraMap M R')).under M = 𝔫 := IsLocalization.under_map_of_isPrime_disjoint _ R' h𝔫 hdisj
  refine ⟨R', inferInstance, inferInstance, inferInstance, 𝔫.map (algebraMap M R'), hp, ?_, fun T _ τ hτ => ?_⟩
  · rw [IsScalarTower.algebraMap_eq R M R', ← Ideal.comap_comap]
    change Ideal.comap (algebraMap R M) ((𝔫.map (algebraMap M R')).under M) = 𝔮
    rw [hu, h𝔫𝔮]
  -- the map
  have hθR : ∀ r : R, (τ.comp μ.toRingHom) (algebraMap R M r) = τ (algebraMap R R' r) := fun r => congrArg τ (μ.commutes r)
  obtain ⟨φ, hφ⟩ := exists_ringHom_of_tensor hab j hj hjR hc₂ ha hb htr T (τ.comp μ.toRingHom) (by rw [hθR]; exact hτ)
  exact ⟨φ, fun r => by rw [hφ, hθR]⟩

end GaloisDualBasis
