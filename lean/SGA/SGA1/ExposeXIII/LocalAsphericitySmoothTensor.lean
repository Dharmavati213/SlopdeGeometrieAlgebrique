/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.RingHom.Flat
import SGA.SGA1.ExposeXIII.LocalAcyclicity
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothSection

/-!
# SGA 4 XV 2.1 for rings

Let `O₀ → C₀` be a flat local map of strictly henselian local rings, such that every finite subset of `C₀` lies in the image of a smooth `O₀`-algebra over which `C₀` is flat
(for instance, a map of strict localizations given by a smooth morphism). Let `K` be a separably closed field, algebraic over a residue field of `O₀`. If
`Spec (C₀ ⊗ K)` is connected, it is `1`-aspherical for the primes which are invertible in `O₀` (`isOneAspherical_spec_tensorProduct`).

We replace `O₀` by the integral closure `O` of its image in `K`, which is a strictly henselian normal domain with fraction field `K`. Then `C₀ ⊗ O` is strictly henselian, a
union of smooth `O`-algebras, and its generic fibre is `C₀ ⊗ K`. So `exists_section_of_isUnionSmooth` applies.
-/

universe u

open scoped TensorProduct
open IsLocalRing CategoryTheory AlgebraicGeometry AlgebraicGeometry.CohomologyAux

namespace SGA.SGA1.ExposeXIII

/-- A ring with connected spectrum has no idempotents except `0` and `1`. -/
theorem trivialIdempotents_of_connectedSpace_primeSpectrum {A : Type*} [CommRing A] [ConnectedSpace (PrimeSpectrum A)] : TrivialIdempotents A := fun e he => by
  rcases isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩) with h1 | h1
  · left
    have h2 : IsNilpotent e := (PrimeSpectrum.basicOpen_eq_bot_iff e).1 (TopologicalSpace.Opens.ext h1)
    exact he.eq_zero_of_isNilpotent h2
  · right
    have h2 : IsUnit e := by
      by_contra hno
      obtain ⟨P, hP, heP⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hno)
      have h3 : (⟨P, hP.isPrime⟩ : PrimeSpectrum A) ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := h1 ▸ Set.mem_univ _
      exact h3 heP
    exact h2.mul_left_cancel (by rw [he.eq, mul_one])

/-- An integer is invertible as soon as its prime divisors are. -/
theorem isUnit_natCast_of_forall_prime {A : Type*} [CommRing A] {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → p ∣ n → IsUnit (p : A)) : IsUnit (n : A) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · rw [h1, Nat.cast_one]
      exact isUnit_one
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hm : m ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
      rw [Nat.cast_mul]
      exact (h p hp (dvd_mul_right p m)).mul (ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hp.one_lt) hm fun q hq hqm =>
        h q hq (hqm.mul_left p))

/-- The base change of a flat algebra map. -/
theorem flat_tensorProduct_map {O₀ O Y C₀ : Type u} [CommRing O₀] [CommRing O] [CommRing Y] [CommRing C₀] [Algebra O₀ O] [Algebra O₀ Y] [Algebra O₀ C₀] (m : Y →ₐ[O₀] C₀)
    (hm : (m : Y →+* C₀).Flat) : (Algebra.TensorProduct.map m (AlgHom.id O₀ O) : Y ⊗[O₀] O →+* C₀ ⊗[O₀] O).Flat := by
  let : Algebra Y C₀ := (m : Y →+* C₀).toAlgebra
  have : IsScalarTower O₀ Y C₀ := .of_algebraMap_eq fun x => (m.commutes x).symm
  have hf : Module.Flat Y C₀ := hm
  let e : (Y ⊗[O₀] O) ⊗[Y] C₀ ≃+* C₀ ⊗[O₀] O :=
    (Algebra.TensorProduct.comm Y (Y ⊗[O₀] O) C₀).toRingEquiv.trans (Algebra.TensorProduct.cancelBaseChange O₀ Y Y C₀ O).toRingEquiv
  have h1 : (algebraMap (Y ⊗[O₀] O) ((Y ⊗[O₀] O) ⊗[Y] C₀)).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have h2 : (e : (Y ⊗[O₀] O) ⊗[Y] C₀ →+* C₀ ⊗[O₀] O).Flat := RingHom.Flat.of_bijective e.bijective
  have h3 : (e : (Y ⊗[O₀] O) ⊗[Y] C₀ →+* C₀ ⊗[O₀] O).comp (algebraMap (Y ⊗[O₀] O) ((Y ⊗[O₀] O) ⊗[Y] C₀)) =
      (Algebra.TensorProduct.map m (AlgHom.id O₀ O) : Y ⊗[O₀] O →+* C₀ ⊗[O₀] O) := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul y o =>
      change Algebra.TensorProduct.cancelBaseChange O₀ Y Y C₀ O ((1 : C₀) ⊗ₜ[Y] (y ⊗ₜ[O₀] o)) = m y ⊗ₜ o
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  rw [← h3]
  exact RingHom.Flat.comp h1 h2

set_option maxHeartbeats 1600000 in
-- many tensor products
/-- SGA 4 XV 2.1 for rings. -/
theorem isOneAspherical_spec_tensorProduct {O₀ C₀ : Type u} [CommRing O₀] [CommRing C₀] [IsStrictlyHenselian O₀] [IsStrictlyHenselian C₀] [Algebra O₀ C₀]
    [IsLocalHom (algebraMap O₀ C₀)] [Module.Flat O₀ C₀]
    (hU : ∀ W : Finset C₀, ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra O₀ Y) (_ : Algebra.Smooth O₀ Y) (m : Y →ₐ[O₀] C₀),
      (m : Y →+* C₀).Flat ∧ ∀ w ∈ W, w ∈ Set.range m)
    {K : Type u} [Field K] [IsSepClosed K] [Algebra O₀ K] (halg : ∀ z : K, ∃ p : Polynomial O₀, p.map (algebraMap O₀ K) ≠ 0 ∧ Polynomial.aeval z p = 0)
    (hconn : ConnectedSpace (PrimeSpectrum (C₀ ⊗[O₀] K))) (L : Set ℕ) (hL : ∀ ℓ ∈ L, IsUnit (ℓ : O₀)) :
    IsOneAspherical L (Spec (.of (C₀ ⊗[O₀] K))) := by
  refine ⟨hconn, fun Ω' _ _ z => ?_⟩
  -- the base
  let A := O₀ ⧸ RingHom.ker (algebraMap O₀ K)
  let : Algebra A K := (Ideal.Quotient.lift _ (algebraMap O₀ K) fun _ h => h).toAlgebra
  have : IsScalarTower O₀ A K := .of_algebraMap_eq fun _ => rfl
  have hAK : Function.Injective (algebraMap A K) := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hdomA : IsDomain A := hAK.isDomain (algebraMap A K)
  have hlocA : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hshA : IsStrictlyHenselian A := IsStrictlyHenselian.of_finite (A := O₀) A
  have hAKalg : Algebra.IsAlgebraic A K := ⟨fun z => by
    obtain ⟨p, hp, hpz⟩ := halg z
    refine ⟨p.map (algebraMap O₀ A), fun h0 => hp ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_eq O₀ A K, ← Polynomial.map_map, h0, Polynomial.map_zero]
    · rw [Polynomial.aeval_map_algebraMap, hpz]⟩
  let O := integralClosure A K
  have hfrO : IsFractionRing O K := integralClosure.isFractionRing_of_algebraic fun x hx => hAK (hx.trans (map_zero _).symm)
  have hicO : IsIntegrallyClosed O := (isIntegrallyClosed_iff K).2 fun {w} hw => ⟨⟨w, isIntegral_trans (R := A) (A := O) w hw⟩, rfl⟩
  have hlocO : IsLocalRing O := HenselianLocalRing.isLocalRing_of_isIntegral A fun e he => IsIdempotentElem.iff_eq_zero_or_one.1 he
  have hshO : IsStrictlyHenselian O := isStrictlyHenselian_of_isIntegral A O
  have hO₀O : Algebra.IsIntegral O₀ O := ⟨fun o => by
    have h1 : IsIntegral A o := Algebra.IsIntegral.isIntegral o
    exact isIntegral_trans (R := O₀) (A := A) o h1⟩
  -- the local algebra
  let C := C₀ ⊗[O₀] O
  let S := C₀ ⊗[O₀] K
  let : Algebra O C := (Algebra.TensorProduct.includeRight : O →ₐ[O₀] C).toRingHom.toAlgebra
  have hOC' : ∀ o : O, algebraMap O C o = (1 : C₀) ⊗ₜ o := fun _ => rfl
  have : IsScalarTower O₀ O C := .of_algebraMap_eq fun x => ((Algebra.TensorProduct.includeRight : O →ₐ[O₀] C).commutes x).symm
  let j : C →ₐ[C₀] S := Algebra.TensorProduct.map (AlgHom.id C₀ C₀) (IsScalarTower.toAlgHom O₀ O K)
  let : Algebra C S := j.toRingHom.toAlgebra
  have : IsScalarTower C₀ C S := .of_algebraMap_eq fun x => (j.commutes x).symm
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors O)) S :=
    IsLocalization.tensorProduct_tensorProduct_right O₀ C₀ (nonZeroDivisors O) K (by
      ext o
      change j ((1 : C₀) ⊗ₜ[O₀] o) = (1 : C₀) ⊗ₜ[O₀] algebraMap O K o
      rfl)
  have hjinj : Function.Injective (algebraMap C S) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := C₀) (IsScalarTower.toAlgHom O₀ O K).toLinearMap Subtype.val_injective
  have hntS : Nontrivial S := by
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum S) := inferInstance
    exact p.nontrivial
  have hntC : Nontrivial C := (algebraMap C S).domain_nontrivial
  have hidC : TrivialIdempotents C := fun e he => by
    rcases (trivialIdempotents_of_connectedSpace_primeSpectrum : TrivialIdempotents S) _ (he.map (algebraMap C S)) with h1 | h1
    · exact Or.inl (hjinj (h1.trans (map_zero _).symm))
    · exact Or.inr (hjinj (h1.trans (map_one _).symm))
  have hintC : Algebra.IsIntegral C₀ C := inferInstance
  have hlocC : IsLocalRing C := HenselianLocalRing.isLocalRing_of_isIntegral C₀ hidC
  have hshC : IsStrictlyHenselian C := isStrictlyHenselian_of_isIntegral C₀ C
  -- the union of smooth algebras
  have hUC : IsUnionSmooth O C := by
    refine isUnionSmooth_of_flat fun W => ?_
    classical
    choose T hT using fun w : C => TensorProduct.exists_finset w
    obtain ⟨Y, _, _, _, m, hmf, hmW⟩ := hU (W.biUnion fun w => (T w).image Prod.fst)
    let R := Y ⊗[O₀] O
    let : Algebra O R := (Algebra.TensorProduct.includeRight : O →ₐ[O₀] R).toRingHom.toAlgebra
    have hsm : Algebra.Smooth O R := by
      have h1 : Algebra.Smooth O (O ⊗[O₀] Y) := inferInstance
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm O₀ O Y).toRingEquiv) fun o => rfl)
    let mR : R →ₐ[O] C := { (Algebra.TensorProduct.map m (AlgHom.id O₀ O) : R →ₐ[O₀] C).toRingHom with
      commutes' := fun o => by
        change Algebra.TensorProduct.map m (AlgHom.id O₀ O) ((1 : Y) ⊗ₜ[O₀] o) = (1 : C₀) ⊗ₜ o
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] }
    refine ⟨R, inferInstance, inferInstance, hsm, mR, flat_tensorProduct_map m hmf, fun w hw => ?_⟩
    have h1 : ∀ p ∈ T w, ∃ y : Y, m y = p.1 := fun p hp =>
      hmW _ (Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_image_of_mem _ hp⟩)
    choose! y hy using h1
    refine ⟨∑ p ∈ T w, y p ⊗ₜ p.2, ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (hT w).symm
    change Algebra.TensorProduct.map m (AlgHom.id O₀ O) (y p ⊗ₜ[O₀] p.2) = p.1 ⊗ₜ p.2
    rw [Algebra.TensorProduct.map_tmul, hy p hp, AlgHom.id_apply]
  have hdomC : IsDomain C := hUC.isDomain
  have hicC : IsIntegrallyClosed C := hUC.isIntegrallyClosed
  -- the closed point
  have hm : maximalIdeal O ≤ (maximalIdeal C).comap (algebraMap O C) := by
    let P : Ideal O := (maximalIdeal C).comap (algebraMap O C)
    have hP : P.IsPrime := Ideal.comap_isPrime _ _
    have h1 : P.comap (algebraMap O₀ O) = maximalIdeal O₀ := by
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq O₀ O C, IsScalarTower.algebraMap_eq O₀ C₀ C, ← Ideal.comap_comap]
      rw [eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := C₀) (maximalIdeal C))]
      exact ((local_hom_TFAE (algebraMap O₀ C₀)).out 1 5).1 ‹_›
    have h2 : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (by rw [h1]; infer_instance)
    exact (eq_maximalIdeal h2).ge
  have hOC : Function.Injective (algebraMap O C) := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    by_contra ho0
    have hfl : Module.Flat O (O ⊗[O₀] C₀) := inferInstance
    have h1 : algebraMap O (O ⊗[O₀] C₀) o = 0 := (Algebra.TensorProduct.comm O₀ O C₀).injective (by
      rw [map_zero]
      exact ho)
    have hnt : Nontrivial (O ⊗[O₀] C₀) := (Algebra.TensorProduct.comm O₀ O C₀).toRingEquiv.surjective.nontrivial
    have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := O ⊗[O₀] C₀) (mem_nonZeroDivisors_of_ne_zero ho0)).right_eq_zero_of_smul (x := 1)
      (by rw [Algebra.smul_def, mul_one, h1])
    exact one_ne_zero h2
  -- the generic fibre
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors O)
  have hM : M ≤ nonZeroDivisors C := by
    rintro _ ⟨o, ho, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero ho (hOC (h.trans (map_zero _).symm))
  have hdomS : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have hicS : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization (S := S) M hM
  refine subsingleton_proLQuotient_of_forall_section (S := S) L (FractionRing S) (fun Ω _ _ _ _ _ _ _ hLG => ?_) Ω' z
  have hcard : Nat.card Gal(Ω/FractionRing S) ≠ 0 := Nat.card_pos.ne'
  have hunit : IsUnit (Nat.card Gal(Ω/FractionRing S) : O) := isUnit_natCast_of_forall_prime hcard fun p hp hd => by
    have h1 := (hL p (hLG.2 p hp hd)).map (algebraMap O₀ O)
    rwa [map_natCast] at h1
  exact exists_section_of_isUnionSmooth K hm hOC hUC S hunit

end SGA.SGA1.ExposeXIII
