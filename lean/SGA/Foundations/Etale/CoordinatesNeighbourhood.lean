/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.RingHom.Etale

/-!
# Étale coordinates on a neighbourhood

Let `B` be a finitely presented `R`-algebra, `q` a prime of `B` and `R'` a localization of `R` which
maps to `B_q`. If elements `tᵢ ∈ B` and `h_k ∈ B_q` make `B_q` formally étale over `R'[tᵢ, u_k]`,
there are an open neighbourhood `Spec B₂` of `q` in `Spec B` and an étale map `R[tᵢ, u_k] → B₂` with
`tᵢ ↦ tᵢ` (`Algebra.exists_etale_mvPolynomial_of_formallyEtale_atPrime`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Algebra

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Étale coordinates at a point extend to a neighbourhood. -/
theorem exists_etale_mvPolynomial_of_formallyEtale_atPrime {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.FinitePresentation R B] (q : Ideal B) [q.IsPrime] (L : Type u)
    [CommRing L] [Algebra B L] [IsLocalization.AtPrime L q] [Algebra R L] [IsScalarTower R B L]
    (M : Submonoid R) (R' : Type u) [CommRing R'] [Algebra R R'] [IsLocalization M R']
    [Algebra R' L] [IsScalarTower R R' L] {I κ : Type} [Finite I] [Finite κ] (t : I → B) (h : κ → L)
    (hFE : (MvPolynomial.aeval (R := R')
      (Sum.elim (fun i ↦ algebraMap B L (t i)) h)).toRingHom.FormallyEtale) :
    ∃ (B₂ : Type u) (_ : CommRing B₂) (_ : Algebra B B₂) (θ : MvPolynomial (I ⊕ κ) R →+* B₂),
      θ.Etale ∧ IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B₂))) ∧
      (∃ P : PrimeSpectrum B₂, P.asIdeal.comap (algebraMap B B₂) = q) ∧
      (∀ r, θ (MvPolynomial.C r) = algebraMap B B₂ (algebraMap R B r)) ∧
      ∀ i, θ (MvPolynomial.X (Sum.inl i)) = algebraMap B B₂ (t i) := by
  classical
  have hL : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L q
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl h
  choose c hc using hb
  -- the first localization, on which the `h_k` are defined
  let B₁ := Localization.Away (b : B)
  have hbL : IsUnit (algebraMap B L b) := IsLocalization.map_units L b
  let _ : Algebra B₁ L := (IsLocalization.Away.lift (S := B₁) (b : B) hbL).toAlgebra
  have : IsScalarTower B B₁ L :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq (S := B₁) (b : B) hbL x).symm
  have : IsScalarTower R B₁ L := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R B L, IsScalarTower.algebraMap_apply B B₁ L,
      ← IsScalarTower.algebraMap_apply R B B₁]
  let q₁ : Ideal B₁ := (IsLocalRing.maximalIdeal L).comap (algebraMap B₁ L)
  have hq₁ : q₁.comap (algebraMap B B₁) = q := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact IsLocalization.AtPrime.comap_maximalIdeal L q
  -- `L` is the localization of `B₁` at `q₁`
  obtain ⟨eL, heL⟩ : ∃ e : L ≃+* Localization.AtPrime q₁,
      ∀ x, e (algebraMap B₁ L x) = algebraMap B₁ _ x := by
    have h₀ : IsLocalization.AtPrime (Localization.AtPrime q₁) (q₁.comap (algebraMap B B₁)) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.powers (b : B)) _ q₁
    have h₁ : IsLocalization.AtPrime (Localization.AtPrime q₁) q := by
      convert h₀
      exact hq₁.symm
    let e : L ≃ₐ[B] Localization.AtPrime q₁ := IsLocalization.algEquiv q.primeCompl _ _
    refine ⟨e.toRingEquiv, fun x ↦ ?_⟩
    have h₂ : e.toRingEquiv.toRingHom.comp (algebraMap B₁ L) =
        algebraMap B₁ (Localization.AtPrime q₁) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (b : B)) (RingHom.ext fun y ↦ ?_)
      change e (algebraMap B₁ L (algebraMap B B₁ y)) = algebraMap B₁ _ (algebraMap B B₁ y)
      rw [← IsScalarTower.algebraMap_apply B B₁ L, e.commutes,
        IsScalarTower.algebraMap_apply B B₁ (Localization.AtPrime q₁)]
    exact congr($h₂ x)
  let h₁ (k : κ) : B₁ := IsLocalization.mk' B₁ (c k) (⟨b, 1, pow_one _⟩ : Submonoid.powers (b : B))
  have hh₁ (k : κ) : algebraMap B₁ L (h₁ k) = h k := by
    apply hbL.mul_left_cancel
    rw [IsScalarTower.algebraMap_apply B B₁ L, ← map_mul]
    have e₁ : algebraMap B B₁ (b : B) * h₁ k = algebraMap B B₁ (c k) := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec B₁ (c k) (⟨b, 1, pow_one _⟩ : Submonoid.powers (b : B))
    rw [e₁, ← IsScalarTower.algebraMap_apply B B₁ L, hc, ← IsScalarTower.algebraMap_apply B B₁ L,
      ← Algebra.smul_def]
  -- the coordinates on `B₁`
  let P := MvPolynomial (I ⊕ κ) R
  let P' := MvPolynomial (I ⊕ κ) R'
  let θ₁ : P →ₐ[R] B₁ := MvPolynomial.aeval (Sum.elim (fun i ↦ algebraMap B B₁ (t i)) h₁)
  let _ : Algebra P B₁ := θ₁.toRingHom.toAlgebra
  have : IsScalarTower R P B₁ := .of_algebraMap_eq fun x ↦ (θ₁.commutes x).symm
  have : Algebra.FinitePresentation B B₁ := IsLocalization.Away.finitePresentation (b : B)
  have : Algebra.FinitePresentation R B₁ := .trans R B B₁
  have hfp : Algebra.FinitePresentation P B₁ :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R P B₁
  -- `B₁` is étale over `P` at `q₁`
  let θ' : P' →ₐ[R'] L := MvPolynomial.aeval (Sum.elim (fun i ↦ algebraMap B L (t i)) h)
  let _ : Algebra P' L := θ'.toRingHom.toAlgebra
  have hP'L : Algebra.FormallyEtale P' L := hFE
  let _ : Algebra P L := ((algebraMap B₁ L).comp θ₁.toRingHom).toAlgebra
  have : IsScalarTower P B₁ L := .of_algebraMap_eq fun _ ↦ rfl
  have hPP' : Algebra.FormallyEtale P P' :=
    .of_isLocalization (M.map (MvPolynomial.C : R →+* P))
  have : IsScalarTower P P' L := by
    refine .of_algebraMap_eq fun x ↦ ?_
    have : ((algebraMap B₁ L).comp θ₁.toRingHom) =
        (θ'.toRingHom).comp (algebraMap P P') := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun v ↦ ?_
      · change algebraMap B₁ L (θ₁ (MvPolynomial.C r)) = θ' (algebraMap P P' (MvPolynomial.C r))
        rw [MvPolynomial.algebraMap_def, MvPolynomial.map_C]
        erw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      · change algebraMap B₁ L (θ₁ (MvPolynomial.X v)) = θ' (algebraMap P P' (MvPolynomial.X v))
        rw [MvPolynomial.algebraMap_def, MvPolynomial.map_X, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X]
        rcases v with i | k
        · exact (IsScalarTower.algebraMap_apply B B₁ L (t i)).symm
        · exact hh₁ k
    exact congr($this x)
  have hPL : Algebra.FormallyEtale P L := .comp P P' L
  have hat : Algebra.IsEtaleAt P q₁ := by
    let e : L ≃ₐ[P] Localization.AtPrime q₁ :=
      AlgEquiv.ofRingEquiv (f := eL) fun x ↦ (heL (θ₁ x)).trans
        (IsScalarTower.algebraMap_apply P B₁ (Localization.AtPrime q₁) x).symm
    exact Algebra.FormallyEtale.of_equiv e
  -- it is étale on a neighbourhood
  obtain ⟨f, hf, hfq⟩ : ∃ f : B₁, f ∉ q₁ ∧ Algebra.Etale P (Localization.Away f) := by
    let x : PrimeSpectrum B₁ := ⟨q₁, inferInstance⟩
    have hx : x ∈ Algebra.etaleLocus P B₁ := hat
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfs⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx Algebra.isOpen_etaleLocus
    exact ⟨f, hxf, Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hfs⟩
  let B₂ := Localization.Away f
  let _ : Algebra B B₂ := ((algebraMap B₁ B₂).comp (algebraMap B B₁)).toAlgebra
  refine ⟨B₂, inferInstance, inferInstance, (algebraMap B₁ B₂).comp θ₁.toRingHom, ?_, ?_, ?_,
    fun r ↦ ?_, fun i ↦ ?_⟩
  · have : IsScalarTower P B₁ B₂ := inferInstance
    have h₂ : (algebraMap B₁ B₂).comp θ₁.toRingHom = algebraMap P B₂ :=
      (IsScalarTower.algebraMap_eq P B₁ B₂).symm
    rw [h₂]
    exact RingHom.etale_algebraMap.mpr hfq
  · have h₂ : Spec.map (CommRingCat.ofHom (algebraMap B B₂)) =
        Spec.map (CommRingCat.ofHom (algebraMap B₁ B₂)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap B B₁)) := by
      rw [← Spec.map_comp]
      rfl
    rw [h₂]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B₂))) :=
      IsOpenImmersion.of_isLocalization f
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B₁))) :=
      IsOpenImmersion.of_isLocalization (b : B)
    infer_instance
  · have hdisj : Disjoint ((Submonoid.powers f : Submonoid B₁) : Set B₁) (q₁ : Set B₁) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hn
      exact hf ((inferInstance : q₁.IsPrime).mem_of_pow_mem _ hn)
    refine ⟨⟨q₁.map (algebraMap B₁ B₂),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) B₂ q₁ inferInstance hdisj⟩, ?_⟩
    change Ideal.comap ((algebraMap B₁ B₂).comp (algebraMap B B₁)) _ = q
    rw [← Ideal.comap_comap]
    exact (congrArg (Ideal.comap (algebraMap B B₁)) (IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers f) B₂ inferInstance hdisj)).trans hq₁
  · change algebraMap B₁ B₂ (θ₁ (MvPolynomial.C r)) = algebraMap B₁ B₂ (algebraMap B B₁ _)
    exact congrArg (algebraMap B₁ B₂) ((MvPolynomial.aeval_C _ _).trans
      (IsScalarTower.algebraMap_apply R B B₁ r))
  · change algebraMap B₁ B₂ (θ₁ (MvPolynomial.X _)) = algebraMap B₁ B₂ (algebraMap B B₁ _)
    rw [MvPolynomial.aeval_X]
    rfl

end Algebra
