/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import SGA.Foundations.CommAlg.NormalFiniteType

/-!
# Models of étale algebras over a polynomial ring

Let `R` be an étale algebra over the polynomial ring `O[t, x₁, …, xₙ]`. It comes from a smooth algebra `R₀` over a finitely generated subring `A₀` of `O`,
and `t` comes from an element `t₀` of `R₀` such that `R₀/t₀` is smooth over `A₀` (`exists_model_of_etale_mvPolynomial`).
-/

universe u

open scoped TensorProduct

namespace MvPolynomial

variable {σ : Type*}

/-- The quotient of `A[t, x]` by `t` is `A[x]`. -/
noncomputable def quotientSpanXNoneEquiv (A : Type*) [CommRing A] :
    (MvPolynomial (Option σ) A ⧸ Ideal.span {(X none : MvPolynomial (Option σ) A)}) ≃ₐ[A] MvPolynomial σ A :=
  let e := optionEquivLeft A σ
  (Ideal.quotientEquivAlg _ (Ideal.span {(Polynomial.X - Polynomial.C (0 : MvPolynomial σ A))}) e (by
    rw [Ideal.map_span, Set.image_singleton, map_zero, sub_zero]
    congr 2
    exact (optionEquivLeft_X_none A σ).symm)).trans
    ((Polynomial.quotientSpanXSubCAlgEquiv (0 : MvPolynomial σ A)).restrictScalars A)

end MvPolynomial

/-- Let `R` be étale over `A[t, x]`. Then `R/t` is smooth over `A`. -/
theorem Algebra.smooth_quotient_span_X_none {σ : Type*} [Finite σ] (A R : Type*) [CommRing A] [CommRing R] [Algebra A R]
    [Algebra (MvPolynomial (Option σ) A) R] [IsScalarTower A (MvPolynomial (Option σ) A) R] [Algebra.Etale (MvPolynomial (Option σ) A) R] :
    Algebra.Smooth A (R ⧸ Ideal.span {algebraMap (MvPolynomial (Option σ) A) R (MvPolynomial.X none)}) := by
  let P := MvPolynomial (Option σ) A
  let I : Ideal P := Ideal.span {MvPolynomial.X none}
  have h0 : Algebra.Smooth A (MvPolynomial σ A) := { }
  have h1 : Algebra.Smooth A (P ⧸ I) := Algebra.Smooth.of_equiv (MvPolynomial.quotientSpanXNoneEquiv A).symm
  have h2 : Algebra.Smooth (P ⧸ I) ((P ⧸ I) ⊗[P] R) := inferInstance
  have h3 : Algebra.Smooth A ((P ⧸ I) ⊗[P] R) := Algebra.Smooth.comp A (P ⧸ I) _
  have e : (R ⧸ I.map (algebraMap P R)) ≃ₐ[R] R ⊗[P] (P ⧸ I) := Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I
  have e' : (P ⧸ I) ⊗[P] R ≃ₐ[A] (R ⧸ I.map (algebraMap P R)) :=
    ((Algebra.TensorProduct.comm P (P ⧸ I) R).restrictScalars A).trans ((e.symm.restrictScalars P).restrictScalars A)
  have e'' : (R ⧸ I.map (algebraMap P R)) ≃ₐ[A] (R ⧸ Ideal.span {algebraMap P R (MvPolynomial.X none)}) :=
    Ideal.quotientEquivAlgOfEq A (by rw [Ideal.map_span, Set.image_singleton])
  exact Algebra.Smooth.of_equiv (e'.trans e'')

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Let `R` be étale over `O[t, x]`. There are a finitely generated subring `A₀` of `O`, a smooth `A₀`-algebra `R₀` and `t₀ ∈ R₀` such that `R₀/t₀` is smooth
over `A₀`, and an isomorphism from `O ⊗ R₀` to `R` which maps `t₀` to `t`. -/
theorem exists_model_of_etale_mvPolynomial {σ : Type} [Finite σ] (O R : Type u) [CommRing O] [CommRing R] [Algebra O R]
    [Algebra (MvPolynomial (Option σ) O) R] [IsScalarTower O (MvPolynomial (Option σ) O) R] [Algebra.Etale (MvPolynomial (Option σ) O) R] :
    ∃ (A₀ : Subalgebra ℤ O) (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra A₀ R₀) (t₀ : R₀) (e : O ⊗[A₀] R₀ ≃ₐ[O] R), A₀.FG ∧
      Algebra.Smooth A₀ R₀ ∧ Algebra.Smooth A₀ (R₀ ⧸ Ideal.span {t₀}) ∧
      e (1 ⊗ₜ t₀) = algebraMap (MvPolynomial (Option σ) O) R (MvPolynomial.X none) := by
  classical
  let P := MvPolynomial (Option σ) O
  obtain ⟨P₀, R₁, _, _, ⟨s, hs⟩, _, ⟨e₁⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ P R
  let W : Finset O := s.biUnion fun p => p.coeffs
  let A₀ : Subalgebra ℤ O := Algebra.adjoin ℤ (W : Set O)
  have hA₀ : A₀.FG := ⟨W, rfl⟩
  let PA := MvPolynomial (Option σ) A₀
  -- `P₀` is contained in the polynomials with coefficients in `A₀`
  let μ : PA →ₐ[ℤ] P := MvPolynomial.mapAlgHom A₀.val
  have hμ : Function.Injective μ := MvPolynomial.map_injective _ Subtype.val_injective
  have hP₀ : P₀ ≤ μ.range := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro p hp
    have h1 : (p.coeffs : Set O) ⊆ Set.range A₀.val.toRingHom := by
      intro x hx
      exact ⟨⟨x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p, hp, hx⟩))⟩, rfl⟩
    obtain ⟨p', hp'⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.2 h1
    exact ⟨p', hp'⟩
  let φ : P₀ →ₐ[ℤ] PA := ((AlgEquiv.ofInjective μ hμ).symm : μ.range →ₐ[ℤ] PA).comp (Subalgebra.inclusion hP₀)
  have hφ : ∀ p : P₀, μ (φ p) = p := fun p =>
    congrArg Subtype.val ((AlgEquiv.ofInjective μ hμ).apply_symm_apply (Subalgebra.inclusion hP₀ p))
  let : Algebra P₀ PA := φ.toRingHom.toAlgebra
  have htower : IsScalarTower P₀ PA P := .of_algebraMap_eq fun p => (hφ p).symm
  have hcomm : SMulCommClass P₀ A₀ PA := ⟨fun x y z => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩
  let R₀ := PA ⊗[P₀] R₁
  have hR₀ : Algebra.Etale PA R₀ := inferInstance
  have hPA : Algebra.Smooth A₀ PA := { }
  have hsm : Algebra.Smooth A₀ R₀ := Algebra.Smooth.comp A₀ PA R₀
  let t₀ : R₀ := algebraMap PA R₀ (MvPolynomial.X none)
  let e₂ : P ⊗[PA] R₀ ≃ₐ[O] O ⊗[A₀] R₀ := Algebra.IsPushout.cancelBaseChangeAlg A₀ O PA P R₀
  let e₃ : P ⊗[PA] R₀ ≃ₐ[P] P ⊗[P₀] R₁ := Algebra.TensorProduct.cancelBaseChange P₀ PA P P R₁
  let e : O ⊗[A₀] R₀ ≃ₐ[O] R := e₂.symm.trans ((e₃.trans e₁.symm).restrictScalars O)
  refine ⟨A₀, R₀, inferInstance, inferInstance, t₀, e, hA₀, hsm, Algebra.smooth_quotient_span_X_none A₀ R₀, ?_⟩
  have h1 : e₂.symm (1 ⊗ₜ t₀) = 1 ⊗ₜ t₀ := by
    rw [Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul, map_one]
  have h2 : e₃ ((1 : P) ⊗ₜ[PA] t₀) = algebraMap P (P ⊗[P₀] R₁) (MvPolynomial.X none) := by
    have h3 : t₀ = (MvPolynomial.X none : PA) ⊗ₜ[P₀] (1 : R₁) := rfl
    rw [h3, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    change (MvPolynomial.map (algebraMap A₀ O) (MvPolynomial.X none)) ⊗ₜ[P₀] (1 : R₁) = _
    rw [MvPolynomial.map_X]
    rfl
  change e₁.symm (e₃ (e₂.symm (1 ⊗ₜ t₀))) = _
  rw [h1, h2, AlgEquiv.commutes]

section Level

variable {A₀ A O : Type u} [CommRing A₀] [CommRing A] [CommRing O] [Algebra A₀ A] [Algebra A₀ O] [Algebra A O] [IsScalarTower A₀ A O]
  (R₀ : Type u) [CommRing R₀] [Algebra A₀ R₀] (t₀ : R₀)

/-- The kernel of the map from `A ⊗ R₀` to `A ⊗ (R₀/t₀)` is generated by `t₀`. -/
theorem ker_map_mk_span (A : Type u) [CommRing A] [Algebra A₀ A] :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A₀ A) (Ideal.Quotient.mkₐ A₀ (Ideal.span {t₀}))) =
      Ideal.span {(1 : A) ⊗ₜ[A₀] t₀} := by
  rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective A₀ _)]
  have h1 : RingHom.ker (Ideal.Quotient.mkₐ A₀ (Ideal.span {t₀})) = Ideal.span {t₀} := Ideal.Quotient.mkₐ_ker A₀ _
  rw [h1, Ideal.map_span, Set.image_singleton]
  rfl

/-- If `R₀/t₀` is smooth over `A₀`, then `(A ⊗ R₀)/t₀` is smooth over `A`. -/
theorem smooth_quotient_span_tmul [Algebra.Smooth A₀ (R₀ ⧸ Ideal.span {t₀})] :
    Algebra.Smooth A ((A ⊗[A₀] R₀) ⧸ Ideal.span {(1 : A) ⊗ₜ[A₀] t₀}) := by
  let p : A ⊗[A₀] R₀ →ₐ[A] A ⊗[A₀] (R₀ ⧸ Ideal.span {t₀}) := Algebra.TensorProduct.map (AlgHom.id A A) (Ideal.Quotient.mkₐ A₀ (Ideal.span {t₀}))
  let p' : A ⊗[A₀] R₀ →ₐ[A₀] A ⊗[A₀] (R₀ ⧸ Ideal.span {t₀}) :=
    Algebra.TensorProduct.map (AlgHom.id A₀ A) (Ideal.Quotient.mkₐ A₀ (Ideal.span {t₀}))
  have hpp : ∀ x, p x = p' x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a r => rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hp : Function.Surjective p := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a r =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨a ⊗ₜ r, Algebra.TensorProduct.map_tmul _ _ _ _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
  have hker : RingHom.ker p = Ideal.span {(1 : A) ⊗ₜ[A₀] t₀} := by
    rw [← ker_map_mk_span R₀ t₀ A]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, hpp]
  have e : ((A ⊗[A₀] R₀) ⧸ Ideal.span {(1 : A) ⊗ₜ[A₀] t₀}) ≃ₐ[A] A ⊗[A₀] (R₀ ⧸ Ideal.span {t₀}) :=
    (Ideal.quotientEquivAlgOfEq A hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hp)
  exact Algebra.Smooth.of_equiv e.symm

variable (A₀ A O) in
/-- The map from `A ⊗ R₀` to `O ⊗ R₀`. -/
noncomputable abbrev levelMap : A ⊗[A₀] R₀ →ₐ[A] O ⊗[A₀] R₀ := Algebra.TensorProduct.map (Algebra.ofId A O) (AlgHom.id A₀ R₀)

theorem levelMap_injective [Module.Flat A₀ R₀] (h : Function.Injective (algebraMap A O)) : Function.Injective (levelMap A₀ A O R₀) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := R₀) (IsScalarTower.toAlgHom A₀ A O).toLinearMap h

/-- An element of `A ⊗ R₀` is a multiple of `t₀` as soon as it is one in `O ⊗ R₀`. -/
theorem mem_span_of_levelMap_mem [Module.Flat A₀ (R₀ ⧸ Ideal.span {t₀})] (h : Function.Injective (algebraMap A O)) {x : A ⊗[A₀] R₀}
    (hx : levelMap A₀ A O R₀ x ∈ Ideal.span {(1 : O) ⊗ₜ[A₀] t₀}) : x ∈ Ideal.span {(1 : A) ⊗ₜ[A₀] t₀} := by
  rw [← ker_map_mk_span R₀ t₀ O, RingHom.mem_ker] at hx
  rw [← ker_map_mk_span R₀ t₀ A, RingHom.mem_ker]
  refine levelMap_injective (A := A) (O := O) (R₀ ⧸ Ideal.span {t₀}) h ?_
  rw [map_zero]
  refine Eq.trans ?_ hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a r => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Level

/-- Every finite subset of a normal domain `O` lies in a normal subring of finite type over `ℤ`, all of whose elements are integral over the subring generated
by the subset. -/
theorem exists_subalgebra_isIntegrallyClosed_of_isIntegrallyClosed {O : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] (s : Finset O) :
    ∃ A : Subalgebra ℤ O, A.FG ∧ (↑s : Set O) ⊆ A ∧ IsIntegrallyClosed A ∧ ∀ x ∈ A, IsIntegral (Algebra.adjoin ℤ (↑s : Set O)) x := by
  classical
  let i : O →ₐ[ℤ] K := (algebraMap O K).toIntAlgHom
  have hi : Function.Injective i := IsFractionRing.injective O K
  obtain ⟨B, hB, hsB, hBic, hBint⟩ := exists_subalgebra_isIntegrallyClosed (s.image i)
  let D₁ := Algebra.adjoin ℤ (↑s : Set O)
  -- an element integral over the subring generated by the image of `s`
  have hint : ∀ x ∈ B, ∃ y : O, i y = x ∧ IsIntegral D₁ y := by
    intro x hx
    have h1 : Algebra.adjoin ℤ (↑(s.image i) : Set K) = D₁.map i := by
      rw [Finset.coe_image, ← AlgHom.map_adjoin]
    have h2 : IsIntegral D₁ x := by
      obtain ⟨p, hp, hpx⟩ := hBint x hx
      let e : D₁ ≃ₐ[ℤ] D₁.map i := D₁.equivMapOfInjective i hi
      let e' : Algebra.adjoin ℤ (↑(s.image i) : Set K) →+* D₁ :=
        (e.symm : D₁.map i →+* D₁).comp (Subalgebra.inclusion h1.le : _ →ₐ[ℤ] _).toRingHom
      have he' : ∀ z, algebraMap D₁ K (e' z) = z := fun z => by
        have h3 := e.apply_symm_apply (Subalgebra.inclusion h1.le z)
        exact congrArg Subtype.val h3
      refine ⟨p.map e', hp.map e', ?_⟩
      rw [Polynomial.eval₂_map]
      have h3 : (algebraMap D₁ K).comp e' = algebraMap (Algebra.adjoin ℤ (↑(s.image i) : Set K)) K := RingHom.ext he'
      rw [h3]
      exact hpx
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h2.tower_top (A := O))
    exact ⟨y, hy, (isIntegral_algHom_iff (IsScalarTower.toAlgHom D₁ O K) hi).1 (by
      change IsIntegral D₁ (algebraMap O K y)
      rwa [hy])⟩
  let A : Subalgebra ℤ O := B.comap i
  have hmap : A.map i = B := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hy
    · obtain ⟨y, hy, -⟩ := hint x hx
      exact ⟨y, show i y ∈ B from hy ▸ hx, hy⟩
  have e : A ≃ₐ[ℤ] B := (A.equivMapOfInjective i hi).trans (Subalgebra.equivOfEq _ _ hmap)
  refine ⟨A, ?_, fun x hx => ?_, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv, fun x hx => ?_⟩
  · have : Algebra.FiniteType ℤ B := (Subalgebra.fg_iff_finiteType B).1 hB
    exact (Subalgebra.fg_iff_finiteType A).2 (this.equiv e.symm)
  · exact hsB (Finset.mem_coe.2 (Finset.mem_image_of_mem i hx))
  · obtain ⟨y, hy, hy'⟩ := hint (i x) hx
    rwa [← hi hy]
