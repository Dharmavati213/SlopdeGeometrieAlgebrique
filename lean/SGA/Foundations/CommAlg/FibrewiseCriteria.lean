/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Free


/-!
# Fibrewise criteria for endomorphisms

Over a commutative ring `A`, two properties of an endomorphism can be checked on the fibres
`k(p) ⊗ -` at the points `p` of `Spec A`:

* `Matrix.isNilpotent_of_forall_residueField`: a square matrix which is nilpotent in every
  residue field is nilpotent;
* `bijective_of_forall_surjective_residueField`: an endomorphism of a finite module which is
  surjective on every fibre is bijective;
* `isNilpotent_of_forall_residueField`: an endomorphism of a finite projective module which is
  nilpotent on every fibre is nilpotent.

These are the two steps of SGA 3 XIV 2.6 (a Cartan subalgebra through a regular section is the
nilspace of the section).
-/

open Polynomial TensorProduct

namespace SGA.Foundations

variable {A : Type*} [CommRing A] {n : Type*} [Fintype n] [DecidableEq n]

/-- A square matrix over a commutative ring is nilpotent if it is nilpotent in every residue
field. (`charpoly M - Xⁿ` is zero modulo every prime, so its coefficients are nilpotent; by
Cayley–Hamilton `Mⁿ` is the image of this polynomial.) -/
theorem Matrix.isNilpotent_of_forall_residueField (M : Matrix n n A)
    (h : ∀ p : PrimeSpectrum A, IsNilpotent (M.map (algebraMap A p.asIdeal.ResidueField))) :
    IsNilpotent M := by
  let Q : A[X] := M.charpoly - X ^ Fintype.card n
  have hQ : IsNilpotent Q := by
    rw [Polynomial.isNilpotent_iff]
    intro i
    rw [nilpotent_iff_mem_prime]
    intro J hJ
    let p : PrimeSpectrum A := ⟨J, hJ⟩
    have h1 : IsNilpotent (Q.map (algebraMap A p.asIdeal.ResidueField)) := by
      simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ← Matrix.charpoly_map]
      exact Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (h p)
    have h2 : Q.map (algebraMap A p.asIdeal.ResidueField) = 0 := h1.eq_zero
    have h3 : algebraMap A p.asIdeal.ResidueField (Q.coeff i) = 0 := by
      rw [← Polynomial.coeff_map, h2, Polynomial.coeff_zero]
    rw [← Ideal.ker_algebraMap_residueField J]
    exact h3
  have hM : aeval M Q = - M ^ Fintype.card n := by
    simp only [Q, map_sub, Matrix.aeval_self_charpoly, map_pow, aeval_X, zero_sub]
  have := hQ.map (aeval M)
  rw [hM, isNilpotent_neg_iff] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨Fintype.card n * k, by rw [pow_mul, hk]⟩

/-- An endomorphism of a finite module which is surjective on every fibre `k(p) ⊗ M` is bijective.
(Its cokernel has empty support, so it is onto; a surjective endomorphism of a finite module is
bijective.) -/
theorem bijective_of_forall_surjective_residueField {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (f : Module.End A M)
    (h : ∀ p : PrimeSpectrum A,
      Function.Surjective (f.lTensor (M := p.asIdeal.ResidueField))) :
    Function.Bijective f := by
  let Q := M ⧸ LinearMap.range f
  have hQ : ∀ p : PrimeSpectrum A, p ∉ Module.support A Q := by
    intro p hp
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    have hex := lTensor_exact p.asIdeal.ResidueField (LinearMap.exact_map_mkQ_range f)
      (Submodule.mkQ_surjective _)
    have hsurj := LinearMap.lTensor_surjective p.asIdeal.ResidueField (Submodule.mkQ_surjective
      (LinearMap.range f))
    obtain ⟨x, hx⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[A] Q)
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨z, rfl⟩ := h p y
    exact hx ((hex _).mpr ⟨z, rfl⟩)
  have hQ0 : Subsingleton Q := by
    rw [← Module.support_eq_empty_iff (R := A), Set.eq_empty_iff_forall_notMem]
    exact hQ
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.Quotient.subsingleton_iff.mp hQ0
  exact OrzechProperty.bijective_of_surjective_endomorphism f hs

/-- An endomorphism of a finite free module `Aⁿ` which is nilpotent in every residue field is
nilpotent. -/
theorem isNilpotent_of_forall_residueField_pi {n : ℕ} (F : Module.End A (Fin n → A))
    (h : ∀ p : PrimeSpectrum A, IsNilpotent (F.baseChange p.asIdeal.ResidueField)) :
    IsNilpotent F := by
  let b := Pi.basisFun A (Fin n)
  rw [← LinearMap.isNilpotent_toMatrix_iff b]
  refine Matrix.isNilpotent_of_forall_residueField _ fun p ↦ ?_
  rw [← LinearMap.toMatrix_baseChange, LinearMap.isNilpotent_toMatrix_iff]
  exact h p

/-- An endomorphism of a finite projective module which is nilpotent in every residue field is
nilpotent. -/
theorem isNilpotent_of_forall_residueField {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] (f : Module.End A M)
    (h : ∀ p : PrimeSpectrum A, IsNilpotent (f.baseChange p.asIdeal.ResidueField)) :
    IsNilpotent f := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  -- `F = s ∘ f ∘ q`, with `q ∘ s = id`
  have hs' : ∀ y, q (s y) = y := fun y ↦ congr($hs y)
  let F : Module.End A (Fin n → A) := s ∘ₗ f ∘ₗ q
  have hpow (k : ℕ) : F ^ (k + 1) = s ∘ₗ (f ^ (k + 1)) ∘ₗ q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      refine LinearMap.ext fun x ↦ ?_
      change s ((f ^ (k + 1)) (q (s (f (q x))))) = s ((f ^ (k + 1)) (f (q x)))
      rw [hs' (f (q x))]
  have hF : IsNilpotent F := by
    refine isNilpotent_of_forall_residueField_pi F fun p ↦ ?_
    obtain ⟨k, hk⟩ := h p
    refine ⟨k + 1, ?_⟩
    have : (F ^ (k + 1)).baseChange p.asIdeal.ResidueField = 0 := by
      rw [hpow, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.baseChange_pow,
        pow_succ, hk, zero_mul, LinearMap.zero_comp, LinearMap.comp_zero]
    rwa [LinearMap.baseChange_pow] at this
  obtain ⟨k, hk⟩ := hF
  refine ⟨k + 1, ?_⟩
  have : f ^ (k + 1) = q ∘ₗ (F ^ (k + 1)) ∘ₗ s := by
    rw [hpow]
    refine LinearMap.ext fun x ↦ ?_
    change _ = q (s ((f ^ (k + 1)) (q (s x))))
    rw [hs', hs']
  rw [this, pow_succ, hk, zero_mul, LinearMap.zero_comp, LinearMap.comp_zero]

end SGA.Foundations
