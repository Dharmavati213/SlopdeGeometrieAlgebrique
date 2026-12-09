/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# SGA 3, Exposé VI_A, 2.6.7: a connected torsor `X` with `G⁰ × X ⟶ X × X` not surjective

For `k = ℝ`, `G = {±1}` and the `G`-torsor `X = Spec ℂ` (connected), `G⁰` is trivial and
`G⁰ × X ⟶ X × X` is the diagonal of `Spec ℂ` over `Spec ℝ`. It is not surjective
(`not_surjective_diagonal_complex`): `Spec (ℂ ⊗_ℝ ℂ)` has the two points `ker (a ⊗ b ↦ a b)` and
`ker (a ⊗ b ↦ a b̄)` (`ker_ne_conj`), and `Spec ℂ` has one.
-/

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeVIA

/-- The two `ℝ`-algebra maps `ℂ ⊗_ℝ ℂ → ℂ`, `a ⊗ b ↦ a b` and `a ⊗ b ↦ a b̄`, have different
kernels. -/
lemma ker_ne_conj :
    RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
      (fun _ _ ↦ Commute.all _ _)).toRingHom ≠
    RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
      (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  intro h
  have hmem : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈ RingHom.ker
      (Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
        (fun _ _ ↦ Commute.all _ _)).toRingHom := by
    simp [RingHom.mem_ker]
  rw [h, RingHom.mem_ker] at hmem
  simp [Complex.ext_iff] at hmem


/-- **VI_A 2.6.7**: for `k = ℝ`, `G = {±1}` and the torsor `X = Spec ℂ`, which is connected, the
morphism `G⁰ × X ⟶ X × X` is not surjective. Here `G⁰` is trivial, so this morphism is the
diagonal of `Spec ℂ` over `Spec ℝ`, and `Spec (ℂ ⊗_ℝ ℂ)` has two points. -/
theorem not_surjective_diagonal_complex :
    ¬ Function.Surjective
      (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).base := by
  intro hs
  let φ₁ := (Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
    (fun _ _ ↦ Commute.all _ _)).toRingHom
  let φ₂ := (Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
    (fun _ _ ↦ Commute.all _ _)).toRingHom
  let p₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₁, RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₂, RingHom.ker_isPrime _⟩
  let e := pullbackSpecIso ℝ ℂ ℂ
  obtain ⟨x₁, hx₁⟩ := hs (e.inv p₁)
  obtain ⟨x₂, hx₂⟩ := hs (e.inv p₂)
  have hx : x₁ = x₂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  have h : e.inv p₁ = e.inv p₂ := by rw [← hx₁, ← hx₂, hx]
  have h' : p₁ = p₂ := by
    rw [← Scheme.inv_hom_apply e p₁, ← Scheme.inv_hom_apply e p₂, h]
  exact ker_ne_conj (congrArg PrimeSpectrum.asIdeal h')

end SGA.SGA3.ExposeVIA
