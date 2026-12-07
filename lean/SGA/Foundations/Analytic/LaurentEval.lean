/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CechLaurentDefs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Laurent polynomials are determined by their values on the torus

The evaluation `AnalyticGeometry.laurentEval σ` of Laurent polynomials in the variables `xᵢ`,
`i ∈ σ`, on the torus `(ℂ*)^σ` is injective (`AnalyticGeometry.laurentEval_injective`): the
monomials `z ↦ ∏ᵢ zᵢ^{μᵢ}` are pairwise distinct characters of the group `(ℂˣ)^σ`, hence linearly
independent (Dedekind, `linearIndependent_monoidHom`).
-/

noncomputable section

namespace AnalyticGeometry

variable {σ : Type} [Fintype σ]

/-- The Laurent monomial `u ↦ ∏ᵢ uᵢ^{μᵢ}` as a character of `(ℂˣ)^σ`. -/
def laurentCharacter (μ : σ → ℤ) : (σ → ℂˣ) →* ℂ where
  toFun u := ∏ i, ((u i ^ μ i : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' u v := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [mul_zpow]

lemma laurentCharacter_apply (μ : σ → ℤ) (u : σ → ℂˣ) :
    laurentCharacter μ u = ∏ i, ((u i : ℂ) ^ μ i) := by
  simp [laurentCharacter, Units.val_zpow_eq_zpow_val]

lemma laurentCharacter_injective :
    Function.Injective (laurentCharacter (σ := σ)) := by
  classical
  intro μ ν h
  funext i
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have key := DFunLike.congr_fun h (Pi.mulSingle i (Units.mk0 2 h2))
  rw [laurentCharacter_apply, laurentCharacter_apply] at key
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.mulSingle_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.mulSingle_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ i) h)] at key
  simp only [Pi.mulSingle_eq_same, Units.val_mk0] at key
  have hn := congrArg norm key
  rw [norm_zpow, norm_zpow, Complex.norm_two] at hn
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hn

/-- The point `(uᵢ)ᵢ` of the torus attached to a family of units. -/
def unitsToTorus (u : σ → ℂˣ) : coordTorus σ := ⟨fun i ↦ (u i : ℂ), fun i ↦ (u i).ne_zero⟩

lemma laurentEval_unitsToTorus (ℓ : AlgebraicGeometry.projectiveSpace.Laurent σ ℂ) (u : σ → ℂˣ) :
    laurentEval σ ℓ (unitsToTorus u) =
      ∑ μ ∈ ℓ.coeff.support, ℓ.coeff μ * laurentCharacter μ u := by
  rw [laurentEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply,
    Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, laurentCharacter_apply]
  rfl

/-- A Laurent polynomial vanishing on the torus `(ℂ*)^σ` is zero. -/
theorem laurentEval_injective : Function.Injective (laurentEval σ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro ℓ hℓ
  have hli : LinearIndependent ℂ (fun μ : σ → ℤ ↦ (laurentCharacter μ : (σ → ℂˣ) → ℂ)) :=
    (linearIndependent_monoidHom (σ → ℂˣ) ℂ).comp _ laurentCharacter_injective
  have hsum : ∑ μ ∈ ℓ.coeff.support, ℓ.coeff μ • (laurentCharacter μ : (σ → ℂˣ) → ℂ) = 0 := by
    funext u
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← laurentEval_unitsToTorus, hℓ]
    rfl
  ext μ
  by_cases hμ : μ ∈ ℓ.coeff.support
  · exact linearIndependent_iff'.mp hli ℓ.coeff.support ℓ.coeff hsum μ hμ
  · exact Finsupp.notMem_support_iff.mp hμ

end AnalyticGeometry
