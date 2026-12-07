/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ProjectiveSpaceTwist
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-!
# Homogeneous holomorphic functions on coordinate cones: definitions

For a finite type `σ`, the sections of `𝒪(d)` over the standard open `D₊(x_I)` of
`ℙ(σ) = Proj ℂ[xᵢ : i ∈ σ]` are the Laurent polynomials of degree `d` with nonnegative exponents
outside `I` (`AlgebraicGeometry.projectiveSpace.monomialSetDeg`). Their analytic counterparts are
the holomorphic functions on the cone `C_I = {z ∈ ℂ^σ | zᵢ ≠ 0 for i ∈ I}` that are homogeneous
of degree `d`. Both are determined by their restrictions to the torus `(ℂ*)^σ`, so we realize
both as additive subgroups of the functions on the torus:

* `AnalyticGeometry.coordTorus σ`, `AnalyticGeometry.coordCone I`;
* `AnalyticGeometry.laurentEval σ`: evaluation of Laurent polynomials on the torus (a ring
  homomorphism);
* `AnalyticGeometry.laurentSections σ d I`: the functions on the torus given by Laurent
  polynomials with monomials in `monomialSetDeg σ d I`;
* `AnalyticGeometry.homogeneousAnalytic σ d I`: the restrictions to the torus of the functions
  analytic on `C_I` and homogeneous of degree `d`.

These are the interface between the Čech computation of Serre's GAGA for `𝒪(d)` on `ℙⁿ`
(SGA 1 XII.4.3) and its geometric input.
-/

noncomputable section

open AlgebraicGeometry

namespace AnalyticGeometry

variable (σ : Type) [Fintype σ]

/-- The torus `(ℂ*)^σ ⊆ ℂ^σ`. -/
def coordTorus : Set (σ → ℂ) := {z | ∀ i, z i ≠ 0}

variable {σ} in
/-- The cone `C_I = {z ∈ ℂ^σ | zᵢ ≠ 0 for i ∈ I}`. -/
def coordCone (I : Finset σ) : Set (σ → ℂ) := {z | ∀ i ∈ I, z i ≠ 0}

omit [Fintype σ] in
variable {σ} in
lemma coordTorus_subset_coordCone (I : Finset σ) : coordTorus σ ⊆ coordCone I :=
  fun _ hz i _ ↦ hz i

/-- The Laurent monomial `z ↦ ∏ᵢ zᵢ^{μᵢ}` on the torus, as a monoid homomorphism in `μ`. -/
def laurentMonomial : Multiplicative (σ → ℤ) →* (coordTorus σ → ℂ) where
  toFun μ z := ∏ i, (z : σ → ℂ) i ^ (Multiplicative.toAdd μ i)
  map_one' := by
    funext z
    simp
  map_mul' μ ν := by
    funext z
    simp only [toAdd_mul, Pi.add_apply, Pi.mul_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (z.2 i) _ _

/-- Evaluation of Laurent polynomials on the torus `(ℂ*)^σ`. -/
def laurentEval : projectiveSpace.Laurent σ ℂ →+* (coordTorus σ → ℂ) :=
  (AddMonoidAlgebra.lift ℂ (coordTorus σ → ℂ) (σ → ℤ) (laurentMonomial σ)).toRingHom

lemma laurentEval_single (μ : σ → ℤ) (a : ℂ) (z : coordTorus σ) :
    laurentEval σ (AddMonoidAlgebra.single μ a) z = a * ∏ i, (z : σ → ℂ) i ^ μ i := by
  simp [laurentEval, laurentMonomial]

variable [DecidableEq σ]

/-- The functions on the torus given by the Laurent polynomials whose monomials `x^μ` have degree
`d` and `μᵢ ≥ 0` for `i ∉ I`: the sections of `𝒪(d)` over `D₊(x_I)`. -/
def laurentSections (d : ℤ) (I : Finset σ) : AddSubgroup (coordTorus σ → ℂ) where
  carrier := {h | ∃ ℓ : projectiveSpace.Laurent σ ℂ,
    (↑ℓ.coeff.support : Set (σ → ℤ)) ⊆ projectiveSpace.monomialSetDeg σ d I ∧ laurentEval σ ℓ = h}
  zero_mem' := ⟨0, by simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨ℓ, hℓ, rfl⟩ ⟨ℓ', hℓ', rfl⟩
    refine ⟨ℓ + ℓ', fun μ hμ ↦ ?_, map_add _ _ _⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h | h
    exacts [hℓ h, hℓ' h]
  neg_mem' := by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact ⟨-ℓ, by simpa using hℓ, map_neg _ _⟩

/-- The restrictions to the torus of the functions analytic on the cone `C_I` and homogeneous of
degree `d`: the sections of `𝒪(d)^an` over `D₊(x_I)^an`. -/
def homogeneousAnalytic (d : ℤ) (I : Finset σ) : AddSubgroup (coordTorus σ → ℂ) where
  carrier := {h | ∃ F : (σ → ℂ) → ℂ, (∀ z ∈ coordCone I, AnalyticAt ℂ F z) ∧
    (∀ c : ℂ, c ≠ 0 → ∀ z ∈ coordCone I, F (c • z) = c ^ d * F z) ∧ ∀ z : coordTorus σ, h z = F z}
  zero_mem' := ⟨0, fun _ _ ↦ analyticAt_const, by simp, fun _ ↦ rfl⟩
  add_mem' := by
    rintro h h' ⟨F, hF, hFd, hFh⟩ ⟨F', hF', hFd', hFh'⟩
    refine ⟨F + F', fun z hz ↦ (hF z hz).add (hF' z hz), fun c hc z hz ↦ ?_, fun z ↦ ?_⟩
    · simp only [Pi.add_apply, hFd c hc z hz, hFd' c hc z hz, mul_add]
    · simp only [Pi.add_apply, hFh, hFh']
  neg_mem' := by
    rintro h ⟨F, hF, hFd, hFh⟩
    refine ⟨-F, fun z hz ↦ (hF z hz).neg, fun c hc z hz ↦ ?_, fun z ↦ ?_⟩
    · simp only [Pi.neg_apply, hFd c hc z hz, mul_neg]
    · simp only [Pi.neg_apply, hFh]

end AnalyticGeometry
