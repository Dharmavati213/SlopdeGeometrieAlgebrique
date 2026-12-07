/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.LocalRingsExcellent
import SGA.SGA1.ExposeXII.AnalyticAffine
import SGA.SGA1.ExposeXII.ClosureComparison

/-!
# Normal points are analytically irreducible

Let `A` be a normal domain of finite type over `ℂ`, embedded in `ℂᴺ` by generators, and `x` a point of
`X(ℂ)`. If `L` and `M` are analytic functions near `x` in `ℂᴺ` and `L M = 0` on `X(ℂ)` near `x`, then
`L = 0` or `M = 0` on `X(ℂ)` near `x` (`Points.eventually_eq_zero_or_of_mul`).

Proof: the local ring of `X^an` at `x` is a domain, because `A` is normal and excellent (XII.2.1 (vi)), and a
function that vanishes near `x` has a nilpotent class there (Rückert's Nullstellensatz).
-/

noncomputable section

open CategoryTheory Topology Filter AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

variable {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℂ)

/-- At a point of the analytic space of a normal domain, a product of two analytic functions which vanishes
near the point has a factor which vanishes near the point. -/
theorem eventually_eq_zero_or_of_mul [IsDomain (PresentedAlgebra g)]
    [IsIntegrallyClosed (PresentedAlgebra g)] (x : (polynomialModel g).zeroSet)
    {L M : (Fin n → ℂ) → ℂ} (hL : AnalyticAt ℂ L x) (hM : AnalyticAt ℂ M x)
    (h : ∀ᶠ y in 𝓝 x, L (y : (polynomialModel g).zeroSet) * M (y : (polynomialModel g).zeroSet) = 0) :
    (∀ᶠ y in 𝓝 x, L (y : (polynomialModel g).zeroSet) = 0) ∨
      ∀ᶠ y in 𝓝 x, M (y : (polynomialModel g).zeroSet) = 0 := by
  have halg : IsDomain (algStalk g x) ∧ IsIntegrallyClosed (algStalk g x) := by
    have hle : (specPt g x).asIdeal.primeCompl ≤ nonZeroDivisors (PresentedAlgebra g) :=
      Ideal.primeCompl_le_nonZeroDivisors _
    exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (algStalk g x) hle,
      isIntegrallyClosed_of_isLocalization (algStalk g x) (specPt g x).asIdeal.primeCompl hle⟩
  have han := (isDomain_and_isIntegrallyClosed_stalk_analytification_iff g x).mp halg
  have hdom : IsDomain ((analytification g).presheaf.stalk x) := han.1
  have hfib : IsDomain ((polynomialModel g).Fiber x) :=
    ((polynomialModel g).stalkIso x).symm.toMulEquiv.isDomain _
  have hnil : IsNilpotent ((polynomialModel g).classOf x (L * M) (hL.mul hM)) :=
    rueckertNullstellensatz n k g x (L * M) (hL.mul hM) h
  rw [LocalModelData.classOf_mul _ hL hM] at hnil
  have hzero : ∀ {K : (Fin n → ℂ) → ℂ} (hK : AnalyticAt ℂ K x),
      (polynomialModel g).classOf x K hK = 0 →
        ∀ᶠ y in 𝓝 x, K (y : (polynomialModel g).zeroSet) = 0 := by
    intro K hK h0
    obtain ⟨c, -, hc⟩ := (polynomialModel g).exists_eq_sum_of_classOf_eq_zero hK h0
    have hc' : ∀ᶠ y in 𝓝 x, K (y : (polynomialModel g).zeroSet) =
        ∑ i, c i y * (polynomialModel g).f i y := continuous_subtype_val.continuousAt.eventually hc
    filter_upwards [hc'] with y hy
    rw [hy]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [(polynomialModel g).f_eq_zero y i, mul_zero]
  rcases mul_eq_zero.mp hnil.eq_zero with h0 | h0
  · exact Or.inl (hzero hL h0)
  · exact Or.inr (hzero hM h0)

end AffineAnalytification

namespace Points

/-- **Normal points are analytically irreducible**: `A` has a system of generators such that, for every
`x ∈ X(ℂ)` and all functions `L`, `M` of the coordinates, analytic near `x`, with `L M = 0` on `X(ℂ)` near
`x`, one of `L` and `M` vanishes on `X(ℂ)` near `x`. -/
theorem eventually_eq_zero_or_of_mul (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] : ∃ (N : ℕ) (q : MvPolynomial (Fin N) ℂ →ₐ[ℂ] A),
      Function.Surjective q ∧ ∀ (x : Points ℂ A) (L M : (Fin N → ℂ) → ℂ),
        AnalyticAt ℂ L (coords q x) → AnalyticAt ℂ M (coords q x) →
        (∀ᶠ y in 𝓝 x, L (coords q y) * M (coords q y) = 0) →
        (∀ᶠ y in 𝓝 x, L (coords q y) = 0) ∨ ∀ᶠ y in 𝓝 x, M (coords q y) = 0 := by
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨n, k, g, ⟨e⟩⟩ := AffineAnalytification.exists_presentedAlgebra_algEquiv ℂ A
  have : IsDomain (PresentedAlgebra g) := e.toMulEquiv.isDomain _
  have : IsIntegrallyClosed (PresentedAlgebra g) := .of_equiv e.symm.toRingEquiv
  let q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ _)
  refine ⟨n, q, e.surjective.comp Ideal.Quotient.mk_surjective, fun x L M hL hM h ↦ ?_⟩
  let η : Points ℂ A ≃ₜ (polynomialModel g).zeroSet :=
    (Points.homeomorph e).trans (AffineAnalytification.pointsHomeomorph g)
  have hη : ∀ y : Points ℂ A, ((η y : (polynomialModel g).zeroSet) : Fin n → ℂ) = coords q y :=
    fun y ↦ rfl
  have hη' : ∀ z : (polynomialModel g).zeroSet, (z : Fin n → ℂ) = coords q (η.symm z) := fun z ↦ by
    rw [← hη, Homeomorph.apply_symm_apply]
  have ht : Tendsto η.symm (𝓝 (η x)) (𝓝 x) := by
    have := η.symm.continuous.tendsto (η x)
    rwa [Homeomorph.symm_apply_apply] at this
  have h' : ∀ᶠ z in 𝓝 (η x), L (z : (polynomialModel g).zeroSet) *
      M (z : (polynomialModel g).zeroSet) = 0 := by
    filter_upwards [ht.eventually h] with z hz
    rw [hη']
    exact hz
  rcases AffineAnalytification.eventually_eq_zero_or_of_mul g (η x) (L := L) (M := M) hL hM h'
    with h₀ | h₀
  · exact Or.inl (by
      filter_upwards [η.continuous.continuousAt.eventually h₀] with y hy
      exact hy)
  · exact Or.inr (by
      filter_upwards [η.continuous.continuousAt.eventually h₀] with y hy
      exact hy)

end Points

end SGA.SGA1.ExposeXII
