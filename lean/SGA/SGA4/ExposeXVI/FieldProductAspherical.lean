/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.FiniteType
import SGA.SGA4.ExposeXVI.AsphericalLimits
import SGA.SGA4.ExposeXVI.CurveScalarExtension
import SGA.SGA4.ExposeXVI.FieldExtensionLocal

/-!
# The scheme `Spec (Ω ⊗ K)` for fields `Ω` and `K` over an algebraically closed field

Let `k` be an algebraically closed field, and `Ω`, `K` separably closed fields over `k`. Suppose that the transcendence degree of `K` over `k` is at most one. Then
`Spec Ω ×_k Spec K` is `1`-aspherical for the primes which are invertible in `k` (`isOneAspherical_fieldProduct_of_trdeg_le_one`).

Proof: `K` is the union of coordinate rings of smooth curves `V`. The fundamental groups of `V` and of `V_Ω` have the same maximal pro-`L` quotient. So a covering of
`Spec Ω ×_k Spec K` comes from a covering of `V_Ω`, then from a covering of `V`, and this covering is trivial over `K`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

namespace SGA.SGA4.ExposeXVI

/-- An element which becomes trivial in a group with the same maximal pro-`L` quotient is trivial in the maximal pro-`L` quotient. -/
lemma mem_proLKernel_of_injective_proLMap {L : Set ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] (φ : G →* H) (hφ : Continuous φ)
    (hinj : Function.Injective (proLMap L φ hφ)) {τ : G} (hτ : φ τ = 1) : τ ∈ proLKernel L G := by
  refine (QuotientGroup.eq_one_iff τ).1 (hinj ?_)
  rw [map_one]
  change (QuotientGroup.mk (φ τ) : ProLQuotient L H) = 1
  rw [hτ]
  rfl

/-- The product of two connected schemes over a separably closed field is connected, if one of them is the spectrum of a field. -/
lemma connectedSpace_fieldProduct {k Ω : Type u} [Field k] [IsSepClosed k] [Field Ω] [Algebra k Ω] {V : Scheme.{u}} [ConnectedSpace V] (g : V ⟶ Spec (.of k)) :
    ConnectedSpace ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) g : Scheme.{u}) := by
  have hgc : GeometricallyConnected g := geometricallyConnected_of_isSepClosed g
  exact GeometricallyConnected.geometrically_connectedSpace (f := g) _ _ _ (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) g).flip

section Curve

variable (k K Ω : Type u) [Field k] [IsAlgClosed k] [Field K] [IsSepClosed K] [Algebra k K] [Field Ω] [IsSepClosed Ω] [Algebra k Ω]

/-- Let `Ω` and `K` be separably closed fields over an algebraically closed field `k`, such that `K` has transcendence degree at most one. Then `Spec Ω ×_k Spec K` is
`1`-aspherical for the primes which are invertible in `k`. -/
theorem isOneAspherical_fieldProduct_of_trdeg_le_one (htr : Algebra.trdeg k K ≤ 1) : IsOneAspherical (primesInvertibleOn (Spec (.of k)))
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  let L := primesInvertibleOn (Spec (.of k))
  let sΩ : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let ρ : CommRingCat.of k ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap k K)
  let c := Scheme.pullbackSpecCone (ExposeX.fgSubalgebraAlgebraMap k K) sΩ (c := ExposeX.fgSubalgebraCocone k K) ρ (fun _ ↦ rfl)
  have hc : IsLimit c := Scheme.isLimitPullbackSpecCone _ _ _ _ (ExposeX.isColimitFgSubalgebraCocone k K)
  have hconn : ConnectedSpace c.pt := connectedSpace_fieldProduct (Spec.map ρ)
  have hconnE : ∀ i, ConnectedSpace ((Scheme.pullbackSpecDiagram (ExposeX.fgSubalgebraAlgebraMap k K) sΩ).obj i) := fun i ↦ by
    have : ConnectedSpace (Spec (.of i.unop.1)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum i.unop.1))
    exact connectedSpace_fieldProduct (Spec.map (CommRingCat.ofHom (algebraMap k i.unop.1)))
  refine ⟨hconn, fun Ω' _ _ z ↦ ?_⟩
  have key : ∀ σ : SGA1.ExposeXIII.FundamentalGroup (X := c.pt) z, σ ∈ proLKernel L (SGA1.ExposeXIII.FundamentalGroup (X := c.pt) z) := fun σ ↦ by
    refine mem_proLKernel_of_isLimit hc z σ fun i ↦ ?_
    obtain ⟨B, hAB, hB, hsm⟩ := Subalgebra.exists_le_fg_smooth i.unop.1 i.unop.2
    let j : (ExposeX.FGSubalgebra k K)ᵒᵖ := op ⟨B, hB⟩
    refine ⟨_, c.π.app j, (Scheme.pullbackSpecDiagram (ExposeX.fgSubalgebraAlgebraMap k K) sΩ).map (homOfLE hAB).op, c.w _, ?_⟩
    -- the smooth curve
    have : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hB
    let g : Spec (.of B) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
    have hg : Smooth g := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hsm)
    have hdim : topologicalKrullDim ↥(Spec (.of B) : Scheme.{u}) ≤ 1 := by
      have h₁ : topologicalKrullDim (PrimeSpectrum B) = ringKrullDim B := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B
      have h₂ : Algebra.trdeg k B ≤ 1 := (trdeg_le_of_injective B.val Subtype.val_injective).trans htr
      refine h₁.trans_le ?_
      rw [Algebra.FiniteType.ringKrullDim_eq_trdeg k]
      exact_mod_cast (Cardinal.toENat.monotone' h₂).trans (by simp)
    obtain ⟨X, e, hbij⟩ := exists_bijective_proLMap_of_smooth_curve g hdim
    have hcW : ConnectedSpace ↥(pullback sΩ g : Scheme.{u}) := hconnE j
    have hb := hbij (IsPullback.of_hasPullback sΩ g).flip (z ≫ c.π.app j)
    refine mem_proLKernel_of_injective_proLMap _ _ hb.1 ?_
    have h₃ := ExposeV.etaleFundamentalGroup.map_comp_map_eq_one Ω' (c.π.app j) (pullback.snd sΩ g ≫ e.hom) (pullback.snd sΩ (Spec.map ρ))
      (Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ e.hom) (by
        have h₄ : c.π.app j ≫ pullback.snd sΩ g = pullback.snd sΩ (Spec.map ρ) ≫ Spec.map (CommRingCat.ofHom B.val.toRingHom) := pullback.lift_snd _ _ _
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) h₄).trans (Category.assoc _ _ _))) z (ExposeV.etaleFundamentalGroup.eq_one_of_isSepClosed Ω' K _)
    exact DFunLike.congr_fun h₃ σ
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  exact QuotientGroup.eq.2 (key _)

end Curve

end SGA.SGA4.ExposeXVI
