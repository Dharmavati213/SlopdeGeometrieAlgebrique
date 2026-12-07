/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FundamentalGroupCohomology
import SGA.SGA1.ExposeXIII.MultiplicativeGroup
import SGA.SGA1.ExposeXIII.RigidPrincipalCoverings

/-!
# SGA 1, Exposé XIII, 4.5.1: a counterexample

SGA says: the classes of torsors under `G`, with a trivialization along the section, are the homomorphisms from `π₁^L(X/S)` to `G` modulo the inner automorphisms
of `G`.

* `isEmpty_rigidPrincipalClasses_equiv_contHomConj`: this is false for the multiplicative group over an algebraically closed field of characteristic `0`, and
  any finite group `G` which is not commutative.

The correct statements are in `RigidPrincipalCoverings`.
-/

universe u

open CategoryTheory PreGaloisCategory AlgebraicGeometry
open scoped LaurentPolynomial
open SGA.SGA1.ExposeXI (Z1 ContHomConj)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- **XIII 4.5.1 is false** as it is stated in SGA. Let `X = Spec k[T, T⁻¹]` be the multiplicative group over an algebraically closed field `k` of characteristic `0`,
and `G` a finite group which is not commutative. (Here `S = Spec k`, so `π₁(S)` is trivial; `L` is the set of all primes.) There is no bijection between the classes of
principal coverings of `X` under `G` with a point over the base point, and the homomorphisms `π₁(X) → G` modulo the inner automorphisms of `G`.
Indeed the first set has as many elements as `G`, and the second set has as many elements as there are conjugacy classes in `G`. -/
theorem isEmpty_rigidPrincipalClasses_equiv_contHomConj (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of k[T;T⁻¹])) [ConnectedSpace (Spec (.of k[T;T⁻¹]))] (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (hG : ∃ a b : G, a * b ≠ b * a) [MulDistribMulAction (ExposeV.etaleFundamentalGroup Ω x) G]
    (htriv : ∀ (σ : ExposeV.etaleFundamentalGroup Ω x) (g : G), σ • g = g) (w : Unit →* ExposeV.etaleFundamentalGroup Ω x) :
    IsEmpty (RigidPrincipalClasses (ExposeV.FEt.fiber Ω x) G w ≃ ContHomConj G (ExposeV.etaleFundamentalGroup Ω x)) := by
  have : CharP k 0 := CharP.ofCharZero k
  obtain ⟨σ, hσ⟩ := exists_bijective_eval_of_iso 0 k (Iso.refl (Spec (.of k[T;T⁻¹]))) Ω x
  have hL : IsLGroup (primesDifferentFrom 0) G := ⟨inferInstance, fun p hp _ ↦ ⟨hp, hp.ne_zero⟩⟩
  have hbij := hσ G hL
  let π := ExposeV.etaleFundamentalGroup Ω x
  have : ContinuousSMul π G := ⟨by
    have h : (fun p : π × G ↦ p.1 • p.2) = Prod.snd := funext fun p ↦ htriv p.1 p.2
    rw [h]
    exact continuous_snd⟩
  -- homomorphisms are cocycles
  let toCocycle (ρ : {ρ : π →* G // Continuous ρ}) : {z : Z1 π G // Continuous z ∧ ∀ γ, z (w γ) = 1} :=
    ⟨⟨ρ.1, fun a b ↦ by rw [map_mul, htriv]⟩, ρ.2, fun γ ↦ by
      have h : w γ = 1 := map_one w
      change ρ.1 (w γ) = 1
      rw [h, map_one]⟩
  have hto : Function.Bijective toCocycle := by
    refine ⟨fun ρ ρ' h ↦ Subtype.ext (MonoidHom.ext fun a ↦ ?_), fun z ↦ ⟨⟨MonoidHom.mk' z.1.toFun fun a b ↦ ?_, z.2.1⟩, rfl⟩⟩
    · exact congrFun (congrArg (fun z ↦ z.1.toFun) h) a
    · exact (z.1.map_mul' a b).trans (by rw [htriv])
  let ev (ρ : {ρ : π →* G // Continuous ρ}) : G := ρ.1 σ
  have hev : Function.Bijective ev := by
    refine ⟨fun ρ ρ' h ↦ ?_, fun g ↦ ?_⟩
    · have h₁ : (⟨ρ.1, ρ.2⟩ : ContinuousMonoidHom π G) = ⟨ρ'.1, ρ'.2⟩ := hbij.1 h
      exact Subtype.ext (congrArg (fun φ : ContinuousMonoidHom π G ↦ φ.toMonoidHom) h₁)
    · obtain ⟨φ, hφ⟩ := hbij.2 g
      exact ⟨⟨φ.toMonoidHom, φ.continuous_toFun⟩, hφ⟩
  have : Finite {ρ : π →* G // Continuous ρ} := Finite.of_injective ev hev.1
  refine ⟨fun e ↦ ?_⟩
  -- a bijection would make the quotient map injective
  let e' : {ρ : π →* G // Continuous ρ} ≃ ContHomConj G π :=
    (Equiv.ofBijective toCocycle hto).trans ((rigidPrincipalEquivCocycle (ExposeV.FEt.fiber Ω x) G w).symm.trans e)
  let q : {ρ : π →* G // Continuous ρ} → ContHomConj G π := Quotient.mk _
  have hq : Function.Surjective q := Quotient.mk_surjective
  have hqi : Function.Injective q := by
    have h₁ : Function.Surjective (e'.symm ∘ q) := e'.symm.surjective.comp hq
    have h₂ := Finite.injective_iff_surjective.2 h₁
    exact h₂.of_comp
  obtain ⟨a, b, hab⟩ := hG
  obtain ⟨ρ, hρ⟩ := hev.2 b
  let ρ' : {ρ : π →* G // Continuous ρ} := ⟨(MulAut.conj a).toMonoidHom.comp ρ.1, (continuous_of_discreteTopology (f := fun g : G ↦ a * g * a⁻¹)).comp ρ.2⟩
  have h₁ : q ρ = q ρ' := Quotient.sound ⟨a⁻¹, fun τ ↦ by
    change a * ρ.1 τ * a⁻¹ = a⁻¹⁻¹ * ρ.1 τ * a⁻¹
    rw [inv_inv]⟩
  have h₂ : ρ.1 σ = a * ρ.1 σ * a⁻¹ := congrArg (fun r : {ρ : π →* G // Continuous ρ} ↦ r.1 σ) (hqi h₁)
  have h₃ : ρ.1 σ = b := hρ
  rw [h₃] at h₂
  exact hab (mul_inv_eq_iff_eq_mul.1 h₂.symm)

end SGA.SGA1.ExposeXIII
