/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Trace.Basic

/-!
# An algebra with enough points in a faithfully flat extension is étale

Let `E` be a finite `B`-algebra with a trace `tr : E → B` such that the form `(x, y) ↦ tr(x y)` is perfect, which means that
`y ↦ tr(y ·)` is an isomorphism from `E` to its dual. The algebra `E` need not be flat. Let `C` be a domain, flat over `B`,
and let `τ j : E → C` be finitely many different maps of `B`-algebras whose sum is the trace. Then
`C ⊗ E → C^n` is an isomorphism (`Algebra.bijective_tensor_pi_of_trace`).
If `C` is faithfully flat over `B`, then `E` is étale over `B` (`Algebra.etale_of_trace_eq_sum`).

The proof: the dual of `E` commutes with the flat base change `C`. So `τ i` is `x ↦ tr(e_i x)` for an `e_i` in
`C ⊗ E`. Since different characters are linearly independent, `τ j (e_i)` is `1` if `i = j` and `0` if not.

This is used in SGA 4 XV 3.3 in place of the "local Lefschetz theory" of SGA 2 X.
-/

open TensorProduct

namespace Algebra

variable {B E C : Type*} [CommRing B] [CommRing E] [CommRing C] [Algebra B E] [Algebra B C]
  {ι : Type*} [Fintype ι]

/-- The map `C ⊗ E → C^ι` given by `B`-algebra maps `τ j : E → C`. -/
noncomputable def tensorPi (τ : ι → E →ₐ[B] C) : C ⊗[B] E →ₐ[C] ι → C :=
  Algebra.TensorProduct.lift (Algebra.ofId C (ι → C)) (AlgHom.pi τ) fun _ _ => Commute.all _ _

omit [Fintype ι] in
theorem tensorPi_tmul (τ : ι → E →ₐ[B] C) (c : C) (x : E) (j : ι) :
    tensorPi τ (c ⊗ₜ x) j = c * τ j x := by
  simp [tensorPi, Algebra.ofId_apply]

/-- Let `tr : E → B` be a linear form on a finitely presented module `E`, such that `y ↦ tr(y ·)` is a bijection from `E` to
its dual. Let `C` be a domain, flat over `B`, and let `τ j` be different maps `E → C` whose sum is `tr`. Then `C ⊗ E → C^ι` is a
bijection. -/
theorem bijective_tensor_pi_of_trace [IsDomain C] [Module.Flat B C] [Module.FinitePresentation B E]
    (tr : E →ₗ[B] B) (htr : Function.Bijective fun y : E => tr.comp (LinearMap.mulLeft B y))
    (τ : ι → E →ₐ[B] C) (hτ : Function.Injective τ) (h : ∀ x, algebraMap B C (tr x) = ∑ j, τ j x) :
    Function.Bijective (tensorPi τ) := by
  classical
  -- The isomorphism from `E` to its dual, and its base change.
  let θ : E →ₗ[B] E →ₗ[B] B :=
    { toFun := fun y => tr.comp (LinearMap.mulLeft B y)
      map_add' := fun y z => by ext x; simp [add_mul]
      map_smul' := fun c y => by ext x; simp }
  have hθ : Function.Bijective θ := htr
  let θe : E ≃ₗ[B] E →ₗ[B] B := LinearEquiv.ofBijective θ hθ
  have hbc : IsBaseChange C ((LinearMap.baseChangeHom B C E B).comp θe.toLinearMap) :=
    IsBaseChange.comp_equiv θe _ (Module.FinitePresentation.isBaseChange_map B E B C)
  let Θ : C ⊗[B] E ≃ₗ[C] (C ⊗[B] E →ₗ[C] C ⊗[B] B) := hbc.equiv
  let ε : C ⊗[B] B ≃ₗ[C] C := (TensorProduct.AlgebraTensorModule.rid B C C)
  have hΘ : ∀ (c : C) (y : E) (d : C) (x : E), ε (Θ (c ⊗ₜ y) (d ⊗ₜ x)) = c * d * algebraMap B C (tr (y * x)) := by
    intro c y d x
    have e1 : Θ (c ⊗ₜ y) = c • (LinearMap.baseChange C (tr.comp (LinearMap.mulLeft B y))) := hbc.equiv_tmul c y
    rw [e1]
    simp [ε, Algebra.smul_def, mul_comm]
  -- The form is the sum of the products of the `τ j`.
  have hform : ∀ u v : C ⊗[B] E, ε (Θ u v) = ∑ j, tensorPi τ u j * tensorPi τ v j := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp [hu, hu', add_mul, Finset.sum_add_distrib]
    | tmul c y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp [hv, hv', mul_add, Finset.sum_add_distrib]
      | tmul d x =>
        rw [hΘ, h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tensorPi_tmul, tensorPi_tmul, map_mul]
        ring
  -- The elements `e i`.
  let T : ι → C ⊗[B] E →ₗ[C] C := fun i => (LinearMap.proj i).comp (tensorPi τ).toLinearMap
  let e : ι → C ⊗[B] E := fun i => Θ.symm (ε.symm.toLinearMap.comp (T i))
  have he : ∀ i v, ε (Θ (e i) v) = tensorPi τ v i := by
    intro i v
    simp [e, T]
  -- Different characters are independent.
  have hind : LinearIndependent C fun j => (fun x : E => τ j x) := by
    have h1 := (linearIndependent_monoidHom E C).comp (fun j => ((τ j : E →ₐ[B] C) : E →* C)) (by
      intro i j hij
      refine hτ (AlgHom.ext fun x => ?_)
      exact congrArg (fun f : E →* C => f x) hij)
    exact h1
  have hdelta : ∀ i j, tensorPi τ (e i) j = if j = i then 1 else 0 := by
    intro i
    have h1 : ∑ j, (tensorPi τ (e i) j - if j = i then 1 else 0) • (fun x : E => τ j x) = 0 := by
      ext x
      have h2 := he i (1 ⊗ₜ x)
      rw [hform] at h2
      simp only [tensorPi_tmul, one_mul] at h2
      simp only [sub_smul, Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
      rw [h2, sub_self]
    intro j
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h1 j)
  constructor
  · -- injective: the form is nondegenerate
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : Θ u = 0 := by
      refine LinearMap.ext fun v => ?_
      refine ε.injective ?_
      rw [hform, hu]
      simp
    exact (map_eq_zero_iff Θ Θ.injective).1 h1
  · intro v
    refine ⟨∑ i, v i • e i, ?_⟩
    ext j
    simp [hdelta, Finset.sum_apply]

/-- In the situation of `bijective_tensor_pi_of_trace`, if `C` is faithfully flat over `B`, then `E` is étale over `B`. -/
theorem etale_of_trace_eq_sum [IsDomain C] [Module.FaithfullyFlat B C] [Module.FinitePresentation B E]
    (tr : E →ₗ[B] B) (htr : Function.Bijective fun y : E => tr.comp (LinearMap.mulLeft B y))
    (τ : ι → E →ₐ[B] C) (hτ : Function.Injective τ) (h : ∀ x, algebraMap B C (tr x) = ∑ j, τ j x) :
    Algebra.Etale B E := by
  have hb := bijective_tensor_pi_of_trace tr htr τ hτ h
  have : Algebra.Etale C (C ⊗[B] E) := Algebra.Etale.of_equiv (AlgEquiv.ofBijective (tensorPi τ) hb).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat C

end Algebra
