/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.ComoduleWeights
import SGA.Foundations.GroupScheme.LieAdjointTorus

/-!
# The Lie algebra as a comodule under a diagonalizable group

Let `A` be a commutative Hopf algebra of finite type over `R`, and `φ : A → R[Γ]` a map of bialgebras (a homomorphism
`T = D(Γ) → G = Spec A`). Let `L` be the Lie algebra of `G`: the derivations at the unit `A → R`.

* `HopfAdjoint.adjointComodule φ`: `L` as a comodule over `R[Γ]`. This is the adjoint action of `T` on `L` (SGA 3 I 4.7.2, II 4.1).
* `HopfAdjoint.weight_adjointComodule`: its weight spaces are the spaces `𝔤^α` of `HopfAdjoint.weightSpace`.
* `HopfAdjoint.toLinearMapTensor_coact`: the coaction is the action of the universal point of `T`, `D ↦ φ * D * φ⁻¹`.
* `HopfAdjoint.finite_pointDerivations`: if `R` is noetherian, `L` is a finite `R`-module.
* `HopfAdjoint.finite_weights_weightSpace`: then only finitely many `𝔤^α` are not zero.

## References

* SGA 3, Exposé XIX, 1.10; Exposé I, 4.7.
-/

set_option linter.unusedSectionVars false

universe u

open TensorProduct

namespace HopfAdjoint

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]

/-- A derivation at the unit is determined by its values on a finite set of generators. So, if `R` is noetherian and `A` is of finite
type, the Lie algebra `L` is a finite `R`-module. -/
theorem finite_pointDerivations [IsNoetherianRing R] [Algebra.FiniteType R A] :
    Module.Finite R (pointDerivations R A R) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
  let f : pointDerivations R A R →ₗ[R] (s → R) :=
    LinearMap.pi fun x ↦ LinearMap.applyₗ (R := R) (M₂ := R) (x : A) ∘ₗ (pointDerivations R A R).subtype
  have hf : Function.Injective f := by
    intro D E h
    have h0 : (D - E).1 = 0 := by
      refine eq_zero_of_adjoin_eq_top (D - E).2 hs fun x hx ↦ ?_
      have := congr_fun h ⟨x, hx⟩
      simp only [f, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.applyₗ_apply_apply] at this
      rw [Submodule.coe_sub, LinearMap.sub_apply, this, sub_self]
    exact sub_eq_zero.mp (Subtype.ext h0)
  haveI := isNoetherian_of_injective f hf
  infer_instance

variable (φ : A →ₐc[R] MonoidAlgebra R Γ) [Algebra.FiniteType R A] [DecidableEq Γ]

/-- XIX 1.10: the Lie algebra `L = Lie(G)` as a comodule over `R[Γ]`, that is, with the adjoint action of `T = D(Γ)` (I 4.7.2). It is
the comodule of the grading by the weight spaces `𝔤^α` (`isInternal_weightSpace`); `toLinearMapTensor_coact` says that its coaction is
the adjoint action of the universal point of `T`. -/
noncomputable def adjointComodule : Comodule R (MonoidAlgebra R Γ) (pointDerivations R A R) :=
  letI := (isInternal_weightSpace φ).chooseDecomposition
  Comodule.ofGrading (weightSpace φ)

/-- The weight spaces of the comodule `L` are the spaces `𝔤^α`. -/
lemma weight_adjointComodule : (adjointComodule φ).weight = weightSpace φ := by
  letI := (isInternal_weightSpace φ).chooseDecomposition
  exact Comodule.weight_ofGrading (weightSpace φ)

/-- An element `D ⊗ h` of `L ⊗ R[Γ]`, read as the linear map `a ↦ D(a) h` from `A` to `R[Γ]`. -/
noncomputable def toLinearMapTensor :
    pointDerivations R A R ⊗[R] MonoidAlgebra R Γ →ₗ[R] (A →ₗ[R] MonoidAlgebra R Γ) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun D h ↦ h • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D.1))
    (fun D E h ↦ by rw [Submodule.coe_add, LinearMap.comp_add, smul_add])
    (fun r D h ↦ by rw [Submodule.coe_smul, LinearMap.comp_smul, smul_comm])
    (fun D h h' ↦ add_smul h h' _)
    (fun r D h ↦ smul_assoc r h _))

lemma toLinearMapTensor_tmul (D : pointDerivations R A R) (h : MonoidAlgebra R Γ) :
    toLinearMapTensor (D ⊗ₜ h) = h • (Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D.1) := rfl

/-- XIX 1.10 and I 4.7.2: the coaction of the comodule `L` is the adjoint action of the universal point of `T`. For `D ∈ L`, the element
`μ(D) ∈ L ⊗ R[Γ]`, read as a linear map `A → R[Γ]`, is `φ * D * φ⁻¹`. -/
theorem toLinearMapTensor_coact (D : pointDerivations R A R) :
    toLinearMapTensor ((adjointComodule φ).coact D) = adjoint φ D.1 := by
  have hD : D ∈ ⨆ α, weightSpace φ α := (isInternal_weightSpace φ).submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction (weightSpace φ)
    (motive := fun D ↦ toLinearMapTensor ((adjointComodule φ).coact D) = adjoint φ D.1) hD ?_ ?_ ?_
  · intro α x hx
    have hx' : x ∈ (adjointComodule φ).weight α := by rw [weight_adjointComodule]; exact hx
    rw [(Comodule.mem_weight _).1 hx', toLinearMapTensor_tmul, (mem_weightSpace φ).1 hx]
  · rw [map_zero, map_zero, ZeroMemClass.coe_zero, adjoint, LinearMap.comp_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, Submodule.coe_add, adjoint_add]

/-- XIX 1.10.1: if `R` is noetherian (for example a field), only finitely many weight spaces `𝔤^α` are not zero. In particular there
are only finitely many roots. -/
theorem finite_weights_weightSpace [IsNoetherianRing R] : {α | weightSpace φ α ≠ ⊥}.Finite := by
  haveI := finite_pointDerivations (R := R) (A := A)
  have h := (adjointComodule φ).finite_weights
  rwa [weight_adjointComodule] at h

end HopfAdjoint
