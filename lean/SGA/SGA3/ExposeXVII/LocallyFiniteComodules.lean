/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.Comodule
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# SGA 3, Exposé XVII, 3.1 iii) (VI_B 11.2): comodules over a field are locally finite

Let `A` be a coalgebra over a field `k` and `M` an `A`-comodule. Every element `x` of `M` lies in a
finite-dimensional subcomodule (`Comodule.exists_finiteDimensional_subcomodule`). Write
`coact x = Σ mᵢ ⊗ bᵢ` in a basis `(bᵢ)` of `A`, and let `N` be the span of the `mᵢ`. Then
`x = Σ ε(bᵢ) mᵢ ∈ N`, and by coassociativity `coact mᵢ` is the image of `coact x` under
`id ⊗ (θ ∘ Δ)`, with `θ(a ⊗ a') = bᵢ^*(a') a`, so it lies in `N ⊗ A`.
-/

open TensorProduct

namespace Comodule

variable {k A M : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
  [AddCommGroup M] [Module k M] (c : Comodule k A M)

/-- **SGA 3 XVII 3.1 iii)** (VI_B 11.2): over a field, every element of a comodule lies in a
finite-dimensional subcomodule. -/
theorem exists_finiteDimensional_subcomodule (x : M) :
    ∃ N : Submodule k M, x ∈ N ∧ FiniteDimensional k N ∧
      ∀ y ∈ N, c.coact y ∈ LinearMap.range (N.subtype.rTensor A) := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  let f := TensorProduct.equivFinsuppOfBasisRight b (c.coact x)
  let N : Submodule k M := Submodule.span k (Set.range f)
  have hfin : (Set.range f).Finite := by
    refine (f.support.finite_toSet.image f).insert 0 |>.subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : f i = 0
    · exact Or.inl hi
    · exact Or.inr ⟨i, by simpa using hi, rfl⟩
  have hx : c.coact x = f.sum fun i m ↦ m ⊗ₜ b i := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
  have hrange : c.coact x ∈ LinearMap.range (N.subtype.rTensor A) := by
    rw [hx, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ⟨⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩ ⊗ₜ b i, rfl⟩
  refine ⟨N, ?_, FiniteDimensional.span_of_finite k hfin, ?_⟩
  · have h := c.rid_lTensor_coact x
    rw [hx, Finsupp.sum, map_sum, map_sum] at h
    rw [← h]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · let P : Submodule k M := (LinearMap.range (N.subtype.rTensor A)).comap c.coact
    suffices hNP : N ≤ P from fun y hy ↦ hNP hy
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    let θ : A ⊗[k] A →ₗ[k] A := TensorProduct.rid k A ∘ₗ (b.coord i).lTensor A
    have hθ (t : M ⊗[k] A) (a : A) :
        θ.lTensor M (TensorProduct.assoc k M A A (t ⊗ₜ a)) = b.coord i a • t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m a' => simp [θ, TensorProduct.smul_tmul']
      | add t t' ht ht' => simp [add_tmul, ht, ht', smul_add]
    have L1 (w : M ⊗[k] A) : θ.lTensor M (TensorProduct.assoc k M A A (c.coact.rTensor A w)) =
        c.coact (TensorProduct.equivFinsuppOfBasisRight b w i) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul m a =>
        rw [LinearMap.rTensor_tmul, hθ, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
          map_smul]
        rfl
      | add w w' hw hw' => simp only [map_add, hw, hw', Finsupp.add_apply]
    have key : c.coact (f i) = ((θ ∘ₗ Coalgebra.comul).lTensor M) (c.coact x) := by
      rw [← L1, c.assoc_rTensor_coact]
      simp only [θ, LinearMap.lTensor_comp, LinearMap.comp_apply]
    simp only [SetLike.mem_coe, P, Submodule.mem_comap]
    rw [key]
    obtain ⟨z, hz⟩ := hrange
    rw [← hz]
    refine ⟨((θ ∘ₗ Coalgebra.comul).lTensor N) z, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]

end Comodule
