/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import StacksFrontier.RingTheory.Henselian.StrictHenselization.BaseChange

/-!
# Tensor products of local rings, one of them integral

`IsLocalRing.tensorProduct_of_isIntegral`: let `A → H` and `A → A'` be maps of local rings, where `A'` is integral over `A`, and where `A` maps onto the residue field of `H`. Let
`B` be a local ring with local maps from `H` and `A'` which agree on `A`. Then `H ⊗ A'` is a local ring, and its map to `B` is local.

The fact that a local ring which is integral over a henselian local ring is henselian is `HenselianLocalRing.of_isIntegral`, in Stacks.
-/

universe u

open IsLocalRing TensorProduct

/-- Let `A → H` and `A → A'` be maps of local rings, where `A'` is integral over `A`, and where `A` maps onto the residue field of `H`. Let `μ` be a map from `H ⊗ A'` to a local
ring `B`, such that `H → B` and `A' → B` are local. Then `H ⊗ A'` is a local ring, and `μ` is local. -/
theorem IsLocalRing.tensorProduct_of_isIntegral {A H A' B : Type*} [CommRing A] [CommRing H] [CommRing A'] [CommRing B] [IsLocalRing A] [IsLocalRing H] [IsLocalRing A']
    [IsLocalRing B] [Algebra A H] [Algebra A A'] [Algebra.IsIntegral A A'] (hres : ∀ h : H, ∃ a : A, h - algebraMap A H a ∈ maximalIdeal H) (μ : H ⊗[A] A' →+* B)
    (hμ₁ : ∀ h ∈ maximalIdeal H, μ (h ⊗ₜ 1) ∈ maximalIdeal B) (hμ₂ : ∀ a ∈ maximalIdeal A', μ (1 ⊗ₜ a) ∈ maximalIdeal B) :
    IsLocalRing (H ⊗[A] A') ∧ IsLocalHom μ := by
  let N : Ideal (H ⊗[A] A') := (maximalIdeal H).map (algebraMap H (H ⊗[A] A'))
  -- modulo the maximal ideal of `H`, every element comes from `A'`
  have key (x : H ⊗[A] A') : ∃ a : A', x - 1 ⊗ₜ a ∈ N := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul h a' =>
      obtain ⟨a, ha⟩ := hres h
      refine ⟨a • a', ?_⟩
      have h₁ : h ⊗ₜ[A] a' - 1 ⊗ₜ[A] (a • a') = (1 ⊗ₜ[A] a') * algebraMap H (H ⊗[A] A') (h - algebraMap A H a) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.algebraMap_self_apply, mul_one, TensorProduct.sub_tmul,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [h₁]
      exact N.mul_mem_left _ (Ideal.mem_map_of_mem _ ha)
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [TensorProduct.tmul_add, add_sub_add_comm]
      exact N.add_mem ha hb
  have hNB : N ≤ (maximalIdeal B).comap μ := by
    rw [Ideal.map_le_iff_le_comap]
    intro h hh
    exact hμ₁ h hh
  have hnt : Nontrivial (H ⊗[A] A') := μ.domain_nontrivial
  -- every maximal ideal is the kernel of the map to the residue field of `B`
  have hmax (M : Ideal (H ⊗[A] A')) (hM : M.IsMaximal) : M = (maximalIdeal B).comap μ := by
    have h₁ : M.comap (algebraMap H (H ⊗[A] A')) = maximalIdeal H := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hNM : N ≤ M := Ideal.map_le_iff_le_comap.2 h₁.ge
    refine hM.eq_of_le (Ideal.IsPrime.ne_top inferInstance) fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := key x
    have h₂ : (1 : H) ⊗ₜ[A] a ∈ M := by
      have h₃ := M.sub_mem hx (hNM ha)
      rwa [sub_sub_cancel] at h₃
    have h₄ : a ∈ maximalIdeal A' := by
      refine (mem_maximalIdeal _).2 fun hu ↦ hM.ne_top (M.eq_top_of_isUnit_mem h₂ ?_)
      exact hu.map (Algebra.TensorProduct.includeRight : A' →ₐ[A] H ⊗[A] A')
    have h₅ : μ x = μ (x - 1 ⊗ₜ a) + μ (1 ⊗ₜ a) := by rw [← map_add, sub_add_cancel]
    rw [Ideal.mem_comap, h₅]
    exact (maximalIdeal B).add_mem (hNB ha) (hμ₂ a h₄)
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (H ⊗[A] A')
  have hl : IsLocalRing (H ⊗[A] A') := IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun M hM ↦ (hmax M hM).trans (hmax M₀ hM₀).symm⟩
  refine ⟨hl, ⟨fun x hx ↦ ?_⟩⟩
  by_contra h
  have h₁ : x ∈ maximalIdeal (H ⊗[A] A') := (mem_maximalIdeal _).2 h
  rw [hmax _ (maximalIdeal.isMaximal _)] at h₁
  exact (mem_maximalIdeal _).1 h₁ hx
