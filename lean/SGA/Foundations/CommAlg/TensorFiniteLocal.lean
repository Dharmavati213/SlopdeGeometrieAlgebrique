/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products with a finite local algebra are local

Let `R` be a local ring with separably closed residue field, `C` a finite local `R`-algebra and
`R → D` a local homomorphism. Then `D ⊗_R C` is local (`IsLocalRing.tensorProduct_of_finite`): the
residue extension of `C` over `R` is purely inseparable, so there is only one point of
`Spec (D ⊗_R C)` over the closed point of `Spec D`. Compare Stacks 08HV.
-/

open scoped TensorProduct

namespace IsLocalRing

variable {R D C : Type*} [CommRing R] [IsLocalRing R] [CommRing D] [IsLocalRing D] [Algebra R D]
  [IsLocalHom (algebraMap R D)] [CommRing C] [IsLocalRing C] [Algebra R C] [Module.Finite R C]

/-- The ideals of `D` and of `C` below a maximal ideal of `D ⊗_R C` are the maximal ideals. -/
lemma comap_maximal_tensorProduct (P : Ideal (D ⊗[R] C)) [P.IsMaximal] :
    P.comap (algebraMap D (D ⊗[R] C)) = maximalIdeal D ∧
      P.comap (Algebra.TensorProduct.includeRight : C →ₐ[R] D ⊗[R] C) = maximalIdeal C := by
  have h₁ : P.comap (algebraMap D (D ⊗[R] C)) = maximalIdeal D :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P)
  refine ⟨h₁, eq_maximalIdeal ?_⟩
  let Q := P.comap (Algebra.TensorProduct.includeRight : C →ₐ[R] D ⊗[R] C)
  have hQ : Q.comap (algebraMap R C) = maximalIdeal R := by
    have h₂ : Q.comap (algebraMap R C) = (P.comap (algebraMap D (D ⊗[R] C))).comap
        (algebraMap R D) := by
      ext x
      change (1 : D) ⊗ₜ[R] algebraMap R C x ∈ P ↔ algebraMap R D x ⊗ₜ[R] (1 : C) ∈ P
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [h₂, h₁]
    exact ((local_hom_TFAE (algebraMap R D)).out 1 5).mp ‹_›
  have : (Q.comap (algebraMap R C)).IsMaximal := hQ ▸ maximalIdeal.isMaximal R
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q this

variable [IsSepClosed (ResidueField R)]

/-- Let `R` be local with separably closed residue field, `C` finite local over `R` and `R → D` a
local homomorphism of local rings. Then `D ⊗_R C` is local. -/
theorem tensorProduct_of_finite : IsLocalRing (D ⊗[R] C) := by
  have hC : IsLocalHom (algebraMap R C) := by
    refine ((local_hom_TFAE (algebraMap R C)).out 1 5).mpr ?_
    have : ((maximalIdeal C).comap (algebraMap R C)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    exact eq_maximalIdeal this
  let κ := ResidueField R
  let q := ringExpChar κ
  have : ExpChar κ q := ringExpChar.expChar κ
  have hpi : IsPurelyInseparable κ (ResidueField C) := by
    have : Algebra.IsAlgebraic κ (ResidueField C) := inferInstance
    infer_instance
  -- `D ⊗_R C` is nontrivial
  have : Nontrivial (D ⊗[R] C) := by
    let L := AlgebraicClosure (ResidueField D)
    let ψ : ResidueField C →ₐ[κ] L := IsAlgClosed.lift
    let ψ' : C →ₐ[R] L := (ψ.restrictScalars R).comp (IsScalarTower.toAlgHom R C (ResidueField C))
    let θ : D ⊗[R] C →ₐ[R] L := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R D L) ψ'
      fun _ _ ↦ Commute.all _ _
    exact θ.toRingHom.domain_nontrivial
  -- up to `P`, a power of every element comes from `D`
  have key (z : D ⊗[R] C) : ∃ (n : ℕ) (d : D), ∀ (P : Ideal (D ⊗[R] C)) [P.IsMaximal],
      z ^ q ^ n - algebraMap D (D ⊗[R] C) d ∈ P := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, fun P _ ↦ by simp⟩
    | tmul d c =>
      obtain ⟨n, r, hr⟩ := IsPurelyInseparable.pow_mem κ q (residue C c)
      obtain ⟨r, rfl⟩ := residue_surjective r
      refine ⟨n, d ^ q ^ n * algebraMap R D r, fun P _ ↦ ?_⟩
      have h₁ : c ^ q ^ n - algebraMap R C r ∈ maximalIdeal C := by
        rw [← residue_eq_zero_iff, map_sub, map_pow, ← hr, sub_eq_zero]
        rfl
      rw [← (comap_maximal_tensorProduct (D := D) P).2] at h₁
      have h₂ : (d ⊗ₜ[R] c : D ⊗[R] C) ^ q ^ n - algebraMap D (D ⊗[R] C)
          (d ^ q ^ n * algebraMap R D r) =
          ((d ^ q ^ n) ⊗ₜ[R] (1 : C)) * ((1 : D) ⊗ₜ[R] (c ^ q ^ n - algebraMap R C r)) := by
        rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          TensorProduct.tmul_sub, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one r,
          mul_smul_comm, mul_one, TensorProduct.smul_tmul]
      rw [h₂]
      exact P.mul_mem_left _ h₁
    | add x y hx hy =>
      obtain ⟨n₁, d₁, h₁⟩ := hx
      obtain ⟨n₂, d₂, h₂⟩ := hy
      refine ⟨n₁ + n₂, d₁ ^ q ^ n₂ + d₂ ^ q ^ n₁, fun P _ ↦ ?_⟩
      let F := (D ⊗[R] C) ⧸ P
      let _ : Field F := Ideal.Quotient.field P
      let π : D ⊗[R] C →+* F := Ideal.Quotient.mk P
      -- `F` is an extension of `κ`
      let g : R →+* F := π.comp (algebraMap R (D ⊗[R] C))
      have hg (r : R) (hr : r ∈ maximalIdeal R) : g r = 0 := by
        refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
        have h₃ : algebraMap R D r ∈ maximalIdeal D :=
          (map_mem_nonunits_iff (algebraMap R D) r).mpr hr
        rw [← (comap_maximal_tensorProduct (C := C) (R := R) P).1] at h₃
        exact h₃
      let g' : κ →+* F := Ideal.Quotient.lift (maximalIdeal R) g hg
      have : ExpChar F q := expChar_of_injective_ringHom g'.injective q
      have e₁ : π x ^ q ^ n₁ = π (algebraMap D _ d₁) := by
        rw [← map_pow, ← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h₁ P)
      have e₂ : π y ^ q ^ n₂ = π (algebraMap D _ d₂) := by
        rw [← map_pow, ← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h₂ P)
      refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
      change π _ = 0
      rw [map_sub, map_pow, map_add, add_pow_expChar_pow, map_add, map_add, map_pow, map_pow,
        map_pow, map_pow, ← e₁, ← e₂, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm n₂ n₁,
        sub_self]
  have hle (P Q : Ideal (D ⊗[R] C)) [P.IsMaximal] [Q.IsMaximal] : P ≤ Q := by
    intro z hz
    obtain ⟨n, d, h⟩ := key z
    have hq : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos κ q).ne'
    have h₁ : algebraMap D (D ⊗[R] C) d ∈ P := by
      have := P.sub_mem (P.pow_mem_of_mem hz _ (Nat.pos_of_ne_zero hq)) (h P)
      rwa [sub_sub_cancel] at this
    have h₂ : d ∈ maximalIdeal D := by
      rw [← (comap_maximal_tensorProduct (C := C) (R := R) P).1]
      exact h₁
    rw [← (comap_maximal_tensorProduct (C := C) (R := R) Q).1] at h₂
    have h₃ := Q.add_mem (h Q) h₂
    rw [sub_add_cancel] at h₃
    exact (inferInstance : Q.IsPrime).mem_of_pow_mem _ h₃
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (D ⊗[R] C)
  exact .of_unique_max_ideal ⟨P, hP, fun Q hQ ↦ le_antisymm (hle Q P) (hle P Q)⟩

end IsLocalRing
