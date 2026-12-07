/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Zero
import SGA.SGA3.ExposeXIV.NilpotentLieAlgebras

/-!
# SGA 3, Exposé XIV, 2.2 and 2.3: strictly nilpotent Lie algebras

Let `L` be a Lie algebra over a ring `A` which is a free module of rank `r`. Its Killing polynomial is the characteristic
polynomial of `ad` of a generic element. `L` is strictly nilpotent if this polynomial is `t ^ r`.

* 2.3: if `L` is strictly nilpotent, all its fibres are nilpotent. The converse is true if `A` is reduced.

SGA works with locally free modules over a scheme. Here the base is affine and the module is free.
-/

open TensorProduct Module
open scoped Pointwise

namespace SGA.SGA3.ExposeXIV

variable {A L ι : Type*} [CommRing A] [LieRing L] [LieAlgebra A L] [Fintype ι] [DecidableEq ι]

/-- The Killing polynomial of a free Lie algebra: the characteristic polynomial of `ad` of a generic element. -/
noncomputable def killingPolynomial [Module.Free A L] [Module.Finite A L] (b : Basis ι A L) :
    Polynomial (MvPolynomial ι A) :=
  (LieAlgebra.ad A L : L →ₗ[A] End A L).polyCharpoly b

/-- XIV 2.2: a free Lie algebra is strictly nilpotent if its Killing polynomial is a power of `t`. -/
def IsStrictlyNilpotent [Module.Free A L] [Module.Finite A L] (b : Basis ι A L) : Prop :=
  killingPolynomial b = Polynomial.X ^ finrank A L

/-- XIV 2.3, first half: the fibres of a strictly nilpotent Lie algebra are nilpotent. -/
theorem IsStrictlyNilpotent.isNilpotent_fibre [Module.Free A L] [Module.Finite A L] {b : Basis ι A L}
    (h : IsStrictlyNilpotent b) (s : Ideal A) [s.IsPrime] : LieRing.IsNilpotent (s.ResidueField ⊗[A] L) := by
  refine isNilpotent_fibre_of_forall_ad (fun x ↦ ?_) s
  have h₁ := LinearMap.polyCharpoly_map_eq_charpoly (LieAlgebra.ad A L : L →ₗ[A] End A L) b x
  have h₂ : (LieAlgebra.ad A L : L →ₗ[A] End A L).polyCharpoly b = Polynomial.X ^ finrank A L := h
  rw [h₂, Polynomial.map_pow, Polynomial.map_X] at h₁
  have h₃ := LinearMap.aeval_self_charpoly ((LieAlgebra.ad A L : L →ₗ[A] End A L) x)
  rw [← h₁, map_pow, Polynomial.aeval_X] at h₃
  exact ⟨_, h₃⟩

section Converse

variable (K : Type*) [Field K] [Algebra A K]

/-- The map `ad` after extension to a field. -/
noncomputable def adBaseChange : K ⊗[A] L →ₗ[K] End K (K ⊗[A] L) :=
  LinearMap.tensorProduct A K L L ∘ₗ (LieAlgebra.ad A L : L →ₗ[A] End A L).baseChange K

/-- If all products of `N` endomorphisms `ad(x)` are zero, then `ad(z)` is nilpotent for every `z` after extension to a
field. -/
lemma isNilpotent_adBaseChange {N : ℕ} (hN : adSpan A L ^ N = ⊥) (z : K ⊗[A] L) :
    IsNilpotent (adBaseChange K z) := by
  let f : End A L →ₐ[A] End K (K ⊗[A] L) := Module.End.baseChangeHom A K L
  let E : Submodule K (End K (K ⊗[A] L)) := Submodule.span K (f '' (adSpan A L : Set (End A L)))
  have hz : adBaseChange K z ∈ E := by
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact E.zero_mem
    | tmul a x =>
      have e : adBaseChange K (a ⊗ₜ[A] x) = a • f (LieAlgebra.ad A L x) := by
        rw [adBaseChange, LinearMap.comp_apply, LinearMap.baseChange_tmul]
        rfl
      rw [e]
      exact E.smul_mem a (Submodule.subset_span ⟨_, ad_mem_adSpan x, rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact E.add_mem hx hy
  have hE : E ^ N ≤ ⊥ := by
    rw [Submodule.span_pow, Submodule.span_le]
    intro w hw
    rw [← Set.image_pow] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have h₀ : (adSpan A L : Set (End A L)) ^ N ⊆ ((adSpan A L ^ N : Submodule A (End A L)) : Set (End A L)) :=
      Submodule.pow_subset_pow _
    have h₁ : v ∈ adSpan A L ^ N := h₀ hv
    rw [hN, Submodule.mem_bot] at h₁
    rw [h₁, map_zero]
    exact Submodule.zero_mem _
  exact ⟨N, (Submodule.mem_bot K).mp (hE (Submodule.pow_mem_pow E hz N))⟩

end Converse

/-- XIV 2.3, second half: over a reduced ring, a free Lie algebra with nilpotent fibres is strictly nilpotent. -/
theorem isStrictlyNilpotent_of_fibres [IsReduced A] [Module.Free A L] [Module.Finite A L] (b : Basis ι A L)
    (h : ∀ (s : Ideal A) [s.IsPrime], LieRing.IsNilpotent (s.ResidueField ⊗[A] L)) : IsStrictlyNilpotent b := by
  obtain ⟨N, hN⟩ := exists_adSpan_pow_eq_bot h
  ext k m
  -- the coefficients are equal in all algebraically closed fields over `A`
  refine sub_eq_zero.mp (IsReduced.eq_zero _ (mem_nilradical.mp ?_))
  rw [nilradical_eq_sInf, Submodule.mem_sInf]
  intro (s : Ideal A) (hs : s.IsPrime)
  let K := AlgebraicClosure s.ResidueField
  have hK : (killingPolynomial b).map (MvPolynomial.map (algebraMap A K)) = Polynomial.X ^ finrank A L := by
    have hnt : Nontrivial A := ⟨⟨0, 1, fun e ↦ hs.ne_top ((Ideal.eq_top_iff_one s).mpr (e ▸ s.zero_mem))⟩⟩
    have h₁ : (adBaseChange K (A := A) (L := L)).polyCharpoly (Algebra.TensorProduct.basis K b) =
        (killingPolynomial b).map (MvPolynomial.map (algebraMap A K)) :=
      LinearMap.polyCharpoly_baseChange (LieAlgebra.ad A L : L →ₗ[A] End A L) b K
    rw [← h₁]
    ext1 j
    refine MvPolynomial.funext fun v ↦ ?_
    have h₂ := LinearMap.polyCharpoly_coeff_eval (adBaseChange K (A := A) (L := L)) (Algebra.TensorProduct.basis K b)
      ((Algebra.TensorProduct.basis K b).equivFun.symm v) j
    have h₃ : ((Algebra.TensorProduct.basis K b).repr ((Algebra.TensorProduct.basis K b).equivFun.symm v) : ι → K) = v :=
      (Algebra.TensorProduct.basis K b).equivFun.apply_symm_apply v
    rw [h₃, (isNilpotent_adBaseChange K hN _).charpoly_eq_X_pow_finrank, finrank_baseChange] at h₂
    rw [h₂, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have h₄ := congrArg (fun P : Polynomial (MvPolynomial ι K) ↦ (P.coeff k).coeff m) hK
  simp only [Polynomial.coeff_map, MvPolynomial.coeff_map] at h₄
  have h₅ : ((Polynomial.X ^ finrank A L : Polynomial (MvPolynomial ι K)).coeff k).coeff m =
      algebraMap A K (((Polynomial.X ^ finrank A L : Polynomial (MvPolynomial ι A)).coeff k).coeff m) := by
    rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    split_ifs
    · rw [MvPolynomial.coeff_one, MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp
  rw [h₅, ← sub_eq_zero, ← map_sub, IsScalarTower.algebraMap_apply A s.ResidueField K,
    map_eq_zero_iff _ (algebraMap s.ResidueField K).injective] at h₄
  rwa [Ideal.algebraMap_residueField_eq_zero] at h₄

end SGA.SGA3.ExposeXIV
