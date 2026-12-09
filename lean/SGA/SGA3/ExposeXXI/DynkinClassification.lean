/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.RootSystem.CartanClassificationExistence
import SGA.SGA3.ExposeXXI.CartanMatrices
import SGA.SGA3.ExposeXXI.Decomposition
import SGA.SGA3.ExposeXXI.InducedData

/-!
# SGA 3, Exposé XXI, 7.4.6: the classification of root data

* `isFiniteCartan_cartan`: the matrix of a system of simple roots is a Cartan matrix (mathlib's `Matrix.IsFiniteCartan`).
* 7.4.6, the list: `isListed_cartan`. The matrix of an irreducible reduced root datum has one of the types `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `C_n`
  (`n ≥ 3`), `D_n` (`n ≥ 4`), `E_6`, `E_7`, `E_8`, `F_4`, `G_2`.
* 7.3.5 and 7.4.6, existence: `exists_adjoint_of_isFiniteCartan`, `exists_simplyConnected_of_isFiniteCartan`. Every Cartan matrix is the matrix of a reduced
  adjoint root datum, and of a reduced simply connected one. SGA says in 7.3.5 that this is not easy without the classification. Our proof does not use it
  (`CartanRoots.nonneg_or_nonpos`).
* `exists_simplyConnected_of_isListed`: so every type of the list occurs.

The groups `E_Δ` of the list: for a reduced adjoint datum `E_Δ` is the group of symmetries of
the Cartan matrix (`mem_autGroup_iff_cartan`, `DynkinAutomorphisms`). They are computed for
`G₂`, `F₄`, `D₄` (`DynkinAutomorphismList`); the other types are missing.
-/

open Set Matrix

namespace SGA.SGA3.ExposeXXI

section List

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'} [Finite ι]

/-- XXI.7.3.1: the matrix of a system of simple roots is a Cartan matrix. -/
theorem isFiniteCartan_cartan [DecidableEq ι] (b : P.Base) : (cartan b).IsFiniteCartan := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨cartan_self b, fun i j ↦ cartan_nonpos b, cartan_eq_zero_iff b, fun i ↦ P.RootForm (P.root i.1) (P.root i.1), fun i ↦ ell_root_pos P i.1, ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j ↦ ?_) fun x hx ↦ ?_
  · rw [conjTranspose_apply, diagonal_mul, diagonal_mul, star_trivial]
    exact ell_mul_cartan_symm b j i
  · rw [star_trivial]
    let y : M := ∑ i, x i • P.root i.1
    have h1 : x ⬝ᵥ (diagonal (fun i : b.support ↦ P.RootForm (P.root i.1) (P.root i.1)) * cartan b) *ᵥ x = 2 * P.RootForm y y := by
      change _ = 2 * P.RootForm (∑ i, x i • P.root i.1) (∑ i, x i • P.root i.1)
      simp only [dotProduct, mulVec, diagonal_mul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [ell_mul_cartan]
      ring
    have hy : y ∈ P.rootSpan ℤ := sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
    have hy0 : y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndepOn_root x h0 i)
    have h2 : 0 ≤ P.RootForm y y := ell_nonneg P y
    have h3 : P.RootForm y y ≠ 0 := fun h0 ↦ hy0 (P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hy h0)
    rw [h1]
    omega

/-- XXI.7.1.3 (i) ⇒ (ii), for the matrix: the matrix of an irreducible reduced root datum is connected. -/
theorem isConn_cartan [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] (b : P.Base) (hP : IsIrreducibleDatum P) : CartanRoots.IsConn (cartan b) := by
  intro s hs
  have h : ∀ s t : Set ι, s ∪ t = b.support → Disjoint s t → (∀ i ∈ s, ∀ j ∈ t, P.pairing i j = 0) → s = ∅ ∨ t = ∅ :=
    ((isIrreducible_tfae b).out 1 2).mp hP
  have h2 : (Subtype.val '' s ∪ Subtype.val '' sᶜ : Set ι) = b.support := by
    rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  have h3 : ∀ i ∈ Subtype.val '' s, ∀ j ∈ Subtype.val '' sᶜ, P.pairing i j = 0 := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact (cartan_eq_zero_iff b i j).mp (hs i hi j hj)
  rcases h _ _ h2 ((disjoint_image_iff Subtype.val_injective).mpr disjoint_compl_right) h3 with h1 | h1
  · exact Or.inl (image_eq_empty.mp h1)
  · exact Or.inr (compl_empty_iff.mp (image_eq_empty.mp h1))

/-- XXI.7.4.6: the Cartan matrix of an irreducible reduced root datum has one of the types `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `C_n` (`n ≥ 3`), `D_n`
(`n ≥ 4`), `E_6`, `E_7`, `E_8`, `F_4`, `G_2`. The matrices are mathlib's, with `a_{α, β} = (α^*, β)` in row `α` and column `β`. SGA states this for the
Dynkin diagrams, which are the same data by 7.4.3. -/
theorem isListed_cartan [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Nonempty ι] (b : P.Base) (hP : IsIrreducibleDatum P) :
    CartanRoots.IsListed (cartan b) := by
  classical
  have : Nonempty b.support := b.support_nonempty.to_subtype
  exact CartanRoots.isListed_of_isFiniteCartan (isFiniteCartan_cartan b) (isConn_cartan b hP)

end List

section Existence

universe u

variable {Δ : Type u} [Fintype Δ] [DecidableEq Δ] {A : Matrix Δ Δ ℤ}

/-- The numbering of the simple roots by `Δ`. -/
noncomputable def simpleEquiv (hA : A.IsFiniteCartan) : Δ ≃ (CartanRoots.base hA).support :=
  Equiv.ofBijective (fun i ↦ ⟨CartanRoots.simpleRoot hA i, (CartanRoots.mem_support_base hA _).mpr ⟨i, rfl⟩⟩)
    ⟨fun i j h ↦ CartanRoots.simpleRoot_injective hA (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨i, hi⟩ := (CartanRoots.mem_support_base hA x.1).mp x.2
      exact ⟨i, Subtype.ext hi⟩⟩

lemma cartan_simpleEquiv (hA : A.IsFiniteCartan) (i j : Δ) : cartan (CartanRoots.base hA) (simpleEquiv hA i) (simpleEquiv hA j) = A i j :=
  CartanRoots.pairing_simple hA i j

/-- XXI.7.3.5, 7.4.6: every Cartan matrix is the matrix of a system of simple roots of a reduced adjoint root datum. -/
theorem exists_adjoint_of_isFiniteCartan (hA : A.IsFiniteCartan) : ∃ (R : Type u) (_ : Finite R) (P : RootDatum R (Δ → ℤ) (Module.Dual ℤ (Δ → ℤ)))
    (b : P.Base) (u : Δ ≃ b.support), P.IsReduced ∧ IsAdjoint P ∧ ∀ i j, cartan b (u i) (u j) = A i j :=
  have h : IsAdjoint (CartanRoots.rootDatum hA) := CartanRoots.rootSpan_eq_top hA
  ⟨CartanRoots.roots hA, inferInstance, CartanRoots.rootDatum hA, CartanRoots.base hA, simpleEquiv hA, CartanRoots.isReduced hA, h,
    cartan_simpleEquiv hA⟩

/-- The transpose of a Cartan matrix is a Cartan matrix. -/
theorem isFiniteCartan_transpose (hA : A.IsFiniteCartan) : Aᵀ.IsFiniteCartan := by
  classical
  have h1 := isFiniteCartan_cartan (CartanRoots.base hA).flip
  have h2 : Aᵀ = (cartan (CartanRoots.base hA).flip).submatrix (simpleEquiv hA) (simpleEquiv hA) := by
    ext i j
    exact (cartan_simpleEquiv hA j i).symm
  rw [h2]
  exact CartanRoots.isFiniteCartan_submatrix h1 (simpleEquiv hA).injective

/-- XXI.7.3.5, 7.4.6: every Cartan matrix is the matrix of a system of simple roots of a reduced simply connected root datum. -/
theorem exists_simplyConnected_of_isFiniteCartan (hA : A.IsFiniteCartan) : ∃ (R : Type u) (_ : Finite R)
    (P : RootDatum R (Module.Dual ℤ (Δ → ℤ)) (Δ → ℤ)) (b : P.Base) (u : Δ ≃ b.support), P.IsReduced ∧ IsSimplyConnected P ∧
      ∀ i j, cartan b (u i) (u j) = A i j := by
  obtain ⟨R, hR, P, b, u, h1, h2, h3⟩ := exists_adjoint_of_isFiniteCartan (isFiniteCartan_transpose hA)
  have h4 : P.flip.IsReduced := inferInstance
  exact ⟨R, hR, P.flip, b.flip, u, h4, h2, fun i j ↦ h3 j i⟩

/-- XXI.7.4.6: every type of the list occurs. -/
theorem exists_simplyConnected_of_isListed (hA : CartanRoots.IsListed A) : ∃ (R : Type u) (_ : Finite R)
    (P : RootDatum R (Module.Dual ℤ (Δ → ℤ)) (Δ → ℤ)) (b : P.Base) (u : Δ ≃ b.support), P.IsReduced ∧ IsSimplyConnected P ∧
      ∀ i j, cartan b (u i) (u j) = A i j :=
  exists_simplyConnected_of_isFiniteCartan hA.isFiniteCartan

end Existence

end SGA.SGA3.ExposeXXI
