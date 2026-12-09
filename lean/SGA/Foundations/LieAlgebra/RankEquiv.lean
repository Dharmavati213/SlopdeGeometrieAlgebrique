/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.Rank


/-!
# The rank of a Lie algebra under isomorphisms

mathlib defines the rank of a Lie algebra `L` (free of finite rank over `R`) and its regular
elements through the polynomial `polyCharpoly` of the adjoint representation in a basis. Here:

* `SGA.Foundations.polyCharpolyAux_conj`: this polynomial does not change when the representation
  is transported along linear isomorphisms (with the transported bases); so neither do `nilRank`
  (`nilRank_conj`) nor the regular elements (`isNilRegular_conj_iff`);
* `LieAlgebra.rank_eq_of_lieEquiv`, `LieAlgebra.isRegular_lieEquiv_iff`: an isomorphism of Lie
  algebras preserves the rank and the regular elements.

Used for SGA 3 XIV 2.5 (regular sections are stable under base change).
-/

open Module LinearMap

namespace SGA.Foundations

variable {R L M L' M' : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup L'] [Module R L'] [AddCommGroup M'] [Module R M']
  {ι ιM : Type*} [Fintype ι] [Fintype ιM] [DecidableEq ι] [DecidableEq ιM]

/-- The polynomial `polyCharpolyAux` does not change when `φ` is transported along linear
isomorphisms `e : L ≃ L'`, `e' : M ≃ M'` (with the transported bases). -/
lemma polyCharpolyAux_conj (φ : L →ₗ[R] Module.End R M) (φ' : L' →ₗ[R] Module.End R M')
    (e : L ≃ₗ[R] L') (e' : M ≃ₗ[R] M') (h : ∀ x m, φ' (e x) (e' m) = e' (φ x m))
    (b : Basis ι R L) (bₘ : Basis ιM R M) :
    φ'.polyCharpolyAux (b.map e) (bₘ.map e') = φ.polyCharpolyAux b bₘ := by
  unfold LinearMap.polyCharpolyAux
  congr 3
  funext ij
  unfold LinearMap.toMvPolynomial
  congr 1
  ext kl k
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, Basis.end_repr_apply,
    Basis.end_repr_apply]
  congr 2
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, h, Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

variable [Module.Free R L] [Module.Finite R L] [Module.Free R M] [Module.Finite R M]
  [Module.Free R L'] [Module.Finite R L'] [Module.Free R M'] [Module.Finite R M']

/-- `nilRank` does not change when `φ` is transported along linear isomorphisms. -/
lemma nilRank_conj [Nontrivial R] (φ : L →ₗ[R] Module.End R M) (φ' : L' →ₗ[R] Module.End R M')
    (e : L ≃ₗ[R] L') (e' : M ≃ₗ[R] M') (h : ∀ x m, φ' (e x) (e' m) = e' (φ x m)) :
    φ'.nilRank = φ.nilRank := by
  classical
  let b := Free.chooseBasis R L
  let bₘ := Free.chooseBasis R M
  rw [nilRank_eq_polyCharpoly_natTrailingDegree φ' (b.map e),
    nilRank_eq_polyCharpoly_natTrailingDegree φ b,
    polyCharpoly_eq_of_basis φ' (b.map e) (bₘ.map e'), polyCharpoly_eq_of_basis φ b bₘ]
  have := polyCharpolyAux_conj φ φ' e e' h b bₘ
  unfold LinearMap.polyCharpolyAux at this
  rw [this]

/-- Regular elements correspond under the transport of `φ` along linear isomorphisms. -/
lemma isNilRegular_conj_iff [Nontrivial R] (φ : L →ₗ[R] Module.End R M)
    (φ' : L' →ₗ[R] Module.End R M') (e : L ≃ₗ[R] L') (e' : M ≃ₗ[R] M')
    (h : ∀ x m, φ' (e x) (e' m) = e' (φ x m)) (x : L) :
    φ'.IsNilRegular (e x) ↔ φ.IsNilRegular x := by
  classical
  let b := Free.chooseBasis R L
  let bₘ := Free.chooseBasis R M
  rw [isNilRegular_iff_coeff_polyCharpoly_nilRank_ne_zero φ' (b.map e),
    isNilRegular_iff_coeff_polyCharpoly_nilRank_ne_zero φ b, nilRank_conj φ φ' e e' h,
    polyCharpoly_eq_of_basis φ' (b.map e) (bₘ.map e'), polyCharpoly_eq_of_basis φ b bₘ]
  have := polyCharpolyAux_conj φ φ' e e' h b bₘ
  unfold LinearMap.polyCharpolyAux at this
  rw [this, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end SGA.Foundations

namespace LieAlgebra

variable {R L L' : Type*} [CommRing R] [Nontrivial R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [Module.Free R L] [Module.Finite R L] [Module.Free R L']
  [Module.Finite R L']

/-- The rank of a Lie algebra does not change under an isomorphism. -/
lemma rank_eq_of_lieEquiv (e : L ≃ₗ⁅R⁆ L') : rank R L' = rank R L :=
  SGA.Foundations.nilRank_conj _ _ e.toLinearEquiv e.toLinearEquiv fun x m ↦ (e.map_lie x m).symm

/-- An isomorphism of Lie algebras maps the regular elements to the regular elements. -/
lemma isRegular_lieEquiv_iff (e : L ≃ₗ⁅R⁆ L') (x : L) : IsRegular R (e x) ↔ IsRegular R x :=
  SGA.Foundations.isNilRegular_conj_iff _ _ e.toLinearEquiv e.toLinearEquiv
    (fun x m ↦ (e.map_lie x m).symm) x

end LieAlgebra
