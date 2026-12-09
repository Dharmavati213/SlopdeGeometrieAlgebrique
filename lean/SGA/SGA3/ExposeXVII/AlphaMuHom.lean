/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.AdditiveLieAlgebra

/-!
# SGA 3, Exposé XVII, 7.2.2 ii): a homomorphism `α_p → μ_p` over `k[ε]`

Over a field, there is no nontrivial homomorphism from a unipotent group to a group of
multiplicative type (XVII 2.4). Over a base with nilpotents there can be one: SGA uses this to see
that the unipotent part of `U × M` is not a characteristic subgroup.

* `exists_bialgHom_alphaP_ne`: over a ring `R` of characteristic `p` with `ε ≠ 0`, `ε² = 0`, the
  map `R[ℤ/p] → R[X] / (X ^ p)`, `[n] ↦ 1 + n ε X` (`alphaMuChar`), is a homomorphism of bialgebras,
  that is, a homomorphism `α_p → μ_p = D(ℤ/p)`, and it is not the trivial one.

The automorphism `(u, m) ↦ (u, h(u) m)` of `U × M` is in `AlphaMuAutomorphism`.
-/

open Polynomial Coalgebra TensorProduct Bialgebra

namespace SGA.SGA3.ExposeXVII

attribute [local instance] gaBialgebra isCoideal_span_X_pow

variable (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] {ε : R}

/-- The class of `X` in `R[X] / (X ^ p)`. -/
noncomputable abbrev alphaX : AlphaP R p := Ideal.Quotient.mk _ X

variable {R} in
/-- The character `n ↦ 1 + n ε X` of `ℤ/p` with values in `R[X] / (X ^ p)`, when `ε ^ 2 = 0`. -/
noncomputable def alphaMuChar (hε : ε * ε = 0) : Multiplicative (ZMod p) →* AlphaP R p where
  toFun n := 1 + algebraMap R _ (ZMod.castHom (dvd_refl p) R (Multiplicative.toAdd n) * ε) *
    alphaX R p
  map_one' := by simp
  map_mul' a b := by
    have h0 : algebraMap R (AlphaP R p) (ZMod.castHom (dvd_refl p) R (Multiplicative.toAdd a)) *
        algebraMap R (AlphaP R p) ε *
          (algebraMap R (AlphaP R p) (ZMod.castHom (dvd_refl p) R (Multiplicative.toAdd b)) *
            algebraMap R (AlphaP R p) ε) = 0 := by
      rw [← map_mul, ← map_mul, ← map_mul, show ∀ x y : R, x * ε * (y * ε) = (x * y) * (ε * ε)
        from fun x y ↦ by ring, hε, mul_zero, map_zero]
    simp only [toAdd_mul, map_add, add_mul, map_mul]
    linear_combination (-(alphaX R p) ^ 2) * h0

omit hp [CharP R p] in
/-- `r X = 0` in `R[X] / (X ^ p)` only for `r = 0` (here `p ≥ 2`). -/
lemma eq_zero_of_smul_alphaX (hp2 : 2 ≤ p) {r : R} (hr : r • alphaX R p = 0) : r = 0 := by
  have hmem : C r * X ∈ Ideal.span {(X : R[X]) ^ p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.smul_eq_C_mul]
    exact hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have := congrArg (fun f : R[X] ↦ f.coeff 1) hc
  simp only [coeff_mul_X_pow', coeff_C_mul_X, ite_eq_right (show ¬ p ≤ 1 by omega)] at this
  simpa using this.symm

variable {R} in
lemma alphaMuChar_apply (hε : ε * ε = 0) (n : ZMod p) :
    alphaMuChar p hε (Multiplicative.ofAdd n) =
      1 + (ZMod.castHom (dvd_refl p) R n * ε) • alphaX R p := by
  rw [Algebra.smul_def]
  rfl

variable {R} in
/-- **XVII 7.2.2 ii)**: over a ring `R` of characteristic `p` with an element `ε ≠ 0`, `ε² = 0`
(for instance `k[ε]`), there is a nontrivial homomorphism `α_p → μ_p` from a unipotent group to a
group of multiplicative type: on the algebras `R[ℤ/p] → R[X] / (X ^ p)`, `[n] ↦ 1 + n ε X`. Over a
field there is none (XVII 2.4). SGA uses it to see that the unipotent part `U` of `U × M` is not a
characteristic subgroup: `(u, m) ↦ (u, h(u) m)` is an automorphism that moves it. -/
theorem exists_bialgHom_alphaP_ne (hε : ε * ε = 0) (hε0 : ε ≠ 0) :
    ∃ φ : AddMonoidAlgebra R (ZMod p) →ₐc[R] AlphaP R p,
      (φ : AddMonoidAlgebra R (ZMod p) →ₐ[R] AlphaP R p) ≠
        (Algebra.ofId R (AlphaP R p)).comp (counitAlgHom R (AddMonoidAlgebra R (ZMod p))) := by
  let φ₀ : AddMonoidAlgebra R (ZMod p) →ₐ[R] AlphaP R p :=
    AddMonoidAlgebra.lift R (AlphaP R p) (ZMod p) (alphaMuChar p hε)
  have hφ₀ (n : ZMod p) : φ₀ (AddMonoidAlgebra.single n 1) =
      1 + (ZMod.castHom (dvd_refl p) R n * ε) • alphaX R p := by
    simp [φ₀, alphaMuChar_apply]
  have hcomul (a : R) (ha : a * a = 0) :
      comul (R := R) (1 + a • alphaX R p) =
        (1 + a • alphaX R p) ⊗ₜ[R] (1 + a • alphaX R p) := by
    have e : (1 + a • alphaX R p : AlphaP R p) = Ideal.Quotient.mk _ (1 + a • X) := by
      change _ = Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p}) (1 + a • X)
      rw [map_add, map_one, map_smul]
      rfl
    conv_lhs => rw [e, Bialgebra.Quotient.comul_mk, ← Bialgebra.comulAlgHom_apply, map_add,
      map_one, map_smul, Bialgebra.comulAlgHom_apply, ga_comul_X]
    simp only [map_add, map_smul, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, map_one]
    simp only [alphaX, add_tmul, tmul_add, ← smul_tmul', tmul_smul, smul_add, smul_smul, ha,
      zero_smul, add_zero]
    abel
  have hc (n : ZMod p) : (ZMod.castHom (dvd_refl p) R n * ε) *
      (ZMod.castHom (dvd_refl p) R n * ε) = 0 := by
    linear_combination (ZMod.castHom (dvd_refl p) R n) ^ 2 * hε
  refine ⟨BialgHom.ofAlgHom φ₀
    (AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _))
    (AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)), fun h ↦ hε0 ?_⟩
  · rw [AlgHom.comp_apply, hφ₀, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
      map_add, Bialgebra.counit_one, map_smul, Bialgebra.Quotient.counit_mk, ga_counit, eval_X,
      smul_zero, add_zero, AddMonoidAlgebra.counit_single, Bialgebra.counit_one]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply,
      Algebra.TensorProduct.map_tmul, hφ₀, hcomul _ (hc n)]
  · have := congrArg (fun f ↦ f (AddMonoidAlgebra.single 1 1)) h
    simp only [BialgHom.coe_toAlgHom, AlgHom.comp_apply, Algebra.ofId_apply,
      Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single] at this
    change φ₀ _ = 1 at this
    rw [hφ₀, map_one, one_mul, add_eq_left] at this
    exact eq_zero_of_smul_alphaX R p hp.out.two_le this

end SGA.SGA3.ExposeXVII
