/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.MultiplicativeLieAlgebra
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.Data.Nat.Choose.Dvd


/-!
# SGA 3, Exposé XVII, B.2.1 (i): the Lie algebras of `𝔾_a` and `α_p`

`𝔾_a` over `Spec R` is `Spec R[X]` with `X` primitive (`gaBialgebra`, a local instance: mathlib
has no bialgebra structure on `R[X]`), and `α_p = Spec R[X] / (X ^ p)` in characteristic `p`. The
Lie algebra over the base is the module of derivations at the unit (`pointDerivations`), and the
symbolic `p`-th power is the convolution power (VII_A 6.1, `pointDerivation_pow`).

* `gaPointDerivationsEquiv`: `Lie(𝔾_a)` is free of rank one, with basis `gaDerivation`,
  `f ↦ f'(0)`; `convPow_gaDerivation`: in characteristic `p` it satisfies `X^(p) = 0`
  (`convPow_gaDerivation_X_pow`: the `k`-th convolution power sends `X ^ n` to `k!` if `n = k`
  and to `0` otherwise).
* `isCoideal_span_X_pow`: in characteristic `p`, `X ^ p` is primitive, so `α_p` is a subgroup of
  `𝔾_a`; `alphaPointDerivationsEquiv`: `Lie(α_p)` is free of rank one, `convPow_alphaDerivation`:
  its generator satisfies `X^(p) = 0`, and `bijective_comp_mk`: `Lie(α_p) = Lie(𝔾_a)`.
-/

open Polynomial Coalgebra TensorProduct WithConv Bialgebra

namespace SGA.SGA3.ExposeXVII

variable (R : Type*) [CommRing R]

/-- The bialgebra of `𝔾_a = Spec R[X]`: `X` is primitive, `Δ X = X ⊗ 1 + 1 ⊗ X`, `ε X = 0`. -/
noncomputable abbrev gaBialgebra : Bialgebra R R[X] :=
  Bialgebra.ofAlgHom (aeval (X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X)) (aeval 0)
    (Polynomial.algHom_ext (by simp [tmul_add, add_tmul, add_assoc, Algebra.TensorProduct.one_def]))
    (Polynomial.algHom_ext (by simp))
    (Polynomial.algHom_ext (by simp))

attribute [local instance] gaBialgebra

variable {R}

lemma ga_comul_X : comul (R := R) (X : R[X]) = X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X := by
  change aeval (X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X) (X : R[X]) = _
  simp

lemma ga_counit (f : R[X]) : counit (R := R) f = f.eval 0 := by
  change aeval (0 : R) f = _
  simp [coe_aeval_eq_eval]

lemma ga_comul_X_pow (n : ℕ) : comul (R := R) ((X : R[X]) ^ n) =
    ∑ j ∈ Finset.range (n + 1), n.choose j • (((X : R[X]) ^ j) ⊗ₜ[R] ((X : R[X]) ^ (n - j))) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, ga_comul_X,
    (Commute.all _ _).add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm, nsmul_eq_mul]

/-- Convolution on `R[X]`, on `X ^ n`: `(f * g)(X ^ n) = ∑ C(n, j) f(X ^ j) g(X ^ (n - j))`. -/
lemma convMul_apply_X_pow (f g : R[X] →ₗ[R] R) (n : ℕ) :
    (toConv f * toConv g).ofConv ((X : R[X]) ^ n) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (f (X ^ j) * g (X ^ (n - j))) := by
  rw [LinearMap.convMul_def]
  simp only [LinearMap.comp_apply, ga_comul_X_pow, map_sum, map_nsmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  simp only [nsmul_eq_mul]

variable (R) in
/-- The derivation `f ↦ f'(0)` at the unit of `R[X]`: the canonical generator of `Lie(𝔾_a)`. -/
noncomputable def gaDerivation : R[X] →ₗ[R] R := lcoeff R 1

lemma gaDerivation_X_pow (n : ℕ) : gaDerivation R ((X : R[X]) ^ n) = if n = 1 then 1 else 0 := by
  simp [gaDerivation, coeff_X_pow, eq_comm]

/-- The convolution powers of `D = d/dX|₀`: `D^k (X ^ n) = k!` if `n = k`, `0` otherwise. -/
lemma convPow_gaDerivation_X_pow (k n : ℕ) :
    ((toConv (gaDerivation R)) ^ k).ofConv ((X : R[X]) ^ n) =
      if n = k then (k.factorial : R) else 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, LinearMap.convOne_def]
    simp [ga_counit, zero_pow_eq]
  | succ k ih =>
    rw [pow_succ, convMul_apply_X_pow]
    simp only [ih, gaDerivation_X_pow]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [ite_eq_right hj, zero_mul, mul_zero])
      (fun hk ↦ by
        have : n - k ≠ 1 := by
          have := Finset.mem_range.not.1 hk
          omega
        simp [this]), ite_eq_left rfl]
    by_cases hn : n = k + 1
    · subst hn
      rw [ite_eq_left (by omega), ite_eq_left rfl, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hn, mul_zero, mul_zero]

/-- **XVII B.2.1 (i)**, on the Hopf algebra of `𝔾_a`: in characteristic `p`, the canonical
generator `X = d/dX|₀` of `Lie(𝔾_a)` satisfies `X^(p) = 0` (the `p`-th convolution power, VII_A
6.1, is `f ↦ p! · coeff_p f`). -/
theorem convPow_gaDerivation (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    (toConv (gaDerivation R)) ^ p = 0 := by
  have h : ((toConv (gaDerivation R)) ^ p).ofConv = 0 := by
    refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun r ↦ ?_
    have e : monomial n r = r • (X : R[X]) ^ n := by rw [smul_X_eq_monomial]
    simp only [LinearMap.comp_apply, e, map_smul, convPow_gaDerivation_X_pow,
      LinearMap.zero_apply]
    split_ifs with hn
    · rw [(CharP.cast_eq_zero_iff R p _).2 (Nat.dvd_factorial hp.out.pos le_rfl), smul_zero]
    · rw [smul_zero]
  exact congrArg toConv h

/-- `d/dX|₀` is a derivation at the unit of `R[X]`. -/
theorem gaDerivation_mem : gaDerivation R ∈ pointDerivations R R[X] R := by
  intro a b
  simp only [gaDerivation, lcoeff_apply, ga_counit, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_mul, ← coeff_zero_eq_eval_zero]
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton]
  simp
  ring

/-- A derivation at the unit of `R[X]` is determined by its value on `X`. -/
theorem eq_smul_gaDerivation {D : R[X] →ₗ[R] R} (hD : D ∈ pointDerivations R R[X] R) :
    D = D X • gaDerivation R := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, ga_counit, eval_one, Algebra.algebraMap_self, RingHom.id_apply,
      one_mul] at this
    linear_combination -this
  have hX : ∀ n : ℕ, D ((X : R[X]) ^ n) = if n = 1 then D X else 0 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, hD, ih]
      simp only [ga_counit, eval_pow, eval_X, Algebra.algebraMap_self, RingHom.id_apply]
      rcases n with _ | n <;> simp
  refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun r ↦ ?_
  have e : monomial n r = r • (X : R[X]) ^ n := by rw [smul_X_eq_monomial]
  simp only [LinearMap.comp_apply, e, map_smul, hX, LinearMap.smul_apply, gaDerivation_X_pow,
    smul_eq_mul]
  split_ifs <;> ring

variable (R) in
/-- **XVII B.2.1 (i)**: `Lie(𝔾_a)` is free of rank one over `R`, with basis `d/dX|₀`: `D ↦ D(X)`. -/
noncomputable def gaPointDerivationsEquiv : pointDerivations R R[X] R ≃ₗ[R] R where
  toFun D := D.1 X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := r • ⟨gaDerivation R, gaDerivation_mem⟩
  left_inv D := Subtype.ext (eq_smul_gaDerivation D.2).symm
  right_inv r := by
    change r * gaDerivation R X = r
    simp [gaDerivation]

/-- Convolution powers commute with precomposition by a coalgebra map. -/
lemma convPow_comp_coalgHom {A B C : Type*} [CommRing A] [Algebra R A] [AddCommGroup B]
    [Module R B] [Coalgebra R B] [AddCommGroup C] [Module R C] [Coalgebra R C]
    (f : C →ₗ[R] A) (h : B →ₗc[R] C) (k : ℕ) :
    ((toConv f) ^ k).ofConv ∘ₗ h.toLinearMap = ((toConv (f ∘ₗ h.toLinearMap)) ^ k).ofConv := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, LinearMap.convOne_def, LinearMap.convOne_def]
    refine LinearMap.ext fun x ↦ ?_
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, LinearMap.convMul_comp_coalgHom_distrib, ih]

section AlphaP

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- In characteristic `p`, `X ^ p` is primitive. -/
lemma ga_comul_X_pow_char :
    comul (R := R) ((X : R[X]) ^ p) = (X ^ p) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (X ^ p) := by
  rw [ga_comul_X_pow]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp [add_comm]
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    have h1 : ((q + 1).choose (j + 1) : R) = 0 :=
      (CharP.cast_eq_zero_iff R (q + 1) _).2
        (Nat.Prime.dvd_choose_self hp.out (by omega) (by omega))
    rw [← Nat.cast_smul_eq_nsmul R, h1, zero_smul]

/-- In characteristic `p`, the ideal `(X ^ p)` is a coideal: `α_p ⊂ 𝔾_a` is a subgroup. -/
theorem isCoideal_span_X_pow : ((Ideal.span {(X : R[X]) ^ p}).restrictScalars R).IsCoideal where
  counit_eq_zero x hx := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [ga_counit, eval_mul, eval_pow, eval_X, zero_pow hp.out.ne_zero, mul_zero]
  map_mkQ_comul_eq_zero x hx := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    let φ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p}))
      (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p}))
    change φ (comul (R := R) (c * X ^ p)) = 0
    have h0 : Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p}) (X ^ p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Bialgebra.comul_mul, map_mul, ga_comul_X_pow_char, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, h0, zero_tmul, tmul_zero,
      add_zero, mul_zero]

attribute [local instance] isCoideal_span_X_pow

variable (R) in
/-- The algebra of `α_p = Spec R[X] / (X ^ p)`, with the bialgebra structure of a quotient of
`𝔾_a`. -/
abbrev AlphaP := R[X] ⧸ Ideal.span {(X : R[X]) ^ p}

omit [CharP R p] in
lemma gaDerivation_span_X_pow_le :
    (Ideal.span {(X : R[X]) ^ p}).restrictScalars R ≤ LinearMap.ker (gaDerivation R) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [LinearMap.mem_ker, gaDerivation, lcoeff_apply, coeff_mul_X_pow',
    ite_eq_right (by have := hp.out.two_le; omega)]

variable (R) in
/-- The canonical generator of `Lie(α_p)`: `d/dX|₀` on `R[X] / (X ^ p)`. -/
noncomputable def alphaDerivation : AlphaP R p →ₗ[R] R :=
  ((Ideal.span {(X : R[X]) ^ p}).restrictScalars R).liftQ (gaDerivation R)
      (gaDerivation_span_X_pow_le p) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {(X : R[X]) ^ p})).symm.toLinearMap

omit [CharP R p] in
lemma alphaDerivation_mk (f : R[X]) :
    alphaDerivation R p (Ideal.Quotient.mk _ f) = gaDerivation R f := rfl

/-- The map `Lie(α_p) → Lie(𝔾_a)`: composition with `R[X] → R[X] / (X ^ p)`. -/
lemma comp_mk_mem {D : AlphaP R p →ₗ[R] R} (hD : D ∈ pointDerivations R (AlphaP R p) R) :
    D ∘ₗ (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p})).toLinearMap ∈
      pointDerivations R R[X] R := by
  intro a b
  have := hD (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b)
  simpa [← map_mul] using this

lemma alphaDerivation_mem : alphaDerivation R p ∈ pointDerivations R (AlphaP R p) R := by
  intro a b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, alphaDerivation_mk, alphaDerivation_mk, alphaDerivation_mk,
    Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
  exact gaDerivation_mem a b

omit hp [CharP R p] in
lemma linearMap_ext_mk {f g : AlphaP R p →ₗ[R] R}
    (h : f ∘ₗ (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p})).toLinearMap =
      g ∘ₗ (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p})).toLinearMap) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact LinearMap.congr_fun h x

variable (R) in
/-- **XVII B.2.1 (i)**: `Lie(α_p)` is free of rank one over `R`, with basis `d/dX|₀`. -/
noncomputable def alphaPointDerivationsEquiv : pointDerivations R (AlphaP R p) R ≃ₗ[R] R where
  toFun D := D.1 (Ideal.Quotient.mk _ X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := r • ⟨alphaDerivation R p, alphaDerivation_mem p⟩
  left_inv D := by
    refine Subtype.ext (linearMap_ext_mk p ?_)
    have h := eq_smul_gaDerivation (comp_mk_mem p D.2)
    change _ = D.1 ∘ₗ _
    rw [h]
    rfl
  right_inv r := by
    change r * alphaDerivation R p (Ideal.Quotient.mk _ X) = r
    simp [alphaDerivation_mk, gaDerivation]

/-- **XVII B.2.1 (i)**, `Lie(α_p) = Lie(𝔾_a)`: the map induced by `α_p ⊂ 𝔾_a` (composition with
`R[X] → R[X] / (X ^ p)`) is bijective. -/
theorem bijective_comp_mk :
    Function.Bijective fun D : pointDerivations R (AlphaP R p) R ↦
      (⟨D.1 ∘ₗ (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p})).toLinearMap,
        comp_mk_mem p D.2⟩ : pointDerivations R R[X] R) := by
  have e : (fun D : pointDerivations R (AlphaP R p) R ↦
      (⟨D.1 ∘ₗ (Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ p})).toLinearMap,
        comp_mk_mem p D.2⟩ : pointDerivations R R[X] R)) =
      (gaPointDerivationsEquiv R).symm ∘ alphaPointDerivationsEquiv R p := by
    funext D
    apply (gaPointDerivationsEquiv R).injective
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [e]
  exact (gaPointDerivationsEquiv R).symm.bijective.comp (alphaPointDerivationsEquiv R p).bijective

/-- **XVII B.2.1 (i)**: the canonical generator of `Lie(α_p)` satisfies `X^(p) = 0`. -/
theorem convPow_alphaDerivation : (toConv (alphaDerivation R p)) ^ p = 0 := by
  have h := convPow_comp_coalgHom (alphaDerivation R p)
    (Bialgebra.Quotient.mkBialgHom (R := R) (Ideal.span {(X : R[X]) ^ p})).toCoalgHom p
  have h2 : alphaDerivation R p ∘ₗ
      (Bialgebra.Quotient.mkBialgHom (R := R) (Ideal.span {(X : R[X]) ^ p})).toCoalgHom.toLinearMap
        = gaDerivation R := rfl
  rw [h2, convPow_gaDerivation] at h
  exact congrArg toConv (linearMap_ext_mk p h)

end AlphaP

end SGA.SGA3.ExposeXVII
