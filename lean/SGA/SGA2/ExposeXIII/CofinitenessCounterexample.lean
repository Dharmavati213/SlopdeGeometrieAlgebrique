/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Polynomial.Basic
import SGA.SGA2.ExposeXIII.Cofiniteness
import SGA.SGA2.ExposeXIII.LocalCohomologyTwoGenerators

/-!
# SGA 2, XIII.1.1: the conjecture is false

This is Hartshorne's counterexample (*Affine duality and cofinite modules*, Invent. Math. 9 (1970), §3). Let `k` be a
field, `A = k[x, y, u, v]`, `J = (u, v)` and `M = A/(xu + yv)`. Then `Hom(A/J, H²_J(M))` is not of finite type
(`not_finite_hom_secondLocalCohomology`). So XIII.1.1 is false, even for a regular ring `A`
(`not_cofinitenessStatement`).

Proof. `H²_J(M)` is `M[1/uv]` modulo `M[1/u]` and `M[1/v]`. The element `sₙ = xⁿuⁿ/(uv)ⁿ⁺¹` is killed by `u`, and it is
killed by `v` because `xu = -yv` in `M`. If `Hom(A/J, H²_J(M))` were of finite type, some `s_N` would be a combination of
the `sₙ` with `n < N`. The `k`-linear forms `detect N m` on `A` show that this is false.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial

namespace SGA.SGA2.ExposeXIII

variable (k : Type u) [Field k]

/-- The ring `k[x, y, u, v]`. The variables have the numbers `0, 1, 2, 3`. -/
abbrev FourVariables : Type u := MvPolynomial (Fin 4) k

/-- A linear form on `k[x, y, u, v]`. It sends `xᵃ yᵇ uᶜ vᵈ` to `(-1)ᵇ` if `a + d = b + c = m - 1` and `a + b = N`, and to `0`
otherwise. -/
def detect (N m : ℕ) : FourVariables k →ₗ[k] k :=
  (basisMonomials (Fin 4) k).constr k fun e =>
    if e 0 + e 3 + 1 = m ∧ e 1 + e 2 + 1 = m ∧ e 0 + e 1 = N then (-1) ^ e 1 else 0

variable {k}

theorem detect_monomial (N m : ℕ) (e : Fin 4 →₀ ℕ) :
    detect k N m (monomial e 1) =
      if e 0 + e 3 + 1 = m ∧ e 1 + e 2 + 1 = m ∧ e 0 + e 1 = N then (-1) ^ e 1 else 0 := by
  have h : (monomial e 1 : FourVariables k) = basisMonomials (Fin 4) k e := by
    rw [coe_basisMonomials]
  rw [h]
  exact Module.Basis.constr_basis _ _ _ _

/-- A linear map on polynomials is determined by its values on monomials. -/
theorem linearMap_eq_of_monomial {f g : FourVariables k →ₗ[k] k}
    (h : ∀ e, f (monomial e 1) = g (monomial e 1)) : f = g :=
  (basisMonomials (Fin 4) k).ext fun e => by simpa using h e

theorem X_mul_monomial_one (i : Fin 4) (e : Fin 4 →₀ ℕ) :
    (X i : FourVariables k) * monomial e 1 = monomial (Finsupp.single i 1 + e) 1 := by
  rw [X, monomial_mul, one_mul]

theorem X_pow_mul_monomial_one (i : Fin 4) (n : ℕ) (e : Fin 4 →₀ ℕ) :
    (X i : FourVariables k) ^ n * monomial e 1 = monomial (Finsupp.single i n + e) 1 := by
  rw [X_pow_eq_monomial, monomial_mul, one_mul]

/-- `detect` is zero on the multiples of `xu + yv`. -/
theorem detect_relation (N m : ℕ) (p : FourVariables k) :
    detect k N m ((X 0 * X 2 + X 1 * X 3) * p) = 0 := by
  have h : (detect k N m).comp (LinearMap.mulLeft k (X 0 * X 2 + X 1 * X 3)) = 0 := by
    refine linearMap_eq_of_monomial fun e => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, add_mul,
      mul_assoc, X_mul_monomial_one, map_add, detect_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, reduceIte, zero_add]
    by_cases hc : 1 + e 0 + e 3 + 1 = m ∧ e 1 + (1 + e 2) + 1 = m ∧ 1 + e 0 + e 1 = N
    · rw [if_pos hc, if_pos (by omega)]
      ring
    · rw [if_neg hc, if_neg (by omega), add_zero]
  exact LinearMap.congr_fun h p

/-- `detect` is compatible with multiplication by `uv`. -/
theorem detect_mul (N m : ℕ) (p : FourVariables k) :
    detect k N (m + 1) (X 2 * X 3 * p) = detect k N m p := by
  have h : (detect k N (m + 1)).comp (LinearMap.mulLeft k (X 2 * X 3)) = detect k N m := by
    refine linearMap_eq_of_monomial fun e => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc, X_mul_monomial_one,
      detect_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, reduceIte, zero_add]
    by_cases hc : e 0 + e 3 + 1 = m ∧ e 1 + e 2 + 1 = m ∧ e 0 + e 1 = N
    · rw [if_pos hc, if_pos (by omega)]
    · rw [if_neg hc, if_neg (by omega)]
  exact LinearMap.congr_fun h p

theorem detect_pow_mul (N m K : ℕ) (p : FourVariables k) :
    detect k N (m + K) ((X 2 * X 3) ^ K * p) = detect k N m p := by
  induction K with
  | zero => simp
  | succ K ih => rw [← ih, pow_succ', mul_assoc, ← add_assoc, detect_mul]

/-- `detect N m` is zero on the multiples of `uᵐ`. -/
theorem detect_pow_two (N m : ℕ) (p : FourVariables k) : detect k N m (X 2 ^ m * p) = 0 := by
  have h : (detect k N m).comp (LinearMap.mulLeft k (X 2 ^ m)) = 0 := by
    refine linearMap_eq_of_monomial fun e => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      X_pow_mul_monomial_one, detect_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, reduceIte, zero_add]
    rw [if_neg (by omega)]
  exact LinearMap.congr_fun h p

/-- `detect N m` is zero on the multiples of `vᵐ`. -/
theorem detect_pow_three (N m : ℕ) (p : FourVariables k) : detect k N m (X 3 ^ m * p) = 0 := by
  have h : (detect k N m).comp (LinearMap.mulLeft k (X 3 ^ m)) = 0 := by
    refine linearMap_eq_of_monomial fun e => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      X_pow_mul_monomial_one, detect_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, reduceIte, zero_add]
    rw [if_neg (by omega)]
  exact LinearMap.congr_fun h p

/-- `detect N (n + 1)` is zero on the multiples of `xⁿ uⁿ` if `n ≠ N`. -/
theorem detect_of_ne {N n : ℕ} (hn : n ≠ N) (p : FourVariables k) :
    detect k N (n + 1) (X 0 ^ n * (X 2 ^ n * p)) = 0 := by
  have h : (detect k N (n + 1)).comp
      ((LinearMap.mulLeft k (X 0 ^ n)).comp (LinearMap.mulLeft k (X 2 ^ n))) = 0 := by
    refine linearMap_eq_of_monomial fun e => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      X_pow_mul_monomial_one, detect_monomial]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, reduceIte, zero_add]
    rw [if_neg (by omega)]
  exact LinearMap.congr_fun h p

/-- `detect N (N + 1)` is `1` on `x^N u^N`. -/
theorem detect_self (N : ℕ) : detect k N (N + 1) (X 0 ^ N * X 2 ^ N) = 1 := by
  rw [show (X 2 : FourVariables k) ^ N = monomial (Finsupp.single 2 N) 1 from X_pow_eq_monomial,
    X_pow_mul_monomial_one, detect_monomial]
  simp

variable (k)

/-- The module `M = A/(xu + yv)`. -/
abbrev QuadricModule : Type u := FourVariables k ⧸ Ideal.span {(X 0 * X 2 + X 1 * X 3 : FourVariables k)}

/-- The two generators `u`, `v` of `J`. -/
abbrev lastTwo : Fin 2 → FourVariables k := ![X 2, X 3]

/-- The ideal `J = (u, v)`. -/
abbrev lastTwoIdeal : Ideal (FourVariables k) := Ideal.span (Set.range (lastTwo k))

/-- The module `M[1/uv]`. -/
abbrev QuadricLocalized : Type u := BothInverted (lastTwo k) (ModuleCat.of _ (QuadricModule k))

variable {k}

/-- The image in `M[1/uv]` of a polynomial. -/
def toLocalized : FourVariables k →ₗ[FourVariables k] QuadricLocalized k :=
  (LocalizedModule.mkLinearMap (Cech.cechSub (lastTwo k) Finset.univ) (QuadricModule k)).comp
    (Submodule.mkQ (Ideal.span {(X 0 * X 2 + X 1 * X 3 : FourVariables k)}))

theorem uv_pow_mem (n : ℕ) :
    (X 2 * X 3 : FourVariables k) ^ n ∈ Cech.cechSub (lastTwo k) Finset.univ :=
  ⟨n, by simp⟩

/-- If the image of `p` in `M[1/uv]` is zero, then `(uv)^s p` is a multiple of `xu + yv`. -/
theorem exists_of_toLocalized_eq_zero {p : FourVariables k} (h : toLocalized p = 0) :
    ∃ (s : ℕ) (q : FourVariables k), (X 2 * X 3) ^ s * p = (X 0 * X 2 + X 1 * X 3) * q := by
  obtain ⟨⟨c, s, hs⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff
    (Cech.cechSub (lastTwo k) Finset.univ)
    (LocalizedModule.mkLinearMap (Cech.cechSub (lastTwo k) Finset.univ) (QuadricModule k))).mp h
  have hs' : (X 2 * X 3 : FourVariables k) ^ s = c := by simpa using hs
  have hc' : Submodule.Quotient.mk (p := Ideal.span {(X 0 * X 2 + X 1 * X 3 : FourVariables k)})
      (c * p) = 0 := hc
  rw [Submodule.Quotient.mk_eq_zero, ← hs'] at hc'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hc'
  exact ⟨s, q, hq⟩

variable (k) in
/-- The element `xⁿuⁿ/(uv)ⁿ⁺¹` of `M[1/uv]`. -/
def socleLift (n : ℕ) : QuadricLocalized k :=
  LocalizedModule.mk (Submodule.Quotient.mk (X 0 ^ n * X 2 ^ n)) ⟨(X 2 * X 3) ^ (n + 1), uv_pow_mem _⟩

theorem uv_pow_smul_socleLift (n : ℕ) :
    ((X 2 * X 3 : FourVariables k) ^ (n + 1)) • socleLift k n = toLocalized (X 0 ^ n * X 2 ^ n) := by
  rw [socleLift, LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel ⟨(X 2 * X 3 : FourVariables k) ^ (n + 1), uv_pow_mem _⟩ _

/-- Multiplication by `uv` is injective on `M[1/uv]`. -/
theorem uv_pow_smul_injective (n : ℕ) :
    Function.Injective fun w : QuadricLocalized k => ((X 2 * X 3 : FourVariables k) ^ n) • w :=
  ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (Cech.cechSub (lastTwo k) Finset.univ) (QuadricModule k))
    ⟨_, uv_pow_mem n⟩)).injective

variable (k) in
/-- The element `sₙ` of `H²_J(M)`. -/
def socleElement (n : ℕ) : SecondCech (lastTwo k) (ModuleCat.of _ (QuadricModule k)) :=
  mkSecond _ _ (socleLift k n)

/-- `u sₙ = 0`. -/
theorem smul_two_socleElement (n : ℕ) : (X 2 : FourVariables k) • socleElement k n = 0 := by
  rw [socleElement, ← map_smul]
  refine mkSecond_eq_zero_of_pow_smul _ _ 1 _ (n + 1) (Submodule.Quotient.mk (X 0 ^ n)) ?_
  apply uv_pow_smul_injective (n + 1)
  change (X 2 * X 3 : FourVariables k) ^ (n + 1) • (X 3 ^ (n + 1) • X 2 • socleLift k n) =
    (X 2 * X 3 : FourVariables k) ^ (n + 1) • toLocalized (X 0 ^ n)
  rw [smul_comm, smul_comm ((X 2 * X 3 : FourVariables k) ^ (n + 1)), uv_pow_smul_socleLift,
    ← map_smul, ← map_smul, ← map_smul]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- `v sₙ = 0`. -/
theorem smul_three_socleElement (n : ℕ) : (X 3 : FourVariables k) • socleElement k n = 0 := by
  rw [socleElement, ← map_smul]
  refine mkSecond_eq_zero_of_pow_smul _ _ 0 _ (n + 1) (Submodule.Quotient.mk ((-X 1) ^ n)) ?_
  apply uv_pow_smul_injective (n + 1)
  change (X 2 * X 3 : FourVariables k) ^ (n + 1) • (X 2 ^ (n + 1) • X 3 • socleLift k n) =
    (X 2 * X 3 : FourVariables k) ^ (n + 1) • toLocalized ((-X 1) ^ n)
  rw [smul_comm, smul_comm ((X 2 * X 3 : FourVariables k) ^ (n + 1)), uv_pow_smul_socleLift,
    ← map_smul, ← map_smul, ← map_smul]
  refine congrArg (LocalizedModule.mkLinearMap (Cech.cechSub (lastTwo k) Finset.univ) (QuadricModule k))
    ((Submodule.Quotient.eq _).mpr ?_)
  have hsub : (X 0 * X 2 - -(X 1 * X 3) : FourVariables k) ∈
      Ideal.span {(X 0 * X 2 + X 1 * X 3 : FourVariables k)} :=
    Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  have hpow := Ideal.mem_span_singleton.mpr
    ((Ideal.mem_span_singleton.mp hsub).trans (sub_dvd_pow_sub_pow (X 0 * X 2) (-(X 1 * X 3)) n))
  have hmul := Ideal.mul_mem_left _ (X 2 ^ (n + 1) * X 3 : FourVariables k) hpow
  convert hmul using 1
  simp only [smul_eq_mul]
  ring

/-- `s_N` is not a combination of the `sₙ` with `n < N`. -/
theorem socleElement_notMem_span (N : ℕ) :
    socleElement k N ∉ Submodule.span (FourVariables k) (socleElement k '' Set.Iio N) := by
  intro h
  obtain ⟨c, hc, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp h
  have hcN : ∀ n ∈ c.support, n < N := fun n hn => hc hn
  -- the difference of the two sides, in `M[1/uv]`
  let w : QuadricLocalized k := socleLift k N - c.sum fun n a => a • socleLift k n
  have hw : mkSecond _ _ w = 0 := by
    rw [map_sub, sub_eq_zero]
    refine hsum.symm.trans ?_
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun n _ => (map_smul _ _ _).symm
  obtain ⟨x₀, x₁, hx⟩ := (mkSecond_eq_zero_iff _ _ w).mp hw
  obtain ⟨p, m₀, hm₀⟩ := exists_pow_smul_oneToBoth _ _ 0 x₀
  obtain ⟨q, m₁, hm₁⟩ := exists_pow_smul_oneToBoth _ _ 1 x₁
  obtain ⟨m₀, rfl⟩ := Submodule.Quotient.mk_surjective _ m₀
  obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ m₁
  have hm₀' : (X 2 : FourVariables k) ^ p • oneToBoth _ _ 0 x₀ = toLocalized m₀ := hm₀
  have hm₁' : (X 3 : FourVariables k) ^ q • oneToBoth _ _ 1 x₁ = toLocalized m₁ := hm₁
  -- the numerator of `w`
  let z : FourVariables k :=
    X 0 ^ N * X 2 ^ N - c.sum fun n a => a * ((X 2 * X 3) ^ (N - n) * (X 0 ^ n * X 2 ^ n))
  have hz : (X 2 * X 3 : FourVariables k) ^ (N + 1) • w = toLocalized z := by
    rw [smul_sub, uv_pow_smul_socleLift, map_sub, Finsupp.smul_sum, map_finsuppSum]
    congr 1
    refine Finsupp.sum_congr fun n hn => ?_
    have hlt := hcN n hn
    rw [smul_comm, show N + 1 = (N - n) + (n + 1) by omega, pow_add, mul_smul, uv_pow_smul_socleLift,
      ← map_smul, ← map_smul]
    rfl
  have hrel : toLocalized ((X 2 * X 3) ^ (p + q) * z -
      (X 2 * X 3) ^ (N + 1) * (X 2 ^ q * X 3 ^ (p + q) * m₀ + X 2 ^ (p + q) * X 3 ^ p * m₁)) = 0 := by
    have e0 : toLocalized ((X 2 * X 3) ^ (p + q) * z) =
        ((X 2 * X 3 : FourVariables k) ^ (p + q) * (X 2 * X 3) ^ (N + 1)) • w := by
      rw [mul_smul, hz, ← map_smul, smul_eq_mul]
    have e1 : toLocalized ((X 2 * X 3) ^ (N + 1) * (X 2 ^ q * X 3 ^ (p + q) * m₀)) =
        ((X 2 * X 3 : FourVariables k) ^ (p + q) * (X 2 * X 3) ^ (N + 1)) • oneToBoth _ _ 0 x₀ := by
      rw [show ((X 2 * X 3 : FourVariables k) ^ (p + q) * (X 2 * X 3) ^ (N + 1)) =
        ((X 2 * X 3) ^ (N + 1) * (X 2 ^ q * X 3 ^ (p + q))) * X 2 ^ p by ring, mul_smul, hm₀',
        ← map_smul, smul_eq_mul, mul_assoc ((X 2 * X 3 : FourVariables k) ^ (N + 1))]
    have e2 : toLocalized ((X 2 * X 3) ^ (N + 1) * (X 2 ^ (p + q) * X 3 ^ p * m₁)) =
        ((X 2 * X 3 : FourVariables k) ^ (p + q) * (X 2 * X 3) ^ (N + 1)) • oneToBoth _ _ 1 x₁ := by
      rw [show ((X 2 * X 3 : FourVariables k) ^ (p + q) * (X 2 * X 3) ^ (N + 1)) =
        ((X 2 * X 3) ^ (N + 1) * (X 2 ^ (p + q) * X 3 ^ p)) * X 3 ^ q by ring, mul_smul, hm₁',
        ← map_smul, smul_eq_mul, mul_assoc ((X 2 * X 3 : FourVariables k) ^ (N + 1))]
    rw [mul_add, map_sub, map_add, e0, e1, e2, hx, smul_add, sub_self]
  obtain ⟨s, t, hst⟩ := exists_of_toLocalized_eq_zero hrel
  -- apply the linear form `detect N L`
  have hL := congrArg (detect k N (N + 1 + (s + (p + q)))) hst
  rw [detect_relation, mul_sub, map_sub, mul_add, mul_add, map_add] at hL
  have t1 : detect k N (N + 1 + (s + (p + q)))
      ((X 2 * X 3) ^ s * ((X 2 * X 3) ^ (N + 1) * (X 2 ^ q * X 3 ^ (p + q) * m₀))) = 0 := by
    rw [show (X 2 * X 3 : FourVariables k) ^ s * ((X 2 * X 3) ^ (N + 1) * (X 2 ^ q * X 3 ^ (p + q) * m₀)) =
      X 3 ^ (N + 1 + (s + (p + q))) * (X 2 ^ s * X 2 ^ (N + 1) * X 2 ^ q * m₀) by ring]
    exact detect_pow_three _ _ _
  have t2 : detect k N (N + 1 + (s + (p + q)))
      ((X 2 * X 3) ^ s * ((X 2 * X 3) ^ (N + 1) * (X 2 ^ (p + q) * X 3 ^ p * m₁))) = 0 := by
    rw [show (X 2 * X 3 : FourVariables k) ^ s * ((X 2 * X 3) ^ (N + 1) * (X 2 ^ (p + q) * X 3 ^ p * m₁)) =
      X 2 ^ (N + 1 + (s + (p + q))) * (X 3 ^ s * X 3 ^ (N + 1) * X 3 ^ p * m₁) by ring]
    exact detect_pow_two _ _ _
  have t3 : detect k N (N + 1 + (s + (p + q))) ((X 2 * X 3) ^ s * ((X 2 * X 3) ^ (p + q) * z)) = 1 := by
    rw [← mul_assoc, ← pow_add, detect_pow_mul, map_sub, detect_self, map_finsuppSum,
      sub_eq_self]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hlt := hcN n hn
    have hN : N + 1 = n + 1 + (N - n) := by omega
    change detect k N (N + 1) (c n * ((X 2 * X 3) ^ (N - n) * (X 0 ^ n * X 2 ^ n))) = 0
    rw [show c n * ((X 2 * X 3) ^ (N - n) * (X 0 ^ n * X 2 ^ n)) =
      (X 2 * X 3) ^ (N - n) * (X 0 ^ n * (X 2 ^ n * c n)) by ring]
    calc detect k N (N + 1) ((X 2 * X 3) ^ (N - n) * (X 0 ^ n * (X 2 ^ n * c n)))
        = detect k N (n + 1 + (N - n)) ((X 2 * X 3) ^ (N - n) * (X 0 ^ n * (X 2 ^ n * c n))) := by
          rw [← hN]
      _ = 0 := by rw [detect_pow_mul, detect_of_ne hlt.ne]
  rw [t1, t2, t3] at hL
  simp at hL

variable (k)

/-- Hartshorne's counterexample: `A = k[x, y, u, v]`, `J = (u, v)` and `M = A/(xu + yv)`. The module
`Hom(A/J, H²_J(M))` is not of finite type. -/
theorem not_finite_hom_secondLocalCohomology :
    ¬ Module.Finite (FourVariables k) (FourVariables k ⧸ lastTwoIdeal k →ₗ[FourVariables k]
      Stacks.LocalCohomology.localCohomologyModule (FourVariables k) (lastTwoIdeal k)
        (lastTwoIdeal k).fg_of_isNoetherianRing (ModuleCat.of _ (QuadricModule k)) 2) := by
  intro hfin
  let A := FourVariables k
  let J : Ideal A := lastTwoIdeal k
  let H := SecondCech (lastTwo k) (ModuleCat.of _ (QuadricModule k))
  let e : H ≃ₗ[A] _ := secondLocalCohomologyEquiv (lastTwo k) (ModuleCat.of _ (QuadricModule k)) J
    J.fg_of_isNoetherianRing rfl
  -- the elements of `H` killed by `J`
  have hkill : ∀ (n : ℕ), ∀ a ∈ J, a • (socleElement k n : H) = 0 := by
    intro n a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      fin_cases i
      · exact smul_two_socleElement n
      · exact smul_three_socleElement n
    | zero => exact zero_smul _ _
    | add b c _ _ hb hc => rw [add_smul, hb, hc, add_zero]
    | smul c b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
  let ev : (A ⧸ J →ₗ[A] Stacks.LocalCohomology.localCohomologyModule A J
      J.fg_of_isNoetherianRing (ModuleCat.of _ (QuadricModule k)) 2) →ₗ[A] H :=
    e.symm.toLinearMap.comp (LinearMap.applyₗ (R := A) (1 : A ⧸ J))
  have hmem : ∀ n, (socleElement k n : H) ∈ LinearMap.range ev := by
    intro n
    let φ : A ⧸ J →ₗ[A] H := Submodule.liftQ J (LinearMap.toSpanSingleton A H (socleElement k n))
      fun a ha => by simpa using hkill n a ha
    refine ⟨e.toLinearMap.comp φ, ?_⟩
    change e.symm (e (φ 1)) = _
    rw [e.symm_apply_apply]
    change (1 : A) • (socleElement k n : H) = _
    exact one_smul _ _
  have hfg : (LinearMap.range ev).FG := by
    rw [← Module.Finite.iff_fg]
    exact Module.Finite.range ev
  have hnoeth : IsNoetherian A (LinearMap.range ev) := isNoetherian_of_fg_of_noetherian _ hfg
  let b : ℕ → LinearMap.range ev := fun n => ⟨socleElement k n, hmem n⟩
  let T : ℕ →o Submodule A (LinearMap.range ev) :=
    ⟨fun N => Submodule.span A (b '' Set.Iio N), fun N N' h =>
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth T
  have hb : b N ∈ T N := by
    rw [hN (N + 1) (Nat.le_succ N)]
    exact Submodule.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩
  have hb' := Submodule.mem_map_of_mem (f := (LinearMap.range ev).subtype) hb
  refine socleElement_notMem_span (k := k) N ?_
  have himage : (T N).map (LinearMap.range ev).subtype =
      Submodule.span A (socleElement k '' Set.Iio N) := by
    change (Submodule.span A (b '' Set.Iio N)).map _ = _
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  rw [himage] at hb'
  exact hb'

/-- SGA 2 XIII.1.1 is false. (SGA prints it as a conjecture; the footnote of the translation says that Hartshorne disproved
it.) The ring of the counterexample is regular, and `M` is cyclic. -/
theorem not_cofinitenessStatement : ¬ CofinitenessStatement.{u} := fun h =>
  not_finite_hom_secondLocalCohomology (ULift.{u} ℚ)
    (h (FourVariables (ULift.{u} ℚ)) (lastTwoIdeal (ULift.{u} ℚ))
      (ModuleCat.of _ (QuadricModule (ULift.{u} ℚ))) 2)

end SGA.SGA2.ExposeXIII
