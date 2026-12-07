/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalContradiction
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The family of a unirational parametrization (used for XI.1.4)

Let `F ⊇ k` be embedded in `W = k(w₁, …, w_n)`, with `W` algebraic over `F`. A point `v ∈ kⁿ` gives
the family of maps `w ↦ v + T (w - v)`: constant for `T = 0`, the identity for `T = 1`. Let
`E = W(T)`.

* `scaling`: the embedding `W → E`, `w_i ↦ v_i + T (w_i - v_i)`;
* `HasValueAt v x c`: the element `x ∈ W` is defined at the point `v` and takes the value `c` there;
* `valuation_scaling_sub_lt_one`, `valuation_scaling_sub_const_lt_one`: at a place with `T ≡ 1` the
  embedding agrees with the inclusion `W ⊆ E`, at a place with `T ≡ 0` it is constant.
-/

universe u

open MvPolynomial WithZero

namespace SGA.SGA1.ExposeXI

section Scaling

variable (k : Type u) [Field k] (n : ℕ)

/-- The field `W(T)`, `W = k(w₁, …, w_n)`. -/
abbrev FamilyField : Type u := FractionRing (Polynomial (RatN k n))

/-- The parameter `T`. -/
noncomputable def famT : FamilyField k n :=
  algebraMap (Polynomial (RatN k n)) (FamilyField k n) Polynomial.X

variable {k n} (v : Fin n → k)

/-- The scaling on polynomials: `w_i ↦ v_i + T (w_i - v_i)`. -/
noncomputable def scalingPol : PolN k n →ₐ[k] Polynomial (RatN k n) :=
  aeval fun j ↦ Polynomial.C (algebraMap k (RatN k n) (v j.down)) + Polynomial.X *
    (Polynomial.C (algebraMap (PolN k n) (RatN k n) (X j)) -
      Polynomial.C (algebraMap k (RatN k n) (v j.down)))

/-- At `T = 1` the scaling is the identity. -/
lemma eval_one_scalingPol (g : PolN k n) :
    (scalingPol v g).eval 1 = algebraMap (PolN k n) (RatN k n) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [scalingPol, aeval_C]
    simp only [Polynomial.algebraMap_apply, Polynomial.eval_C]
    rw [IsScalarTower.algebraMap_apply k (PolN k n) (RatN k n), MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    simp [scalingPol]

/-- At `T = 0` the scaling is the evaluation at `v`. -/
lemma eval_zero_scalingPol (g : PolN k n) :
    (scalingPol v g).eval 0 = algebraMap k (RatN k n) (aeval (fun j ↦ v j.down) g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [scalingPol, aeval_C, aeval_C]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, map_mul]
    congr 1
    simp [scalingPol]

lemma scalingPol_injective : Function.Injective (scalingPol v) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have h := eval_one_scalingPol v g
  rw [hg, Polynomial.eval_zero] at h
  exact IsFractionRing.injective (PolN k n) (RatN k n) (h.symm.trans (map_zero _).symm)

lemma scalingFrac_injective : Function.Injective
    ((algebraMap (Polynomial (RatN k n)) (FamilyField k n)).comp (scalingPol v).toRingHom) :=
  (IsFractionRing.injective (Polynomial (RatN k n)) (FamilyField k n)).comp (scalingPol_injective v)

/-- The scaling as a ring homomorphism. -/
noncomputable def scalingRing : RatN k n →+* FamilyField k n :=
  IsFractionRing.lift (A := PolN k n) (K := RatN k n) (L := FamilyField k n)
    (scalingFrac_injective v)

lemma scalingRing_algebraMap (g : PolN k n) :
    scalingRing v (algebraMap (PolN k n) (RatN k n) g) =
      algebraMap (Polynomial (RatN k n)) (FamilyField k n) (scalingPol v g) :=
  IsFractionRing.lift_algebraMap _ _

/-- **The scaling** `W → W(T)`, `w_i ↦ v_i + T (w_i - v_i)`. -/
noncomputable def scaling : RatN k n →ₐ[k] FamilyField k n :=
  { scalingRing v with
    commutes' := fun a ↦ by
      change scalingRing v (algebraMap k (RatN k n) a) = _
      rw [IsScalarTower.algebraMap_apply k (PolN k n) (RatN k n), scalingRing_algebraMap,
        AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }

lemma scaling_algebraMap (g : PolN k n) : scaling v (algebraMap (PolN k n) (RatN k n) g) =
    algebraMap (Polynomial (RatN k n)) (FamilyField k n) (scalingPol v g) :=
  scalingRing_algebraMap v g

/-- The element `x` of `W` is defined at the point `v`, and takes the value `c` there. -/
def HasValueAt (x : RatN k n) (c : k) : Prop :=
  ∃ g h : PolN k n, aeval (fun j ↦ v j.down) h ≠ 0 ∧
    x * algebraMap (PolN k n) (RatN k n) h = algebraMap (PolN k n) (RatN k n) g ∧
    c * aeval (fun j ↦ v j.down) h = aeval (fun j ↦ v j.down) g

variable {v}

lemma HasValueAt.const (a : k) : HasValueAt v (algebraMap k (RatN k n) a) a :=
  ⟨C a, 1, by simp, by
    rw [map_one, mul_one, IsScalarTower.algebraMap_apply k (PolN k n) (RatN k n),
      MvPolynomial.algebraMap_eq], by simp⟩

lemma HasValueAt.add {x y : RatN k n} {c d : k} (hx : HasValueAt v x c) (hy : HasValueAt v y d) :
    HasValueAt v (x + y) (c + d) := by
  obtain ⟨g, h, h0, hx, hc⟩ := hx
  obtain ⟨g', h', h0', hy, hd⟩ := hy
  refine ⟨g * h' + g' * h, h * h', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero h0 h0'
  · rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]; ring
  · rw [map_mul, map_add, map_mul, map_mul, ← hc, ← hd]; ring

lemma HasValueAt.mul {x y : RatN k n} {c d : k} (hx : HasValueAt v x c) (hy : HasValueAt v y d) :
    HasValueAt v (x * y) (c * d) := by
  obtain ⟨g, h, h0, hx, hc⟩ := hx
  obtain ⟨g', h', h0', hy, hd⟩ := hy
  refine ⟨g * g', h * h', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero h0 h0'
  · rw [map_mul, map_mul, ← hx, ← hy]; ring
  · rw [map_mul, map_mul, ← hc, ← hd]; ring

lemma HasValueAt.unique {x : RatN k n} {c d : k} (hx : HasValueAt v x c) (hy : HasValueAt v x d) :
    c = d := by
  obtain ⟨g, h, h0, hx, hc⟩ := hx
  obtain ⟨g', h', h0', hy, hd⟩ := hy
  have e : g * h' = g' * h := by
    apply IsFractionRing.injective (PolN k n) (RatN k n)
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  have e' := congrArg (aeval (fun j : ULift.{u} (Fin n) ↦ v j.down)) e
  rw [map_mul, map_mul, ← hc, ← hd] at e'
  apply mul_right_cancel₀ (mul_ne_zero h0 h0')
  linear_combination e'

end Scaling

section Places

variable {k : Type u} [Field k] {n : ℕ} {v : Fin n → k} {w : Valuation (FamilyField k n) ℤᵐ⁰}
  (hW : ∀ x : RatN k n, w (algebraMap (RatN k n) (FamilyField k n) x) ≤ 1)

include hW

lemma valuation_rat_eq_one {x : RatN k n} (hx : x ≠ 0) :
    w (algebraMap (RatN k n) (FamilyField k n) x) = 1 := by
  refine le_antisymm (hW x) ?_
  have h := hW x⁻¹
  rw [map_inv₀, map_inv₀] at h
  have h0 : w (algebraMap (RatN k n) (FamilyField k n) x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    simpa using hx
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h

lemma valuation_polynomial_le_one (hT : w (famT k n) ≤ 1) (p : Polynomial (RatN k n)) :
    w (algebraMap (Polynomial (RatN k n)) (FamilyField k n) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (w.map_add _ _).trans (max_le hp hq)
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' hT m)
    have : algebraMap (Polynomial (RatN k n)) (FamilyField k n) (Polynomial.C a) =
        algebraMap (RatN k n) (FamilyField k n) a := by
      rw [IsScalarTower.algebraMap_apply (RatN k n) (Polynomial (RatN k n)) (FamilyField k n),
        Polynomial.algebraMap_eq]
    rw [this]
    exact hW a

/-- A polynomial that vanishes at `T = a` is a non-unit at a place with `T ≡ a`. -/
lemma valuation_sub_eval_lt_one (hT : w (famT k n) ≤ 1) {a : RatN k n}
    (ha : w (famT k n - algebraMap (RatN k n) (FamilyField k n) a) < 1)
    (p : Polynomial (RatN k n)) :
    w (algebraMap (Polynomial (RatN k n)) (FamilyField k n) p -
      algebraMap (RatN k n) (FamilyField k n) (p.eval a)) < 1 := by
  obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h1 (b : RatN k n) : algebraMap (Polynomial (RatN k n)) (FamilyField k n) (Polynomial.C b) =
      algebraMap (RatN k n) (FamilyField k n) b := by
    rw [IsScalarTower.algebraMap_apply (RatN k n) (Polynomial (RatN k n)) (FamilyField k n),
      Polynomial.algebraMap_eq]
  rw [← h1, ← map_sub, hq, map_mul, map_mul, map_sub, h1]
  calc _ ≤ w (famT k n - algebraMap (RatN k n) (FamilyField k n) a) * 1 :=
        mul_le_mul' le_rfl (valuation_polynomial_le_one hW hT q)
    _ < 1 := by rwa [mul_one]

/-- **At a place with `T ≡ 1` the scaling agrees with the inclusion.** -/
theorem valuation_scaling_sub_lt_one (hT : w (famT k n) ≤ 1) (hT1 : w (famT k n - 1) < 1)
    (x : RatN k n) :
    w (algebraMap (RatN k n) (FamilyField k n) x - scaling v x) < 1 := by
  obtain ⟨g, h, hh, rfl⟩ := IsFractionRing.div_surjective (A := PolN k n) x
  have hh0 : algebraMap (PolN k n) (RatN k n) h ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hh
  set ι := algebraMap (RatN k n) (FamilyField k n) with hι
  have key (g : PolN k n) : w (ι (algebraMap (PolN k n) (RatN k n) g) -
      scaling v (algebraMap (PolN k n) (RatN k n) g)) < 1 := by
    rw [scaling_algebraMap, Valuation.map_sub_swap, ← eval_one_scalingPol v g]
    exact valuation_sub_eval_lt_one hW hT (by rwa [map_one]) _
  have hu : w (ι (algebraMap (PolN k n) (RatN k n) h)) = 1 := valuation_rat_eq_one hW hh0
  have hu' : w (scaling v (algebraMap (PolN k n) (RatN k n) h)) = 1 := by
    have e : scaling v (algebraMap (PolN k n) (RatN k n) h) =
        ι (algebraMap (PolN k n) (RatN k n) h) - (ι (algebraMap (PolN k n) (RatN k n) h) -
          scaling v (algebraMap (PolN k n) (RatN k n) h)) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hu]; exact key h), hu]
  have hgle : w (ι (algebraMap (PolN k n) (RatN k n) g)) ≤ 1 := hW _
  rw [map_div₀, map_div₀]
  have h1 : ι (algebraMap (PolN k n) (RatN k n) h) ≠ 0 := (w.ne_zero_iff).1 (by rw [hu]; simp)
  have h2 : scaling v (algebraMap (PolN k n) (RatN k n) h) ≠ 0 :=
    (w.ne_zero_iff).1 (by rw [hu']; simp)
  rw [div_sub_div _ _ h1 h2, map_div₀, map_mul w (ι _) (scaling v _), hu, hu', mul_one, div_one]
  have e : ι (algebraMap (PolN k n) (RatN k n) g) * scaling v (algebraMap (PolN k n) (RatN k n) h) -
      ι (algebraMap (PolN k n) (RatN k n) h) * scaling v (algebraMap (PolN k n) (RatN k n) g) =
      ι (algebraMap (PolN k n) (RatN k n) h) * (ι (algebraMap (PolN k n) (RatN k n) g) -
        scaling v (algebraMap (PolN k n) (RatN k n) g)) -
      ι (algebraMap (PolN k n) (RatN k n) g) * (ι (algebraMap (PolN k n) (RatN k n) h) -
        scaling v (algebraMap (PolN k n) (RatN k n) h)) := by ring
  rw [e]
  refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, hu, one_mul]
    exact key g
  · rw [map_mul]
    calc _ ≤ 1 * w (ι (algebraMap (PolN k n) (RatN k n) h) -
          scaling v (algebraMap (PolN k n) (RatN k n) h)) := mul_le_mul' hgle le_rfl
      _ < 1 := by rw [one_mul]; exact key h

/-- **At a place with `T ≡ 0` the scaling of an element defined at `v` is constant.** -/
theorem valuation_scaling_sub_const_lt_one (hT : w (famT k n) < 1) {x : RatN k n} {c : k}
    (hx : HasValueAt v x c) :
    w (scaling v x - algebraMap k (FamilyField k n) c) < 1 := by
  obtain ⟨g, h, h0, hxh, hc⟩ := hx
  have hk (a : k) : algebraMap k (FamilyField k n) a =
      algebraMap (RatN k n) (FamilyField k n) (algebraMap k (RatN k n) a) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have key (g : PolN k n) : w (scaling v (algebraMap (PolN k n) (RatN k n) g) -
      algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) g)) < 1 := by
    rw [scaling_algebraMap, hk, ← eval_zero_scalingPol v g]
    exact valuation_sub_eval_lt_one hW hT.le (by rwa [map_zero, sub_zero]) _
  have hu : w (algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) h)) = 1 := by
    rw [hk]
    exact valuation_rat_eq_one hW (by simpa using h0)
  have hu' : w (scaling v (algebraMap (PolN k n) (RatN k n) h)) = 1 := by
    have e : scaling v (algebraMap (PolN k n) (RatN k n) h) =
        algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) h) +
          (scaling v (algebraMap (PolN k n) (RatN k n) h) -
            algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) h)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hu]; exact key h), hu]
  have hcle : w (algebraMap k (FamilyField k n) c) ≤ 1 := by
    rw [hk]
    exact hW _
  -- multiply by the denominator
  have e : (scaling v x - algebraMap k (FamilyField k n) c) *
      scaling v (algebraMap (PolN k n) (RatN k n) h) =
      (scaling v (algebraMap (PolN k n) (RatN k n) g) -
        algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) g)) -
      algebraMap k (FamilyField k n) c * (scaling v (algebraMap (PolN k n) (RatN k n) h) -
        algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) h)) := by
    rw [← hxh, map_mul, ← hc, map_mul]
    ring
  have h1 := congrArg w e
  rw [map_mul, hu', mul_one] at h1
  rw [h1]
  refine (w.map_sub _ _).trans_lt (max_lt (key g) ?_)
  rw [map_mul]
  calc _ ≤ 1 * w (scaling v (algebraMap (PolN k n) (RatN k n) h) -
        algebraMap k (FamilyField k n) (aeval (fun j ↦ v j.down) h)) := mul_le_mul' hcle le_rfl
    _ < 1 := by rw [one_mul]; exact key h

end Places

end SGA.SGA1.ExposeXI
