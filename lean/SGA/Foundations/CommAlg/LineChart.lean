/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GenericLine
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Coordinates of affine space adapted to a line

A *line chart* (`MvPolynomial.LineChart`) is a linear change of coordinates `ℂⁿ × ℂ ≅ ℂⁿ⁺¹` which sends `(0, 0)` to a
point `p` and the second factor to the direction `v`. A polynomial `Q` in `n + 1` variables becomes a family
of polynomials in one variable, parametrized by `ℂⁿ` (`LineChart.hom`).

* `MvPolynomial.exists_lineChart`: if `Q` is squarefree, and `Q(p) ≠ 0` or some partial derivative of `Q` does not
  vanish at `p`, there is a line chart at `p` in which the family of `Q` has constant leading coefficient and simple
  roots over `0`.
* `MvPolynomial.exists_discriminant`: a family with constant leading coefficient and simple roots over `0` has
  simple roots outside a hypersurface that does not pass through `0`.
-/

open Polynomial

namespace MvPolynomial

/-- Linear coordinates of `ℂⁿ⁺¹` adapted to the line through `p` in the direction `v`. -/
structure LineChart (n : ℕ) where
  /-- The coordinate that is replaced by the parameter of the line. -/
  j : Fin (n + 1)
  /-- The point. -/
  p : Fin (n + 1) → ℂ
  /-- The direction. -/
  v : Fin (n + 1) → ℂ
  ne_zero : v j ≠ 0

namespace LineChart

variable {n : ℕ} (D : LineChart n)

/-- The point with coordinates `(w, t)`. -/
def pt (z : (Fin n → ℂ) × ℂ) : Fin (n + 1) → ℂ :=
  fun i => (D.p i + D.j.insertNth (α := fun _ => ℂ) 0 z.1 i) + D.v i * z.2

theorem pt_zero : D.pt 0 = D.p := by
  funext i
  simp only [pt, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  refine Fin.succAboveCases D.j ?_ (fun k => ?_) i <;> simp

/-- The homeomorphism `ℂⁿ × ℂ ≅ ℂⁿ⁺¹`. -/
noncomputable def homeo : (Fin n → ℂ) × ℂ ≃ₜ (Fin (n + 1) → ℂ) where
  toFun := D.pt
  invFun y := (fun k => y (D.j.succAbove k) - D.p (D.j.succAbove k) -
    D.v (D.j.succAbove k) * ((y D.j - D.p D.j) * (D.v D.j)⁻¹), (y D.j - D.p D.j) * (D.v D.j)⁻¹)
  left_inv z := by
    have h : (D.pt z D.j - D.p D.j) * (D.v D.j)⁻¹ = z.2 := by
      simp only [pt, Fin.insertNth_apply_same]
      field_simp [D.ne_zero]
      ring
    refine Prod.ext ?_ h
    funext k
    dsimp only
    rw [h]
    simp only [pt, Fin.insertNth_apply_succAbove]
    ring
  right_inv y := by
    funext i
    refine Fin.succAboveCases D.j ?_ (fun k => ?_) i
    · simp only [pt, Fin.insertNth_apply_same]
      field_simp [D.ne_zero]
      ring
    · simp only [pt, Fin.insertNth_apply_succAbove]
      ring
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.succAboveCases D.j ?_ (fun k => ?_) i
    · simp only [pt, Fin.insertNth_apply_same]
      fun_prop
    · simp only [pt, Fin.insertNth_apply_succAbove]
      fun_prop
  continuous_invFun := by fun_prop

theorem homeo_apply (z : (Fin n → ℂ) × ℂ) : D.homeo z = D.pt z := rfl

/-- The polynomials giving the first coordinates. -/
noncomputable def coordW (k : Fin n) : MvPolynomial (Fin (n + 1)) ℂ :=
  X (D.j.succAbove k) - C (D.p (D.j.succAbove k)) -
    C (D.v (D.j.succAbove k)) * ((X D.j - C (D.p D.j)) * C (D.v D.j)⁻¹)

/-- The polynomial giving the last coordinate. -/
noncomputable def coordT : MvPolynomial (Fin (n + 1)) ℂ :=
  (X D.j - C (D.p D.j)) * C (D.v D.j)⁻¹

theorem eval_coordW (y : Fin (n + 1) → ℂ) (k : Fin n) : eval y (D.coordW k) = (D.homeo.symm y).1 k := by
  simp [coordW, homeo]

theorem eval_coordT (y : Fin (n + 1) → ℂ) : eval y D.coordT = (D.homeo.symm y).2 := by
  simp [coordT, homeo]

/-- The family of polynomials in one variable given by a polynomial. -/
noncomputable def hom : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ)[X] :=
  lineHom (fun i => C (D.p i) + D.j.insertNth (α := fun _ => MvPolynomial (Fin n) ℂ) 0 X i)
    (fun i => C (D.v i))

theorem map_hom (w : Fin n → ℂ) (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    (D.hom Q).map (eval w) =
      lineHom (fun i => D.p i + D.j.insertNth (α := fun _ => ℂ) 0 w i) D.v Q := by
  have h := map_lineHom (aeval w : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
    (fun i => C (D.p i) + D.j.insertNth (α := fun _ => MvPolynomial (Fin n) ℂ) 0 X i)
    (fun i => C (D.v i)) Q
  have hw : ((aeval w : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) : MvPolynomial (Fin n) ℂ →+* ℂ) = eval w :=
    coe_aeval_eq_eval w
  rw [hw] at h
  refine h.trans ?_
  congr 2
  · funext i
    rw [map_add, algHom_C]
    congr 1
    refine Fin.succAboveCases D.j ?_ (fun k => ?_) i <;> simp
  · funext i
    simp

theorem eval_map_hom (w : Fin n → ℂ) (t : ℂ) (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    ((D.hom Q).map (eval w)).eval t = eval (D.pt (w, t)) Q := by
  rw [map_hom, eval_lineHom, aeval_eq_eval]
  rfl

/-- A polynomial is *regular* in a line chart if its family has constant nonzero leading coefficient. -/
def IsRegular (Q : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ (D.hom Q).leadingCoeff = C c

variable {D}

theorem IsRegular.of_dvd {Q Q' : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (hd : Q' ∣ Q) :
    D.IsRegular Q' := by
  obtain ⟨c, hc, hQ⟩ := h
  obtain ⟨k, rfl⟩ := hd
  rw [map_mul, leadingCoeff_mul] at hQ
  have h1 : IsUnit ((D.hom Q').leadingCoeff * (D.hom k).leadingCoeff) := by
    rw [hQ]
    exact hc.isUnit.map C
  obtain ⟨c', hc', h'⟩ := isUnit_iff_eq_C_of_isReduced.1 (isUnit_of_mul_isUnit_left h1)
  exact ⟨c', hc'.ne_zero, h'⟩

/-- The leading coefficient of the family. -/
noncomputable def IsRegular.lead {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) : ℂ := h.choose

theorem IsRegular.lead_ne_zero {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) : h.lead ≠ 0 :=
  h.choose_spec.1

/-- The family of `Q`, made monic. -/
noncomputable def IsRegular.family {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ) :
    ℂ[X] := Polynomial.C h.lead⁻¹ * (D.hom Q).map (eval w)

theorem IsRegular.leadingCoeff_map {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ) :
    eval w (D.hom Q).leadingCoeff = h.lead := by
  rw [h.choose_spec.2, eval_C]
  rfl

theorem IsRegular.natDegree_map {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ) :
    ((D.hom Q).map (eval w)).natDegree = (D.hom Q).natDegree :=
  Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by rw [h.leadingCoeff_map]; exact h.lead_ne_zero)

theorem IsRegular.monic {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ) :
    (h.family w).Monic := by
  have h1 : ((D.hom Q).map (eval w)).leadingCoeff = h.lead := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero, h.leadingCoeff_map]
    rw [h.leadingCoeff_map]
    exact h.lead_ne_zero
  rw [Monic, IsRegular.family, leadingCoeff_mul, leadingCoeff_C, h1, inv_mul_cancel₀ h.lead_ne_zero]

theorem IsRegular.natDegree_family {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ) :
    (h.family w).natDegree = (D.hom Q).natDegree := by
  rw [IsRegular.family, natDegree_C_mul (inv_ne_zero h.lead_ne_zero), h.natDegree_map]

theorem IsRegular.eval_family_eq_zero {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ)
    (t : ℂ) : (h.family w).eval t = 0 ↔ eval (D.pt (w, t)) Q = 0 := by
  rw [IsRegular.family, Polynomial.eval_mul, Polynomial.eval_C, eval_map_hom, mul_eq_zero,
    or_iff_right (inv_ne_zero h.lead_ne_zero)]

theorem IsRegular.separable_family {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (w : Fin n → ℂ)
    (hs : ((D.hom Q).map (eval w)).Separable) : (h.family w).Separable :=
  hs.unit_mul (Polynomial.isUnit_C.2 (inv_ne_zero h.lead_ne_zero).isUnit)

theorem IsRegular.continuous_coeff {Q : MvPolynomial (Fin (n + 1)) ℂ} (h : D.IsRegular Q) (i : ℕ) :
    Continuous fun w => (h.family w).coeff i := by
  simp only [IsRegular.family, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  exact continuous_const.mul (MvPolynomial.continuous_eval _)

end LineChart

/-- Let `Q` be squarefree, and `Q(p) ≠ 0` or some partial derivative of `Q` nonzero at `p`. Then there is a line chart
at `p` in which the family of `Q` has constant leading coefficient and simple roots over `0`. -/
theorem exists_lineChart {n : ℕ} (Q : MvPolynomial (Fin (n + 1)) ℂ) (hQ : Squarefree Q)
    (p : Fin (n + 1) → ℂ) (hp : eval p Q ≠ 0 ∨ ∃ i, eval p (pderiv i Q) ≠ 0) :
    ∃ D : LineChart n, D.p = p ∧ D.IsRegular Q ∧ ((D.hom Q).map (eval 0)).Separable := by
  obtain ⟨v, hv, htop, hsep⟩ := exists_line_separable p Q hQ hp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  let D : LineChart n := ⟨j, p, v, hj⟩
  refine ⟨D, rfl, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := lineHom_degree (R := MvPolynomial (Fin n) ℂ)
      (fun i => C (D.p i) + D.j.insertNth (α := fun _ => MvPolynomial (Fin n) ℂ) 0 X i)
      (fun i => C (D.v i)) Q Q.totalDegree le_rfl
    have h3 : (D.hom Q).coeff Q.totalDegree = C (eval v (homogeneousComponent Q.totalDegree Q)) := by
      refine h2.trans ?_
      have h4 : (aeval fun i => (C (D.v i) : MvPolynomial (Fin n) ℂ)) =
          (Algebra.ofId ℂ (MvPolynomial (Fin n) ℂ)).comp (aeval v) := by
        ext i
        simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq, D]
      rw [h4]
      simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_eq_eval]
    have h5 : (D.hom Q).coeff Q.totalDegree ≠ 0 := by
      rw [h3]
      exact fun h => htop (C_injective _ _ (h.trans C_0.symm))
    have h6 : (D.hom Q).natDegree = Q.totalDegree := natDegree_eq_of_le_of_coeff_ne_zero h1 h5
    exact ⟨_, htop, by rw [leadingCoeff, h6, h3]⟩
  · rw [LineChart.map_hom]
    have h1 : (fun i => D.p i + D.j.insertNth (α := fun _ => ℂ) 0 0 i) = p := by
      funext i
      refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp [D]
    rw [h1]
    exact hsep

/-- A family of polynomials with constant leading coefficient and simple roots over `0` has simple roots outside a
hypersurface that does not pass through `0`. -/
theorem LineChart.IsRegular.exists_discriminant {n : ℕ} {D : LineChart n} {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (h : D.IsRegular Q) (hsep : ((D.hom Q).map (eval 0)).Separable) :
    ∃ Δ : MvPolynomial (Fin n) ℂ, eval 0 Δ ≠ 0 ∧
      ∀ w, eval w Δ ≠ 0 → ((D.hom Q).map (eval w)).Separable := by
  let f : (MvPolynomial (Fin n) ℂ)[X] := Polynomial.C (C h.lead⁻¹) * D.hom Q
  have hfmap : ∀ w, f.map (eval w) = h.family w := fun w => by
    simp [f, LineChart.IsRegular.family, Polynomial.map_mul]
  have hlead : (D.hom Q).leadingCoeff = C h.lead := h.choose_spec.2
  have hmonic : f.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlead, ← C_mul, inv_mul_cancel₀ h.lead_ne_zero, C_1]
  have hback : ∀ w, (h.family w).Separable → ((D.hom Q).map (eval w)).Separable := fun w hw => by
    have h1 := hw.unit_mul (Polynomial.isUnit_C.2 h.lead_ne_zero.isUnit)
    rwa [LineChart.IsRegular.family, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ h.lead_ne_zero,
      Polynomial.C_1, one_mul] at h1
  by_cases hdeg : f.natDegree = 0
  · refine ⟨1, by simp, fun w _ => hback w ?_⟩
    rw [← hfmap, eq_one_of_monic_natDegree_zero hmonic hdeg, Polynomial.map_one]
    exact separable_one
  · obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant f (derivative f) le_rfl le_rfl (Or.inl hdeg)
    have hder : ∀ w, (derivative f).map (eval w) = derivative (h.family w) := fun w => by
      rw [← Polynomial.derivative_map, hfmap]
    refine ⟨resultant f (derivative f), ?_, fun w hw => hback w ?_⟩
    · have hdeg0 : (h.family 0).natDegree = f.natDegree := by
        rw [← hfmap]
        exact hmonic.natDegree_map (eval 0)
      have hder0 : (derivative (h.family 0)).natDegree = (derivative f).natDegree := by
        rw [Polynomial.natDegree_derivative, Polynomial.natDegree_derivative, hdeg0]
      have h1 := resultant_map_map f (derivative f) f.natDegree (derivative f).natDegree (eval 0)
      rw [hfmap, hder, ← hdeg0, ← hder0] at h1
      rw [← hdeg0, ← hder0] at *
      rw [← h1]
      exact resultant_ne_zero _ _ (h.separable_family 0 hsep)
    · have h1 := congrArg (Polynomial.map (eval w)) hab
      have h1 : h.family w * a.map (eval w) + derivative (h.family w) * b.map (eval w) =
          Polynomial.C (eval w (resultant f (derivative f))) := by
        rw [← hfmap, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
          ← Polynomial.map_add, h1, Polynomial.map_C]
      have hunit : IsUnit (Polynomial.C (eval w (resultant f (derivative f)))) :=
        Polynomial.isUnit_C.2 (Ne.isUnit hw)
      obtain ⟨u, hu⟩ := hunit
      refine ⟨a.map (eval w) * ↑u⁻¹, b.map (eval w) * ↑u⁻¹, ?_⟩
      have h2 : (u : ℂ[X]) * ↑u⁻¹ = 1 := u.mul_inv
      rw [← hu] at h1
      linear_combination (↑u⁻¹ : ℂ[X]) * h1 + h2

/-- The part of a polynomial without multiple factors has the same zeros. -/
theorem eval_radical_ne_zero_iff {σ : Type*} [Finite σ] (Q : MvPolynomial σ ℂ) (hQ : Q ≠ 0)
    [NormalizationMonoid (MvPolynomial σ ℂ)] (p : σ → ℂ) :
    eval p (UniqueFactorizationMonoid.radical Q) ≠ 0 ↔ eval p Q ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨n, k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hQ
    have h1 := congrArg (eval p) hk
    rw [map_pow, map_mul, h0, zero_mul] at h1
    exact h (eq_zero_of_pow_eq_zero h1)
  · intro h h0
    obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.radical_dvd_self (a := Q)
    apply h
    rw [hk, map_mul, h0, zero_mul]

end MvPolynomial
