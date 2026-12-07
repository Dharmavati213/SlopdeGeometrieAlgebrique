/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceSphere

/-!
# Turns in a punctured disc

Paths of the punctured disc `D(0, ρ) ∖ {0}` that turn around the centre at constant speed:

* `Complex.rot w θ`: the path `s ↦ w exp(2πiθs)` from `w` to `w exp(2πiθ)`;
* `Complex.turn w k`: the loop `s ↦ w exp(2πiks)`, `k` a natural number;
* `Complex.turnClass_eq_pow`: the class of `turn w k` is the `k`-th power of the class of `turn w 1`;
* `Complex.isLoopAround_turn`: `turn w 1` is a loop around `0`;
* `Complex.sphereCoordInv t`: the inverse of the standard coordinate of `ℙ¹(ℂ)` at `t`.

## References

* [A. Hatcher, *Algebraic Topology*, §1.1][hatcher02]
-/

open Set Metric Topology OnePoint

noncomputable section

namespace Path

variable {Y : Type*} [TopologicalSpace Y]

/-- Winding numbers add up under concatenation. -/
lemma WindsAround.trans {j : Y → ℂ} {s : ℂ} {k l : ℤ} {y : Y} {γ γ' : Path y y}
    (h : γ.WindsAround j s k) (h' : γ'.WindsAround j s l) :
    (γ.trans γ').WindsAround j s (k + l) := by
  obtain ⟨Λ, hΛ, hΛ1⟩ := h
  obtain ⟨Λ', hΛ', hΛ'1⟩ := h'
  have h0 : Complex.exp (Λ 1) = Complex.exp (Λ' 0) := by
    have h1 := hΛ 1
    have h2 := hΛ' 0
    rw [γ.target] at h1
    rw [γ'.source] at h2
    exact add_left_cancel (h1.trans h2.symm)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
  let a : Path (Λ 0) (Λ 1) := ⟨Λ, rfl, rfl⟩
  let b : Path (Λ 1) (Λ' 1 + m * (2 * Real.pi * Complex.I)) :=
    ⟨⟨fun t ↦ Λ' t + m * (2 * Real.pi * Complex.I), by fun_prop⟩, hm.symm, rfl⟩
  refine ⟨⟨a.trans b, (a.trans b).continuous⟩, fun t ↦ ?_, ?_⟩
  · refine Path.trans_apply_compat (f := fun z ↦ s + Complex.exp z) (g := j) hΛ (fun t ↦ ?_) t
    change s + Complex.exp (Λ' t + m * (2 * Real.pi * Complex.I)) = _
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact hΛ' t
  · change (a.trans b) 1 = (a.trans b) 0 + _
    rw [Path.target, Path.source, hΛ'1]
    have : Λ' 0 = Λ 0 + 2 * Real.pi * Complex.I * k - m * (2 * Real.pi * Complex.I) := by
      rw [← hΛ1, hm]; ring
    rw [this]
    push_cast
    ring

/-- The constant loop winds `0` times. -/
lemma windsAround_refl {j : Y → ℂ} {s : ℂ} {y : Y} (hy : j y ≠ s) :
    (Path.refl y).WindsAround j s 0 :=
  ⟨ContinuousMap.const _ (Complex.log (j y - s)), fun t ↦ by
    simp [Complex.exp_log (sub_ne_zero.mpr hy)], by simp⟩

end Path

namespace Complex

/-- The punctured disc `D(0, ρ) ∖ {0}`. -/
abbrev PuncturedBall (ρ : ℝ) : Type := ↥(ball (0 : ℂ) ρ \ {0})

variable {ρ : ℝ}

/-- The point `w exp(2πiθ)`. -/
def rotPt (w : PuncturedBall ρ) (θ : ℝ) : PuncturedBall ρ :=
  ⟨w * exp (2 * Real.pi * θ * I), by
    have h : ‖exp (2 * Real.pi * θ * I)‖ = 1 := by
      have := norm_exp_ofReal_mul_I (2 * Real.pi * θ)
      push_cast at this
      exact this
    refine ⟨?_, mul_ne_zero w.2.2 (exp_ne_zero _)⟩
    rw [mem_ball_zero_iff, norm_mul, h, mul_one]
    exact mem_ball_zero_iff.mp w.2.1⟩

@[simp] lemma coe_rotPt (w : PuncturedBall ρ) (θ : ℝ) :
    (rotPt w θ : ℂ) = w * exp (2 * Real.pi * θ * I) := rfl

lemma continuous_rotPt (w : PuncturedBall ρ) : Continuous (rotPt w) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The path `s ↦ w exp(2πiθs)` of the punctured disc. -/
def rot (w : PuncturedBall ρ) (θ : ℝ) : Path w (rotPt w θ) where
  toFun s := rotPt w (θ * s)
  continuous_toFun := (continuous_rotPt w).comp (by fun_prop)
  source' := Subtype.ext (by simp)
  target' := by simp

lemma coe_rot (w : PuncturedBall ρ) (θ : ℝ) (s : unitInterval) :
    (rot w θ s : ℂ) = w * exp (2 * Real.pi * (θ * s : ℝ) * I) := rfl

lemma rotPt_natCast (w : PuncturedBall ρ) (k : ℕ) : rotPt w k = w :=
  Subtype.ext (by
    rw [coe_rotPt]
    have : (2 * Real.pi * ((k : ℝ) : ℂ) * I : ℂ) = (k : ℕ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [this, exp_nat_mul_two_pi_mul_I, mul_one])

/-- The loop `s ↦ w exp(2πiks)` of the punctured disc. -/
def turn (w : PuncturedBall ρ) (k : ℕ) : Path w w := (rot w k).cast rfl (rotPt_natCast w k).symm

lemma coe_turn (w : PuncturedBall ρ) (k : ℕ) (s : unitInterval) :
    (turn w k s : ℂ) = w * exp (2 * Real.pi * ((k : ℝ) * s : ℝ) * I) := rfl

lemma windsAround_turn (w : PuncturedBall ρ) (k : ℕ) :
    (turn w k).WindsAround ((↑) : PuncturedBall ρ → ℂ) 0 k :=
  ⟨⟨fun s ↦ log w + 2 * Real.pi * ((k : ℝ) * s : ℝ) * I, by fun_prop⟩, fun t ↦ by
    rw [zero_add, coe_turn]
    change exp (log w + _) = _
    rw [exp_add, exp_log w.2.2], by
    change log w + 2 * Real.pi * ((k : ℝ) * (1 : unitInterval) : ℝ) * I =
      log w + 2 * Real.pi * ((k : ℝ) * (0 : unitInterval) : ℝ) * I + 2 * Real.pi * I * (k : ℤ)
    simp
    ring⟩

private lemma isEmbedding_val : IsEmbedding ((↑) : PuncturedBall ρ → ℂ) := IsEmbedding.subtypeVal

private lemma pos_of_puncturedBall (w : PuncturedBall ρ) : 0 < ρ :=
  (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp w.2.1)

/-- The class of `turn w k` in the fundamental group of the punctured disc. -/
def turnClass (w : PuncturedBall ρ) (k : ℕ) : FundamentalGroup (PuncturedBall ρ) w :=
  Path.Homotopic.Quotient.mk (turn w k)

/-- The class of `turn w k` is the `k`-th power of the class of `turn w 1`. -/
theorem turnClass_eq_pow (w : PuncturedBall ρ) (k : ℕ) :
    turnClass w k = turnClass w 1 ^ k := by
  have key (k : ℕ) : ∃ γ : Path w w, turnClass w 1 ^ k = Path.Homotopic.Quotient.mk γ ∧
      γ.WindsAround ((↑) : PuncturedBall ρ → ℂ) 0 k := by
    induction k with
    | zero => exact ⟨Path.refl w, by rw [pow_zero]; rfl, Path.windsAround_refl w.2.2⟩
    | succ k ih =>
      obtain ⟨γ, hγ, hw⟩ := ih
      refine ⟨(turn w 1).trans γ, ?_, ?_⟩
      · rw [pow_succ, hγ]
        rfl
      · have := (windsAround_turn w 1).trans hw
        rw [show ((k + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) + k by push_cast; ring]
        exact this
  obtain ⟨γ, hγ, hw⟩ := key k
  rw [hγ]
  exact Path.Homotopic.Quotient.eq.mpr (Path.WindsAround.homotopic (convex_ball 0 ρ) isOpen_ball
    (mem_ball_self (pos_of_puncturedBall w)) isEmbedding_val Subtype.range_coe
    (windsAround_turn w k) hw)

/-- `turn w 1` is a loop around `0`. -/
theorem isLoopAround_turn (w : PuncturedBall ρ) :
    FundamentalGroup.IsLoopAround ((↑) : PuncturedBall ρ → ℂ) 0 (turnClass w 1) :=
  Path.WindsOnceAround.isLoopAround (convex_ball 0 ρ) isOpen_ball
    (mem_ball_self (pos_of_puncturedBall w)) isEmbedding_val Subtype.range_coe
    (windsAround_turn w 1).windsOnceAround

/-! ### The standard coordinates of `ℙ¹(ℂ)` -/

/-- The inverse of the standard coordinate at `t`: `w ↦ a + w` if `t = a` is finite, `w ↦ 1 / w`
if `t = ∞`. -/
def sphereCoordInv (t : OnePoint ℂ) (w : ℂ) : OnePoint ℂ :=
  OnePoint.elim t (sphereInv w) fun a ↦ ((a + w : ℂ) : OnePoint ℂ)

lemma continuous_sphereCoordInv (t : OnePoint ℂ) : Continuous (sphereCoordInv t) := by
  induction t using OnePoint.rec with
  | infty => exact continuous_sphereInv
  | coe a => exact OnePoint.continuous_coe.comp (continuous_const.add continuous_id)

@[simp] lemma sphereCoord_sphereCoordInv (t : OnePoint ℂ) (w : ℂ) :
    sphereCoord t (sphereCoordInv t w) = w := by
  induction t using OnePoint.rec with
  | infty => exact sphereCoord_infty_sphereInv w
  | coe a => exact add_sub_cancel_left a w

@[simp] lemma sphereCoordInv_zero (t : OnePoint ℂ) : sphereCoordInv t 0 = t := by
  induction t using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe a => exact congrArg _ (add_zero a)

lemma sphereCoordInv_sphereCoord {t z : OnePoint ℂ} (h : sphereCoord t z ≠ 0) :
    sphereCoordInv t (sphereCoord t z) = z := by
  induction t using OnePoint.rec with
  | infty =>
    induction z using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe w =>
      have hw : w⁻¹ ≠ 0 := h
      change sphereInv w⁻¹ = _
      simp [sphereInv, show w ≠ 0 from fun h0 ↦ hw (by rw [h0, inv_zero])]
  | coe a =>
    induction z using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe w => exact congrArg _ (add_sub_cancel a w)

lemma sphereCoord_self (t : OnePoint ℂ) : sphereCoord t t = 0 := by
  induction t using OnePoint.rec with
  | infty => rfl
  | coe a => exact sub_self a

end Complex
