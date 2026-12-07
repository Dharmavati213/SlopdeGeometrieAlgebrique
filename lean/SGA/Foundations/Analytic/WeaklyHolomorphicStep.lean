/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import SGA.Foundations.Analytic.WeaklyHolomorphic

/-!
# Weakly holomorphic functions are meromorphic: the inductive step

See `SGA.Foundations.Analytic.WeaklyHolomorphic` for the statement and the idea of the proof. The main result is
`AnalyticGeometry.weaklyHolomorphicPrime`.

* `exists_local_roots`: near a point where a family of polynomials has simple roots and constant degree, the roots are
  holomorphic functions of the parameter.
* `eventually_roots_mem`: the roots of `μ(z, ·)` are points of the zero set of `P`.
-/

open scoped NNReal ENNReal Topology
open Filter Finset MvPowerSeries

noncomputable section

namespace AnalyticGeometry

/-! ### Simple roots depend holomorphically on the parameter -/

section LocalRoots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open Classical in
/-- Near a point where a family of polynomials of degree `n` has only simple roots, the roots are holomorphic functions of
the parameter, and they stay different. -/
theorem exists_local_roots (p : E → Polynomial ℂ) (n : ℕ) (hdeg : ∀ z, (p z).natDegree ≤ n) (z₀ : E)
    (hcoef : ∀ k, ContDiffAt ℂ 1 (fun z ↦ (p z).coeff k) z₀) (hn : (p z₀).coeff n ≠ 0)
    (hsimple : ∀ t, (p z₀).eval t = 0 → (p z₀).derivative.eval t ≠ 0) :
    ∃ g : ℂ → E → ℂ, (∀ t, (p z₀).eval t = 0 → g t z₀ = t ∧ ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (g t) z) ∧
      ∀ᶠ z in 𝓝 z₀, (p z).roots.toFinset = (p z₀).roots.toFinset.image (fun t ↦ g t z) ∧
        Set.InjOn (fun t ↦ g t z) ((p z₀).roots.toFinset : Set ℂ) := by
  have hp0 : p z₀ ≠ 0 := fun h ↦ hn (by rw [h, Polynomial.coeff_zero])
  have hdeg₀ : (p z₀).natDegree = n :=
    le_antisymm (hdeg z₀) (Polynomial.le_natDegree_of_ne_zero hn)
  let F : E × ℂ → ℂ := fun x ↦ ∑ k ∈ Finset.range (n + 1), (p x.1).coeff k * x.2 ^ k
  have hF (z : E) (t : ℂ) : F (z, t) = (p z).eval t :=
    (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg z)) t).symm
  have hFd (t : ℂ) : ContDiffAt ℂ 1 F (z₀, t) := by
    refine ContDiffAt.sum fun k _ ↦ ContDiffAt.mul ?_ (contDiffAt_snd.pow k)
    exact ContDiffAt.comp (z₀, t) (f := Prod.fst) (g := fun z ↦ (p z).coeff k) (hcoef k) contDiffAt_fst
  have hinv (t : ℂ) (ht : (p z₀).eval t = 0) :
      (fderiv ℂ F (z₀, t) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    have h₁ : HasFDerivAt (fun s ↦ F (z₀, s)) (fderiv ℂ F (z₀, t) ∘L ContinuousLinearMap.inr ℂ E ℂ) t := by
      have h₂ : HasFDerivAt F (fderiv ℂ F (z₀, t)) (z₀, t) :=
        ((hFd t).differentiableAt one_ne_zero).hasFDerivAt
      exact h₂.comp t (hasFDerivAt_prodMk_right z₀ t)
    have h₃ : HasFDerivAt (fun s ↦ F (z₀, s))
        (ContinuousLinearMap.toSpanSingleton ℂ ((p z₀).derivative.eval t)) t := by
      have := ((p z₀).hasStrictDerivAt t).hasDerivAt.hasFDerivAt
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hF z₀ s)
    rw [h₁.unique h₃]
    let u : ℂˣ := Units.mk0 _ (hsimple t ht)
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ u, ?_⟩
    ext
    simp [u]
  let g : ℂ → E → ℂ := fun t ↦ if ht : (p z₀).eval t = 0 then
    (hFd t).implicitFunction one_ne_zero (hinv t ht) else fun _ ↦ t
  have hg (t : ℂ) (ht : (p z₀).eval t = 0) : g t = (hFd t).implicitFunction one_ne_zero (hinv t ht) :=
    dite_eq_left ht
  have hg0 (t : ℂ) (ht : (p z₀).eval t = 0) : g t z₀ = t := by
    rw [hg t ht]
    exact (hFd t).implicitFunction_apply_self one_ne_zero (hinv t ht)
  have hgd (t : ℂ) (ht : (p z₀).eval t = 0) : ContDiffAt ℂ 1 (g t) z₀ := by
    rw [hg t ht]
    exact (hFd t).contDiffAt_implicitFunction one_ne_zero (hinv t ht)
  have hgroot (t : ℂ) (ht : (p z₀).eval t = 0) : ∀ᶠ z in 𝓝 z₀, (p z).eval (g t z) = 0 := by
    have h := (hFd t).eventually_apply_implicitFunction one_ne_zero (hinv t ht)
    rw [← hg t ht] at h
    filter_upwards [h] with z hz
    rw [← hF, hz, hF, ht]
  refine ⟨g, fun t ht ↦ ⟨hg0 t ht, ?_⟩, ?_⟩
  · exact ((hgd t ht).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
  · set T := (p z₀).roots.toFinset with hT
    have hmem (t : ℂ) (ht : t ∈ T) : (p z₀).eval t = 0 :=
      (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp ht)
    have hcard : T.card = n := by
      have hsep : (p z₀).roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro t
        rw [Polynomial.count_roots]
        by_contra hc
        have hc' : 1 < (p z₀).rootMultiplicity t := not_le.mp hc
        obtain ⟨h₁, h₂⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).mp hc'
        exact hsimple t h₁ h₂
      rw [hT, Multiset.toFinset_card_of_nodup hsep, ← hdeg₀]
      exact IsAlgClosed.card_roots_eq_natDegree
    have h₁ : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ T, (p z).eval (g t z) = 0 :=
      (eventually_all_finset T).mpr fun t ht ↦ hgroot t (hmem t ht)
    have h₂ : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → g t z ≠ g t' z := by
      refine (eventually_all_finset T).mpr fun t ht ↦ (eventually_all_finset T).mpr fun t' ht' ↦ ?_
      by_cases htt : t = t'
      · exact Eventually.of_forall fun z h ↦ absurd htt h
      · have hc : ContinuousAt (fun z ↦ g t z - g t' z) z₀ :=
          (hgd t (hmem t ht)).continuousAt.sub (hgd t' (hmem t' ht')).continuousAt
        have hne : g t z₀ - g t' z₀ ≠ 0 := by
          rw [hg0 t (hmem t ht), hg0 t' (hmem t' ht')]
          exact sub_ne_zero.mpr htt
        filter_upwards [hc.eventually_ne hne] with z hz _ h
        exact hz (sub_eq_zero.mpr h)
    have h₃ : ∀ᶠ z in 𝓝 z₀, (p z).coeff n ≠ 0 := (hcoef n).continuousAt.eventually_ne hn
    filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
    have hinj : Set.InjOn (fun t ↦ g t z) (T : Set ℂ) := fun t ht t' ht' h ↦ by
      by_contra hne
      exact hz₂ t ht t' ht' hne h
    refine ⟨?_, hinj⟩
    have hpz : p z ≠ 0 := fun h ↦ hz₃ (by rw [h, Polynomial.coeff_zero])
    symm
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpz).mpr (hz₁ t ht))
    · rw [Finset.card_image_of_injOn hinj, hcard]
      exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (hdeg z)

end LocalRoots

/-! ### The roots of `μ(z, ·)` are points of the zero set -/

section Roots

variable {τ : Type} [Fintype τ]

/-- The roots of a Weierstrass polynomial are small. -/
lemma eventually_optionPoint_mem {b : ℕ} (hb : 1 ≤ b) (a : Fin b → convergent τ ℂ)
    (ha : ∀ k, constantCoeff (a k).1 = 0) {W : Set (Option τ → ℂ)} (hW : W ∈ 𝓝 (0 : Option τ → ℂ)) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ t : ℂ, t ^ b = ∑ k : Fin b, tsumEval (a k).1 z * t ^ (k : ℕ) →
      optionPoint z t ∈ W := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  set δ' : ℝ := min (δ / 2) 1 with hδ'_def
  have hδ' : 0 < δ' := lt_min (by linarith) one_pos
  have hδ'δ : δ' < δ := (min_le_left _ _).trans_lt (by linarith)
  set ε : ℝ := δ' ^ b / (2 * b) with hε_def
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hε : 0 < ε := div_pos (pow_pos hδ' b) (by linarith)
  have hεb : ε * b < δ' ^ b := by
    rw [hε_def, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [pow_pos hδ' b]
  have hF₁ : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ i, ‖z i‖ < δ' := by
    filter_upwards [Metric.ball_mem_nhds (0 : τ → ℂ) hδ'] with z hz i
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (norm_le_pi_norm z i).trans_lt hz
  have hF₃ : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ k, ‖tsumEval (a k).1 z‖ ≤ ε := by
    refine eventually_all.mpr fun k ↦ ?_
    have hc := (analyticAt_tsumEval (a k).2).continuousAt
    rw [ContinuousAt, tsumEval_zero_eq_constantCoeff, ha k] at hc
    filter_upwards [hc (Metric.closedBall_mem_nhds 0 hε)] with z hz
    simpa using hz
  filter_upwards [hF₁, hF₃] with z h₁ h₃ t ht
  refine hδW ?_
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ'.le).mpr fun o ↦ ?_) hδ'δ
  cases o with
  | none => exact (norm_lt_of_pow_eq_sum hb hδ' (min_le_right _ _) hεb h₃ ht).le
  | some i => exact (h₁ i).le

lemma eventually_polyAt_derivative (p : Polynomial (convergent τ ℂ)) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), polyAt p.derivative z = (polyAt p z).derivative := by
  have hC (n : ℕ) : tsumEval ((n : convergent τ ℂ) + 1).1 = fun _ ↦ (n : ℂ) + 1 := by
    funext z
    have e : (n : convergent τ ℂ) + 1 = algebraMap ℂ (convergent τ ℂ) ((n : ℂ) + 1) := by simp
    rw [e]
    exact tsumEval_C _
  have h : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ k ∈ Finset.range (p.natDegree + 1),
      tsumEval (p.coeff (k + 1) * ((k : convergent τ ℂ) + 1)).1 z =
        tsumEval (p.coeff (k + 1)).1 z * ((k : ℂ) + 1) :=
    (eventually_all_finset _).mpr fun k _ ↦ by
      filter_upwards [eventually_tsumEval_mul (p.coeff (k + 1)) ((k : convergent τ ℂ) + 1)] with z hz
      rw [hz, hC]
  filter_upwards [h] with z hz
  ext k
  rw [coeff_polyAt, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_polyAt]
  by_cases hk : k < p.natDegree + 1
  · exact hz k (Finset.mem_range.mpr hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, tsumEval_zero', zero_mul]

variable {P : Ideal (convergent (Option τ) ℂ)} {ι : Type} [Finite ι] (s : ι → convergent (Option τ) ℂ)
  {κ : Type} (sQ : κ → convergent τ ℂ) (hsQ : P.comap (algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ)) ≤
    Ideal.span (Set.range sQ)) {μ : Polynomial (convergent τ ℂ)}
  (hμ : ∀ r : Polynomial (convergent τ ℂ), Polynomial.aeval (yVar τ ℂ) r ∈ P →
    ∃ (k : ℕ) (q ρ : Polynomial (convergent τ ℂ)), Polynomial.C μ.leadingCoeff ^ k * r = μ * q + ρ ∧
      ∀ i, ρ.coeff i ∈ P.comap (algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ)))

include hsQ hμ in
/-- A root of `μ(z, ·)` is a root of `r(z, ·)` if `r(y) ∈ P`. -/
lemma eventually_eval_eq_zero (r : Polynomial (convergent τ ℂ)) (hr : Polynomial.aeval (yVar τ ℂ) r ∈ P) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), ZeroLocus sQ z → tsumEval μ.leadingCoeff.1 z ≠ 0 → ∀ t : ℂ,
      (polyAt μ z).eval t = 0 → (polyAt r z).eval t = 0 := by
  obtain ⟨k, q, ρ, e, hρ⟩ := hμ r hr
  have hρ0 : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ i ∈ Finset.range (ρ.natDegree + 1),
      ZeroLocus sQ z → tsumEval (ρ.coeff i).1 z = 0 :=
    (eventually_all_finset _).mpr fun i _ ↦ span_le_vanishingIdeal sQ (hsQ (hρ i))
  filter_upwards [hρ0, eventually_polyAt_mul (Polynomial.C μ.leadingCoeff ^ k) r,
    eventually_polyAt_C_pow μ.leadingCoeff k, eventually_polyAt_add (μ * q) ρ,
    eventually_polyAt_mul μ q] with z h₁ h₂ h₃ h₄ h₅ hz hc t ht
  have hρz : polyAt ρ z = 0 := by
    rw [polyAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [h₁ i hi hz, Polynomial.monomial_zero_right]
  have e' : Polynomial.C (tsumEval μ.leadingCoeff.1 z ^ k) * polyAt r z = polyAt μ z * polyAt q z := by
    rw [← h₃, ← h₂, e, h₄, h₅, hρz, add_zero]
  have e'' := congrArg (Polynomial.eval t) e'
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, ht, zero_mul] at e''
  exact (mul_eq_zero.mp e'').resolve_left (pow_ne_zero k hc)

include hsQ hμ in
/-- The roots of `μ(z, ·)` are points of the zero set of `P`, near `0`. -/
theorem eventually_roots_mem {b : ℕ} (hb : 1 ≤ b) (a : Fin b → convergent τ ℂ)
    (ha : ∀ k, constantCoeff (a k).1 = 0) (hω : weierstrassPoly a ∈ P) (hs : ∀ i, s i ∈ P)
    {W : Set (Option τ → ℂ)} (hW : W ∈ 𝓝 (0 : Option τ → ℂ)) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), ZeroLocus sQ z → tsumEval μ.leadingCoeff.1 z ≠ 0 → ∀ t : ℂ,
      (polyAt μ z).eval t = 0 → optionPoint z t ∈ W ∧ ZeroLocus s (optionPoint z t) := by
  classical
  -- the Weierstrass polynomial, as a polynomial in `y`
  let ωX : Polynomial (convergent τ ℂ) := Polynomial.X ^ b -
    ∑ k : Fin b, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)
  have hωX : Polynomial.aeval (yVar τ ℂ) ωX = weierstrassPoly a := by
    simp [ωX, weierstrassPoly]
  have hωcoeff (k : ℕ) : ωX.coeff k = if k = b then 1 else if hk : k < b then -a ⟨k, hk⟩ else 0 := by
    simp only [ωX, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul]
    by_cases hkb : k = b
    · subst hkb
      simp only [ite_true]
      rw [Finset.sum_eq_zero, sub_zero]
      intro j _
      rw [ite_eq_right (by have := j.2; omega), mul_zero]
    · rw [ite_eq_right hkb, ite_eq_right hkb, zero_sub]
      by_cases hk : k < b
      · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hj
          rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), mul_zero]
        · simp
      · rw [dite_eq_right hk, Finset.sum_eq_zero, neg_zero]
        intro j _
        rw [ite_eq_right (by have := j.2; omega), mul_zero]
  have hneg (f : convergent τ ℂ) (z : τ → ℂ) : tsumEval (-f).1 z = -tsumEval f.1 z := by
    simp [tsumEval, tsum_neg]
  have hωeval (z : τ → ℂ) (t : ℂ) : (polyAt ωX z).eval t =
      t ^ b - ∑ k : Fin b, tsumEval (a k).1 z * t ^ (k : ℕ) := by
    have hd : (polyAt ωX z).natDegree < b + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      rw [coeff_polyAt, hωcoeff, ite_eq_right (by omega), dite_eq_right (by omega), tsumEval_zero']
    rw [Polynomial.eval_eq_sum_range' hd, Finset.sum_range_succ]
    have h₁ : (polyAt ωX z).coeff b = 1 := by
      rw [coeff_polyAt, hωcoeff, ite_eq_left rfl]
      exact tsumEval_one
    have h₂ : ∑ x ∈ Finset.range b, (polyAt ωX z).coeff x * t ^ x =
        -∑ k : Fin b, tsumEval (a k).1 z * t ^ (k : ℕ) := by
      rw [Finset.sum_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_polyAt, hωcoeff, ite_eq_right (by have := k.2; omega), dite_eq_left k.2, hneg, neg_mul]
    rw [h₁, h₂]
    ring
  -- division of the generators
  have hreg := isRegularOfOrder_weierstrassPoly a ha
  choose q hq r hr hlow heq using fun i ↦ exists_weierstrassDiv (weierstrassPoly a).2 hreg (s i).2
  let qc : ι → convergent (Option τ) ℂ := fun i ↦ ⟨q i, hq i⟩
  let rc : ι → convergent (Option τ) ℂ := fun i ↦ ⟨r i, hr i⟩
  have hsqr : ∀ i, s i = weierstrassPoly a * qc i + rc i := fun i ↦ Subtype.ext (heq i)
  have hrP : ∀ i, rc i ∈ P := fun i ↦ by
    have : rc i = s i - weierstrassPoly a * qc i := by rw [hsqr i]; ring
    rw [this]
    exact P.sub_mem (hs i) (P.mul_mem_right _ hω)
  let rX : ι → Polynomial (convergent τ ℂ) := fun i ↦ ∑ k : Fin b,
    Polynomial.C ⟨yCoeff k (r i), yCoeff_mem_convergent k (hr i)⟩ * Polynomial.X ^ (k : ℕ)
  have hrX : ∀ i, Polynomial.aeval (yVar τ ℂ) (rX i) = rc i := fun i ↦ by
    apply Subtype.ext
    change _ = r i
    rw [(hlow i).eq_sum, Finset.sum_range]
    simp only [rX, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      algebraMap_convergent_option, coe_renameSomeHom]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- identities near `0`
  have hE : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), x ∈ W ∧
      tsumEval (weierstrassPoly a).1 x = (polyAt ωX fun i ↦ x (some i)).eval (x none) ∧
      (∀ i, tsumEval (s i).1 x = tsumEval (weierstrassPoly a).1 x * tsumEval (qc i).1 x + tsumEval (rc i).1 x) ∧
      ∀ i, tsumEval (rc i).1 x = (polyAt (rX i) fun i ↦ x (some i)).eval (x none) := by
    have h₁ : ∀ i, ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval (s i).1 x =
        tsumEval (weierstrassPoly a).1 x * tsumEval (qc i).1 x + tsumEval (rc i).1 x := fun i ↦ by
      rw [hsqr i]
      exact eventually_tsumEval_mul_add _ _ _
    have h₂ : ∀ i, ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval (rc i).1 x =
        (polyAt (rX i) fun i ↦ x (some i)).eval (x none) := fun i ↦ by
      rw [← hrX i]
      exact eventually_tsumEval_aeval _
    have h₃ := eventually_tsumEval_aeval ωX
    rw [hωX] at h₃
    filter_upwards [hW, h₃, eventually_all.mpr h₁, eventually_all.mpr h₂] with x h₀ h₁ h₂ h₃
    exact ⟨h₀, h₁, h₂, h₃⟩
  have hpts := eventually_optionPoint_mem hb a ha hE
  have h₁ := eventually_eval_eq_zero sQ hsQ hμ ωX (by rw [hωX]; exact hω)
  have h₂ : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ i, ZeroLocus sQ z → tsumEval μ.leadingCoeff.1 z ≠ 0 → ∀ t : ℂ,
      (polyAt μ z).eval t = 0 → (polyAt (rX i) z).eval t = 0 :=
    eventually_all.mpr fun i ↦ eventually_eval_eq_zero sQ hsQ hμ (rX i) (by rw [hrX]; exact hrP i)
  filter_upwards [hpts, h₁, h₂] with z hz₁ hz₂ hz₃ hzQ hc t ht
  have hω0 := hz₂ hzQ hc t ht
  have hmem := hz₁ t (by rw [hωeval] at hω0; exact sub_eq_zero.mp hω0)
  obtain ⟨hxW, hx₁, hx₂, hx₃⟩ := hmem
  refine ⟨hxW, fun i ↦ ?_⟩
  rw [hx₂ i, hx₃ i, hx₁]
  change (polyAt ωX z).eval t * _ + (polyAt (rX i) z).eval t = 0
  rw [hω0, hz₃ i hzQ hc t ht, zero_mul, add_zero]

end Roots

/-! ### The inductive step -/

section Step

variable {τ : Type} [Fintype τ]

/-- The coordinates `z` of a point `(z, t)`. -/
abbrev optionRest (x : Option τ → ℂ) : τ → ℂ := fun i ↦ x (some i)

omit [Fintype τ] in
lemma tendsto_optionRest : Tendsto (optionRest (τ := τ)) (𝓝 0) (𝓝 0) := by
  have h : Continuous (optionRest (τ := τ)) := continuous_pi fun i ↦ continuous_apply (some i)
  exact h.tendsto' 0 0 rfl

omit [Fintype τ] in
lemma optionPoint_optionRest (x : Option τ → ℂ) : optionPoint (optionRest x) (x none) = x := by
  funext o
  cases o <;> rfl

lemma eventually_tsumEval_algebraMap (d : convergent τ ℂ) :
    ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval (algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ) d).1 x =
      tsumEval d.1 (optionRest x) :=
  eventually_of_germEval_eq (germEval_algebraMap d)

/-- If `d - v w` is in the ideal of `s`, then `d = v w` on the zero set of `s`. -/
lemma eventually_eq_mul_of_mem {ι : Type*} (s : ι → convergent (Option τ) ℂ) {d : convergent τ ℂ}
    {v w : convergent (Option τ) ℂ}
    (h : algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ) d - v * w ∈ Ideal.span (Set.range s)) :
    ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), ZeroLocus s x →
      tsumEval d.1 (optionRest x) = tsumEval v.1 x * tsumEval w.1 x := by
  have h₁ := span_le_vanishingIdeal s h
  have h₂ := eventually_tsumEval_mul_add v w (algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ) d - v * w)
  rw [add_sub_cancel] at h₂
  filter_upwards [h₁, h₂, eventually_tsumEval_algebraMap d] with x hx₁ hx₂ hx₃ hx
  rw [← hx₃, hx₂, hx₁ hx, add_zero]

lemma differentiableAt_optionPoint {g : (τ → ℂ) → ℂ} {z : τ → ℂ} (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun z ↦ optionPoint z (g z)) z := by
  refine differentiableAt_pi.mpr fun o ↦ ?_
  cases o with
  | none => exact hg
  | some i => exact (differentiableAt_apply i z)

open Classical in
/-- The sums `∑ₜ φ(z, t) tᵏ` over the roots of `μ(z, ·)`. -/
def rootSum (μ : Polynomial (convergent τ ℂ)) (φ : (Option τ → ℂ) → ℂ) (k : ℕ) (z : τ → ℂ) : ℂ :=
  ∑ t ∈ (polyAt μ z).roots.toFinset, φ (optionPoint z t) * t ^ k

open Classical in
/-- The sums `∑ₜ φ(z, t) tᵏ` are bounded and locally holomorphic. -/
lemma isWeaklyHolomorphic_rootSum {μ : Polynomial (convergent τ ℂ)} {φ : (Option τ → ℂ) → ℂ}
    {Z : (Option τ → ℂ) → Prop} {ZQ : (τ → ℂ) → Prop} {H : convergent τ ℂ} {C : ℝ}
    (hc : ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval H.1 z ≠ 0 → tsumEval μ.leadingCoeff.1 z ≠ 0)
    (hkey : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ZQ z → tsumEval H.1 z ≠ 0 → ∀ t : ℂ, (polyAt μ z).eval t = 0 →
      Z (optionPoint z t) ∧ IsLocallyHolomorphicAt Z φ (optionPoint z t) ∧ ‖φ (optionPoint z t)‖ ≤ C ∧
        ‖t‖ ≤ 1 ∧ (polyAt μ z).derivative.eval t ≠ 0) (k : ℕ) :
    IsWeaklyHolomorphic ZQ (tsumEval H.1) (rootSum μ φ k) := by
  have hcoefan : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ j ∈ Finset.range (μ.natDegree + 1),
      AnalyticAt ℂ (tsumEval (μ.coeff j).1) z :=
    (eventually_all_finset _).mpr fun j _ ↦ (analyticAt_tsumEval (μ.coeff j).2).eventually_analyticAt
  constructor
  · filter_upwards [hkey.eventually_nhds, hcoefan, hc, (analyticAt_tsumEval H.2).eventually_analyticAt]
      with z₀ hk0 han hcz hHan hz₀ hHz₀
    have hk := hk0.self_of_nhds hz₀ hHz₀
    obtain ⟨g, hg, hgroots⟩ := exists_local_roots (polyAt μ) μ.natDegree (natDegree_polyAt_le μ) z₀
      (fun j ↦ by
        have e : (fun z ↦ (polyAt μ z).coeff j) = tsumEval (μ.coeff j).1 := funext fun z ↦ coeff_polyAt μ z j
        rw [e]
        by_cases hj : j < μ.natDegree + 1
        · exact (han j (Finset.mem_range.mpr hj)).contDiffAt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          have e' : tsumEval (0 : convergent τ ℂ).1 = fun _ ↦ 0 := funext tsumEval_zero'
          rw [e']
          exact contDiffAt_const)
      (by rw [coeff_polyAt]; exact hcz hHz₀) (fun t ht ↦ (hk t ht).2.2.2.2)
    set T := (polyAt μ z₀).roots.toFinset with hT
    have hp0 : polyAt μ z₀ ≠ 0 := fun h ↦ hcz hHz₀ (by
      have e := coeff_polyAt μ z₀ μ.natDegree
      rw [h, Polynomial.coeff_zero] at e
      exact e.symm)
    have hTroot (t : ℂ) (ht : t ∈ T) : (polyAt μ z₀).eval t = 0 :=
      (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp ht)
    have hF : ∀ t : ℂ, ∃ F : (Option τ → ℂ) → ℂ, t ∈ T →
        (∀ᶠ w in 𝓝 (optionPoint z₀ t), DifferentiableAt ℂ F w) ∧
          ∀ᶠ w in 𝓝 (optionPoint z₀ t), Z w → φ w = F w := fun t ↦ by
      by_cases ht : t ∈ T
      · obtain ⟨F, hF⟩ := (hk t (hTroot t ht)).2.1
        exact ⟨F, fun _ ↦ hF⟩
      · exact ⟨0, fun h ↦ absurd h ht⟩
    choose F hF using hF
    -- the point of a sheet depends continuously on `z`
    have hcont (t : ℂ) (ht : t ∈ T) :
        Tendsto (fun z ↦ optionPoint z (g t z)) (𝓝 z₀) (𝓝 (optionPoint z₀ t)) := by
      have h := (differentiableAt_optionPoint (hg t (hTroot t ht)).2.self_of_nhds).continuousAt
      rw [ContinuousAt, (hg t (hTroot t ht)).1] at h
      exact h
    refine ⟨fun z ↦ ∑ t ∈ T, F t (optionPoint z (g t z)) * g t z ^ k, ?_, ?_⟩
    · have h : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ T, DifferentiableAt ℂ (g t) z ∧
          DifferentiableAt ℂ (F t) (optionPoint z (g t z)) :=
        (eventually_all_finset T).mpr fun t ht ↦
          (hg t (hTroot t ht)).2.and ((hcont t ht).eventually (hF t ht).1)
      filter_upwards [h] with z hz
      refine DifferentiableAt.fun_sum fun t ht ↦ DifferentiableAt.mul ?_ ((hz t ht).1.pow k)
      exact DifferentiableAt.comp z (hz t ht).2 (differentiableAt_optionPoint (hz t ht).1)
    · have h : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ T, Z (optionPoint z (g t z)) → φ (optionPoint z (g t z)) =
          F t (optionPoint z (g t z)) :=
        (eventually_all_finset T).mpr fun t ht ↦ (hcont t ht).eventually (hF t ht).2
      filter_upwards [h, hgroots, hk0, hHan.continuousAt.eventually_ne hHz₀] with z hz₁ hz₂ hz₃ hz₄ hzQ
      rw [rootSum, hz₂.1, Finset.sum_image hz₂.2]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hz₁ t ht]
      refine (hz₃ hzQ hz₄ (g t z) ?_).1
      have hmem : g t z ∈ (polyAt μ z).roots.toFinset := by
        rw [hz₂.1]
        exact Finset.mem_image_of_mem _ ht
      exact (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hmem)).2
  · refine ⟨μ.natDegree * max C 0, ?_⟩
    filter_upwards [hkey] with z hz hzQ hHz
    have hle : ∀ t ∈ (polyAt μ z).roots.toFinset, ‖φ (optionPoint z t) * t ^ k‖ ≤ max C 0 := fun t ht ↦ by
      obtain ⟨-, -, h₁, h₂, -⟩ := hz hzQ hHz t (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp ht)).2
      rw [norm_mul, norm_pow]
      calc ‖φ (optionPoint z t)‖ * ‖t‖ ^ k ≤ max C 0 * 1 :=
            mul_le_mul (h₁.trans (le_max_left _ _)) (pow_le_one₀ (norm_nonneg _) h₂)
              (pow_nonneg (norm_nonneg _) _) (le_max_right _ _)
        _ = max C 0 := mul_one _
    calc ‖rootSum μ φ k z‖ ≤ ∑ t ∈ (polyAt μ z).roots.toFinset, ‖φ (optionPoint z t) * t ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t ∈ (polyAt μ z).roots.toFinset, max C 0 := Finset.sum_le_sum hle
      _ = (polyAt μ z).roots.toFinset.card * max C 0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ μ.natDegree * max C 0 := by
          refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
          exact_mod_cast ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
            (natDegree_polyAt_le μ z)

open Classical in
/-- The inductive step: the case of a prime ideal that contains an element regular in the last variable. -/
theorem weaklyHolomorphic_of_isRegularOfOrder (H : WeaklyHolomorphicPrime τ)
    {P : Ideal (convergent (Option τ) ℂ)} [hP : P.IsPrime] {g : convergent (Option τ) ℂ}
    (hgP : g ∈ P) {b : ℕ} (hreg : IsRegularOfOrder b g.1) {ι : Type} [Finite ι]
    (s : ι → convergent (Option τ) ℂ) (hs : Ideal.span (Set.range s) = P)
    {h : convergent (Option τ) ℂ} (hh : h ∉ P) {φ : (Option τ → ℂ) → ℂ}
    (hφ : IsWeaklyHolomorphic (ZeroLocus s) (tsumEval h.1) φ) :
    ∃ a b : convergent (Option τ) ℂ, b ∉ P ∧ ∀ᶠ z in 𝓝 (0 : Option τ → ℂ), ZeroLocus s z →
      tsumEval h.1 z ≠ 0 → tsumEval b.1 z * φ z = tsumEval a.1 z := by
  /- A Weierstrass polynomial in `P`. -/
  obtain ⟨u, hu, -, r, hr, hlow, hr0, hgu⟩ := exists_weierstrassPreparation g.2 hreg
  let a₀ : Fin b → convergent τ ℂ := fun k ↦ ⟨yCoeff k r, yCoeff_mem_convergent k hr⟩
  have ha₀ : ∀ k, constantCoeff (a₀ k).1 = 0 := fun k ↦ constantCoeff_yCoeff hr0 k
  have hωg : weierstrassPoly a₀ = g * ⟨u, hu⟩ := by
    apply Subtype.ext
    rw [coe_weierstrassPoly, MulMemClass.coe_mul, hgu, hlow.eq_sum, Finset.sum_range]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hωP : weierstrassPoly a₀ ∈ P := hωg ▸ P.mul_mem_right _ hgP
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      exfalso
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one]
      simpa [weierstrassPoly] using hωP
    · exact hb0
  /- The ideal `Q = P ∩ ℂ{z}` and its generators. -/
  set Q := P.comap (algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ)) with hQ
  have hQprime : Q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian Q : Q.FG)
  let sQ : S → convergent τ ℂ := Subtype.val
  have hsQ : Ideal.span (Set.range sQ) = Q := by
    rw [← hS]
    congr 1
    ext x
    simp [sQ]
  /- Integrality over `ℂ{z}` modulo `P`. -/
  have hfin : Module.Finite (convergent τ ℂ) (convergent (Option τ) ℂ ⧸ P) := by
    have h₁ := module_finite_quotient (weierstrassPoly a₀) (isRegularOfOrder_weierstrassPoly a₀ ha₀)
    have hle : Ideal.span {weierstrassPoly a₀} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hωP
    refine Module.Finite.of_surjective (Ideal.Quotient.factorₐ (convergent τ ℂ) hle).toLinearMap
      fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩
  have hint (f : convergent (Option τ) ℂ) : ∃ p : Polynomial (convergent τ ℂ), p.Monic ∧
      Polynomial.aeval f p ∈ P := by
    have : Algebra.IsIntegral (convergent τ ℂ) (convergent (Option τ) ℂ ⧸ P) :=
      Algebra.IsIntegral.of_finite _ _
    obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := convergent τ ℂ)
      (A := convergent (Option τ) ℂ ⧸ P) (Ideal.Quotient.mk P f)
    refine ⟨p, hpm, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ (convergent τ ℂ) P) f p
    rw [Ideal.Quotient.mkₐ_eq_mk] at e
    rw [← e, Polynomial.aeval_def]
    exact hp
  have hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : convergent τ ℂ) := fun n hn ↦ by
    have e : (n : convergent τ ℂ) = algebraMap ℂ (convergent τ ℂ) (n : ℂ) := by simp
    rw [e]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)).map _
  /- The polynomial `μ`, and the elements of `ℂ{z}` that must not vanish. -/
  obtain ⟨μ, hμc, hμP, hμ', hμ⟩ := WeaklyHolomorphic.exists_minimal_polynomial P (yVar τ ℂ) hunit
    (hint (yVar τ ℂ))
  obtain ⟨d, v, hd, hdv⟩ := WeaklyHolomorphic.exists_multiple_mem P hμ' (hint _)
  obtain ⟨h₁, v₁, hh₁, hv₁⟩ := WeaklyHolomorphic.exists_multiple_mem P hh (hint h)
  let Hc : convergent τ ℂ := μ.leadingCoeff * d * h₁
  have hHc : Hc ∉ Q := fun hmem ↦ by
    rcases hQprime.mem_or_mem hmem with h' | h'
    · rcases hQprime.mem_or_mem h' with h'' | h''
      exacts [hμc h'', hd h'']
    · exact hh₁ h'
  have hHcz : ∀ᶠ z in 𝓝 (0 : τ → ℂ),
      tsumEval Hc.1 z = tsumEval μ.leadingCoeff.1 z * tsumEval d.1 z * tsumEval h₁.1 z := by
    filter_upwards [eventually_tsumEval_mul (μ.leadingCoeff * d) h₁,
      eventually_tsumEval_mul μ.leadingCoeff d] with z hz₁ hz₂
    rw [hz₁, hz₂]
  /- Identities near `0` in `ℂ^{Option τ}`. -/
  obtain ⟨C, hC⟩ := hφ.bounded
  have hder : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval (Polynomial.aeval (yVar τ ℂ) μ.derivative).1 x =
      (polyAt μ (optionRest x)).derivative.eval (x none) := by
    filter_upwards [eventually_tsumEval_aeval μ.derivative,
      tendsto_optionRest.eventually (eventually_polyAt_derivative μ)] with x hx₁ hx₂
    rw [hx₁]
    change (polyAt μ.derivative (optionRest x)).eval (x none) = _
    rw [hx₂]
  have hone : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), ‖x none‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Option τ → ℂ) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact (norm_le_pi_norm x none).trans hx.le
  have hW : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ),
      (ZeroLocus s x → tsumEval h.1 x ≠ 0 → IsLocallyHolomorphicAt (ZeroLocus s) φ x) ∧
      (ZeroLocus s x → tsumEval h.1 x ≠ 0 → ‖φ x‖ ≤ C) ∧
      (ZeroLocus s x → tsumEval d.1 (optionRest x) =
        tsumEval v.1 x * (polyAt μ (optionRest x)).derivative.eval (x none)) ∧
      (ZeroLocus s x → tsumEval h₁.1 (optionRest x) = tsumEval v₁.1 x * tsumEval h.1 x) ∧ ‖x none‖ ≤ 1 := by
    filter_upwards [hφ.holomorphic, hC, eventually_eq_mul_of_mem s (hs ▸ hdv),
      eventually_eq_mul_of_mem s (hs ▸ hv₁), hder, hone] with x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆
    exact ⟨hx₁, hx₂, fun hx ↦ by rw [← hx₅]; exact hx₃ hx, hx₄, hx₆⟩
  have hroots := eventually_roots_mem s sQ hsQ.ge hμ hb a₀ ha₀ hωP
    (fun i ↦ hs ▸ Ideal.subset_span ⟨i, rfl⟩) hW
  have hkey : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ZeroLocus sQ z → tsumEval Hc.1 z ≠ 0 → ∀ t : ℂ,
      (polyAt μ z).eval t = 0 → ZeroLocus s (optionPoint z t) ∧
        IsLocallyHolomorphicAt (ZeroLocus s) φ (optionPoint z t) ∧ ‖φ (optionPoint z t)‖ ≤ C ∧ ‖t‖ ≤ 1 ∧
          (polyAt μ z).derivative.eval t ≠ 0 := by
    filter_upwards [hroots, hHcz] with z hz hHz hzQ hne t ht
    rw [hHz] at hne
    have hc0 : tsumEval μ.leadingCoeff.1 z ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hd0 : tsumEval d.1 z ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hh0 : tsumEval h₁.1 z ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨⟨hx₁, hx₂, hx₃, hx₄, hx₅⟩, hxZ⟩ := hz hzQ hc0 t ht
    have hhx : tsumEval h.1 (optionPoint z t) ≠ 0 := fun h0 ↦ hh0 (by
      have := hx₄ hxZ
      rw [h0, mul_zero] at this
      exact this)
    refine ⟨hxZ, hx₁ hxZ hhx, hx₂ hxZ hhx, hx₅, fun h0 ↦ hd0 ?_⟩
    have e : tsumEval d.1 z = tsumEval v.1 (optionPoint z t) * (polyAt μ z).derivative.eval t := hx₃ hxZ
    rw [e, h0, mul_zero]
  /- The power sums are meromorphic, by induction. -/
  have hc : ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval Hc.1 z ≠ 0 → tsumEval μ.leadingCoeff.1 z ≠ 0 := by
    filter_upwards [hHcz] with z hHz hne
    rw [hHz] at hne
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  choose α β hβ hαβ using fun k ↦ H Q hQprime S sQ hsQ Hc hHc _
    (isWeaklyHolomorphic_rootSum (φ := φ) hc hkey k)
  let n := μ.natDegree
  let βp : convergent τ ℂ := ∏ j ∈ Finset.range n, β j
  let αp : ℕ → convergent τ ℂ := fun k ↦ α k * ∏ j ∈ (Finset.range n).erase k, β j
  have hβp : βp ∉ Q := fun hmem ↦ by
    obtain ⟨j, -, hj⟩ := hQprime.prod_mem_iff.mp hmem
    exact hβ j hj
  have hαp : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ZeroLocus sQ z → tsumEval Hc.1 z ≠ 0 → ∀ k ∈ Finset.range n,
      tsumEval (αp k).1 z = tsumEval βp.1 z * rootSum μ φ k z := by
    have h₂ : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ k ∈ Finset.range n,
        tsumEval (αp k).1 z = tsumEval (α k).1 z * ∏ j ∈ (Finset.range n).erase k, tsumEval (β j).1 z :=
      (eventually_all_finset _).mpr fun k _ ↦ by
        filter_upwards [eventually_tsumEval_mul (α k) (∏ j ∈ (Finset.range n).erase k, β j),
          eventually_tsumEval_prod ((Finset.range n).erase k) β] with z hz₁ hz₂
        rw [hz₁, hz₂]
    filter_upwards [h₂, eventually_tsumEval_prod (Finset.range n) β,
      (eventually_all_finset (Finset.range n)).mpr fun k _ ↦ hαβ k] with z hz₁ hz₂ hz₃ hzQ hne k hk
    rw [hz₁ k hk, hz₂, ← Finset.mul_prod_erase _ _ hk, ← hz₃ k hk hzQ hne]
    ring
  /- The quotient. -/
  let aB : convergent τ ℂ →+* convergent (Option τ) ℂ := algebraMap (convergent τ ℂ) (convergent (Option τ) ℂ)
  let num : convergent (Option τ) ℂ := aB Hc * ∑ m ∈ Finset.range (n + 1), aB (μ.coeff m) *
    ∑ l ∈ Finset.range m, yVar τ ℂ ^ l * aB (αp (m - 1 - l))
  let den : convergent (Option τ) ℂ := aB Hc * aB βp * Polynomial.aeval (yVar τ ℂ) μ.derivative
  refine ⟨num, den, fun hmem ↦ ?_, ?_⟩
  · rcases hP.mem_or_mem hmem with h' | h'
    · rcases hP.mem_or_mem h' with h'' | h''
      exacts [hHc h'', hβp h'']
    · exact hμ' h'
  have hnum : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval num.1 x = tsumEval Hc.1 (optionRest x) *
      ∑ m ∈ Finset.range (n + 1), tsumEval (μ.coeff m).1 (optionRest x) *
        ∑ l ∈ Finset.range m, x none ^ l * tsumEval (αp (m - 1 - l)).1 (optionRest x) := by
    have e : germEval (Option τ) ℂ num = Germ.coeRingHom _
        ((fun x : Option τ → ℂ ↦ tsumEval Hc.1 fun i ↦ x (some i)) * ∑ m ∈ Finset.range (n + 1),
          (fun x : Option τ → ℂ ↦ tsumEval (μ.coeff m).1 fun i ↦ x (some i)) * ∑ l ∈ Finset.range m,
            (fun x : Option τ → ℂ ↦ x none) ^ l *
              (fun x : Option τ → ℂ ↦ tsumEval (αp (m - 1 - l)).1 fun i ↦ x (some i))) := by
      simp only [num, aB, map_sum, map_mul, map_pow, germEval_algebraMap, germEval_yVar]
    filter_upwards [eventually_of_germEval_eq e] with x hx
    rw [hx]
    simp [Finset.sum_apply]
  have hden : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval den.1 x = tsumEval Hc.1 (optionRest x) *
      tsumEval βp.1 (optionRest x) * (polyAt μ (optionRest x)).derivative.eval (x none) := by
    have e : germEval (Option τ) ℂ (aB Hc * aB βp * Polynomial.aeval (yVar τ ℂ) μ.derivative) =
        Germ.coeRingHom _ ((fun x : Option τ → ℂ ↦ tsumEval Hc.1 fun i ↦ x (some i)) *
          (fun x : Option τ → ℂ ↦ tsumEval βp.1 fun i ↦ x (some i)) *
            tsumEval (Polynomial.aeval (yVar τ ℂ) μ.derivative).1) := by
      simp only [aB, map_mul, germEval_algebraMap]
      rw [germEval_apply]
    filter_upwards [eventually_of_germEval_eq e, hder] with x hx hx'
    rw [← hx']
    exact hx
  have hsQx : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), ZeroLocus s x → ZeroLocus sQ (optionRest x) := by
    have h' : ∀ j : S, ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), ZeroLocus s x → tsumEval (sQ j).1 (optionRest x) = 0 := by
      intro j
      have hj : sQ j ∈ Q := hsQ ▸ Ideal.subset_span ⟨j, rfl⟩
      have hj' : aB (sQ j) ∈ Ideal.span (Set.range s) := hs ▸ hj
      filter_upwards [span_le_vanishingIdeal s hj', eventually_tsumEval_algebraMap (sQ j)] with x hx₁ hx₂ hx
      rw [← hx₂]
      exact hx₁ hx
    filter_upwards [eventually_all.mpr h'] with x hx hZ j
    exact hx j hZ
  have hμx : ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), ZeroLocus s x → (polyAt μ (optionRest x)).eval (x none) = 0 := by
    have hμP' : Polynomial.aeval (yVar τ ℂ) μ ∈ Ideal.span (Set.range s) := hs ▸ hμP
    filter_upwards [span_le_vanishingIdeal s hμP', eventually_tsumEval_aeval μ] with x hx₁ hx₂ hx
    exact hx₂.symm.trans (hx₁ hx)
  filter_upwards [hnum, hden, hsQx, hμx, tendsto_optionRest.eventually hkey,
    tendsto_optionRest.eventually hαp, tendsto_optionRest.eventually hc]
    with x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hxZ _
  rw [hx₁, hx₂]
  by_cases hH0 : tsumEval Hc.1 (optionRest x) = 0
  · rw [hH0]
    ring
  have hzQ := hx₃ hxZ
  set z := optionRest x with hz
  have hc0 := hx₇ hH0
  have hdeg : (polyAt μ z).natDegree = n := by
    refine le_antisymm (natDegree_polyAt_le μ z) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_polyAt]
    exact hc0
  have hp0 : polyAt μ z ≠ 0 := fun h' ↦ hc0 (by
    have e := coeff_polyAt μ z n
    rw [h', Polynomial.coeff_zero] at e
    exact e.symm)
  have hint' := WeaklyHolomorphic.sum_roots_interpolation (polyAt μ z) (polyAt μ z).roots.toFinset
    (fun t ht ↦ (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp ht)).2)
    (fun t ↦ φ (optionPoint z t)) (x none)
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hx₄ hxZ)))
  rw [hdeg] at hint'
  have hxx : optionPoint z (x none) = x := optionPoint_optionRest x
  rw [hxx] at hint'
  have hsum : ∑ m ∈ Finset.range (n + 1), tsumEval (μ.coeff m).1 z *
      ∑ l ∈ Finset.range m, x none ^ l * tsumEval (αp (m - 1 - l)).1 z =
        tsumEval βp.1 z * ∑ m ∈ Finset.range (n + 1), (polyAt μ z).coeff m *
          ∑ l ∈ Finset.range m, x none ^ l * rootSum μ φ (m - 1 - l) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [coeff_polyAt, mul_left_comm, Finset.mul_sum (s := Finset.range m) (a := tsumEval βp.1 z)]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hx₆ hzQ hH0 (m - 1 - l) (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hm
      have := Finset.mem_range.mp hl
      omega))]
    ring
  have hint'' : φ x * (polyAt μ z).derivative.eval (x none) = ∑ m ∈ Finset.range (n + 1),
      (polyAt μ z).coeff m * ∑ l ∈ Finset.range m, x none ^ l * rootSum μ φ (m - 1 - l) z := hint'
  rw [hsum, ← hint'']
  ring

/-- The inductive step. -/
theorem weaklyHolomorphicPrime_option (H : WeaklyHolomorphicPrime τ) : WeaklyHolomorphicPrime (Option τ) := by
  classical
  intro P hP ι _ s hs h hh φ hφ
  by_cases hP0 : P = ⊥
  · subst hP0
    exact exists_of_eq_bot s hs (fun h0 ↦ hh (by rw [h0]; exact Ideal.zero_mem _)) hφ
  obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨v, hv, b, hreg⟩ := exists_isRegularOfOrder_shearEquiv hg0
  -- the linear change of coordinates
  let Ll : (Option τ → ℂ) ≃ₗ[ℂ] (Option τ → ℂ) :=
    { toFun := shear v
      map_add' := fun z w ↦ by
        funext o
        cases o <;> simp [shear] <;> ring
      map_smul' := shear_smul v
      invFun := shearInv v
      left_inv := shearInv_shear hv
      right_inv := shear_shearInv hv }
  let L : (Option τ → ℂ) ≃L[ℂ] (Option τ → ℂ) := Ll.toContinuousLinearEquiv
  let Φ : convergent (Option τ) ℂ ≃+* convergent (Option τ) ℂ := (shearEquiv hv).toRingEquiv
  have hΦ (f : convergent (Option τ) ℂ) : ∀ᶠ w in 𝓝 (0 : Option τ → ℂ), tsumEval (Φ f).1 w = tsumEval f.1 (L w) := by
    filter_upwards [tsumEval_substAnalytic (analyticAt_shear v) (shear_zero v) f.2] with w hw
    exact hw.symm
  have hP' : (P.map Φ).IsPrime := Ideal.map_isPrime_of_equiv Φ
  exact transportWeaklyHolomorphic Φ L hΦ P ι s hs h hh φ hφ fun s' hs' h' hh' φ' hφ' ↦
    weaklyHolomorphic_of_isRegularOfOrder H (P := P.map Φ) (Ideal.mem_map_of_mem _ hgP) hreg s' hs' hh' hφ'

theorem weaklyHolomorphicPrime_fin (n : ℕ) : WeaklyHolomorphicPrime (Fin n) := by
  induction n with
  | zero => exact weaklyHolomorphicPrime_of_isEmpty
  | succ n ih =>
    refine weaklyHolomorphicPrime_of_equiv (convergentCongr (_root_.finSuccEquiv n)).toRingEquiv
      (LinearEquiv.funCongrLeft ℂ ℂ (_root_.finSuccEquiv n)).toContinuousLinearEquiv (fun f ↦ ?_)
      (weaklyHolomorphicPrime_option ih)
    filter_upwards [tsumEval_substAnalytic (φ := fun (z : Option (Fin n) → ℂ) i ↦ z (_root_.finSuccEquiv n i))
      (AnalyticAt.pi fun _ ↦ analyticAt_apply _ 0) rfl f.2] with w hw
    exact hw.symm

/-- **Weakly holomorphic functions are meromorphic**: let `P = (s₁, …, sₘ)` be a prime ideal of `ℂ{z}` and `h ∉ P`. A
function that is bounded and locally holomorphic on the zero set of `P` near `0`, off `h = 0`, is a quotient of two
convergent power series there. -/
theorem weaklyHolomorphicPrime (σ : Type) [Fintype σ] : WeaklyHolomorphicPrime σ := by
  refine weaklyHolomorphicPrime_of_equiv (convergentCongr (Fintype.equivFin σ)).toRingEquiv
    (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin σ)).toContinuousLinearEquiv (fun f ↦ ?_)
    (weaklyHolomorphicPrime_fin _)
  filter_upwards [tsumEval_substAnalytic (φ := fun (z : Fin (Fintype.card σ) → ℂ) i ↦ z (Fintype.equivFin σ i))
    (AnalyticAt.pi fun _ ↦ analyticAt_apply _ 0) rfl f.2] with w hw
  exact hw.symm

end Step

end AnalyticGeometry
