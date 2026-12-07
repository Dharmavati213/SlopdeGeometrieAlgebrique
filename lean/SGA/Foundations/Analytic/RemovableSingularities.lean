/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import SGA.Foundations.Analytic.RungeParam

/-!
# Bounded holomorphic functions extend across a hypersurface

Riemann's extension theorem in several variables (`AnalyticGeometry.exists_extension_of_bounded`): let `f` be holomorphic on an open set `G`. Suppose that
near each point of the open set `Δ`, the complement of `G` lies in the zeros of a holomorphic function `D ≠ 0`, and that `f` is bounded where `D ≠ 0`.
Then `f` extends to a holomorphic function on `Δ`. The extension is a Cauchy integral over a small circle on which `D` has no zeros.

Reference: Grauert–Remmert, *Coherent analytic sheaves*, 7.1.
-/

noncomputable section

open Topology Filter Set Metric Complex

namespace AnalyticGeometry

/-- A function on an open subset of `ℂ` that is bounded, and differentiable off isolated points, can be changed at these points such that it becomes
differentiable. -/
lemma differentiableAt_limUnder_of_bounded {h : ℂ → ℂ} {t₀ : ℂ} {B : ℝ} (hd : ∀ᶠ t in 𝓝[≠] t₀, DifferentiableAt ℂ h t ∧ ‖h t‖ ≤ B) :
    DifferentiableAt ℂ (fun t ↦ limUnder (𝓝[≠] t) h) t₀ := by
  obtain ⟨s, hs, hst⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
  have h1 : ∀ t ∈ ball t₀ ε \ {t₀}, DifferentiableAt ℂ h t ∧ ‖h t‖ ≤ B := fun t ht ↦ hst ⟨hεs ht.1, ht.2⟩
  have h2 := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds t₀ hε)
    (fun t ht ↦ (h1 t ht).1.differentiableWithinAt) ⟨B, by
      rintro _ ⟨t, ht, rfl⟩
      exact (h1 t ht).2⟩
  refine (h2.differentiableAt (ball_mem_nhds t₀ hε)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds t₀ hε] with t ht
  by_cases htt : t = t₀
  · rw [htt, Function.update_self]
  · rw [Function.update_of_ne htt]
    exact ((h1 t ⟨ht, htt⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- The mean value formula for a bounded holomorphic function with isolated singularities. -/
lemma circleIntegral_of_bounded {h : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hd : ∀ t₀ ∈ closedBall (0 : ℂ) R, ∀ᶠ t in 𝓝[≠] t₀, DifferentiableAt ℂ h t ∧ ‖h t‖ ≤ B) (hs : ∀ t ∈ sphere (0 : ℂ) R, ContinuousAt h t)
    (h0 : ContinuousAt h 0) : (∮ t in C(0, R), t⁻¹ * h t) = 2 * Real.pi * I * h 0 := by
  let k : ℂ → ℂ := fun t ↦ limUnder (𝓝[≠] t) h
  have hk : DifferentiableOn ℂ k (closedBall 0 R) := fun t ht ↦ (differentiableAt_limUnder_of_bounded (hd t ht)).differentiableWithinAt
  have hkh {t : ℂ} (ht : ContinuousAt h t) : k t = h t := (ht.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have h1 := hk.circleIntegral_sub_inv_smul (mem_ball_self hR)
  rw [hkh h0] at h1
  rw [← smul_eq_mul, ← h1]
  refine circleIntegral.integral_congr hR.le fun t ht ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  rw [hkh (hs t ht)]

variable {e : ℕ}

/-- The local form of `exists_extension_of_bounded`. -/
lemma exists_extension_of_bounded_near {G : Set (Fin e → ℂ)} (hG : IsOpen G) {f : (Fin e → ℂ) → ℂ} (hf : ∀ z ∈ G, DifferentiableAt ℂ f z)
    {z₀ : Fin e → ℂ} {D : (Fin e → ℂ) → ℂ} {B : ℝ} (hD : AnalyticAt ℂ D z₀) (hne : ∃ᶠ z in 𝓝 z₀, D z ≠ 0)
    (hB : ∀ᶠ z in 𝓝 z₀, D z ≠ 0 → z ∈ G ∧ ‖f z‖ ≤ B) :
    ∃ F : (Fin e → ℂ) → ℂ, ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ F z ∧ (D z ≠ 0 → F z = f z) := by
  obtain ⟨R₀, hR₀, hR₀s⟩ := Metric.mem_nhds_iff.mp (hD.eventually_analyticAt.and hB)
  have hDa : ∀ z ∈ ball z₀ R₀, AnalyticAt ℂ D z := fun z hz ↦ (hR₀s hz).1
  have hDG : ∀ z ∈ ball z₀ R₀, D z ≠ 0 → z ∈ G ∧ ‖f z‖ ≤ B := fun z hz ↦ (hR₀s hz).2
  have hfa : ∀ z ∈ G, AnalyticAt ℂ f z := fun z hz ↦
    analyticAt_of_differentiableOn hG (fun z hz ↦ (hf z hz).differentiableWithinAt) hz
  obtain ⟨z₁, hz₁, hz₁R⟩ := (hne.and_eventually (ball_mem_nhds z₀ hR₀)).exists
  let v : Fin e → ℂ := z₁ - z₀
  -- the line through the point
  have hline : AnalyticOnNhd ℂ (fun t : ℂ ↦ D (z₀ + t • v)) (closedBall 0 1) := fun t ht ↦ by
    have h1 : z₀ + t • v ∈ ball z₀ R₀ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      have h2 : ‖v‖ < R₀ := mem_ball_iff_norm.mp hz₁R
      have h3 : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.mp ht
      calc ‖t‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ < R₀ := by rwa [one_mul]
    exact AnalyticAt.comp (g := D) (f := fun t : ℂ ↦ z₀ + t • v) (hDa _ h1) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hline0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), D (z₀ + t • v) ≠ 0 := by
    rcases (hline 0 (mem_closedBall_self zero_le_one)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have h2 := hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
        (mem_closedBall_self zero_le_one) h (x := 1) (by simp)
      refine (hz₁ ?_).elim
      change D (z₀ + (1 : ℂ) • v) = 0 at h2
      rwa [one_smul, add_sub_cancel] at h2
    · exact h
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.mp hline0
  let R : ℝ := min (η / 2) 1
  have hR : 0 < R := lt_min (by positivity) one_pos
  have hcirc : ∀ t ∈ sphere (0 : ℂ) R, D (z₀ + t • v) ≠ 0 := fun t ht ↦ by
    have h1 : ‖t‖ = R := mem_sphere_zero_iff_norm.mp ht
    refine hηs ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, h1]
      exact (min_le_left _ _).trans_lt (by linarith)
    · intro h0
      rw [show t = 0 from h0, norm_zero] at h1
      exact hR.ne h1
  have hdisc : ∀ t ∈ closedBall (0 : ℂ) R, z₀ + t • v ∈ ball z₀ R₀ := fun t ht ↦ by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    have h2 : ‖v‖ < R₀ := mem_ball_iff_norm.mp hz₁R
    have h3 : ‖t‖ ≤ 1 := (mem_closedBall_zero_iff.mp ht).trans (min_le_right _ _)
    calc ‖t‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ < R₀ := by rwa [one_mul]
  -- nearby lines
  have hmap : Continuous fun p : (Fin e → ℂ) × ℂ ↦ p.1 + p.2 • v := by fun_prop
  have hopen1 : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ closedBall (0 : ℂ) R, z + t • v ∈ ball z₀ R₀ := by
    refine (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually fun t ht ↦ ?_
    exact (hmap.tendsto (z₀, t)).eventually (isOpen_ball.mem_nhds (hdisc t ht))
  have hopen2 : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ sphere (0 : ℂ) R, D (z + t • v) ≠ 0 := by
    refine (isCompact_sphere (0 : ℂ) R).eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have h1 : ContinuousAt D (z₀ + t • v) := (hDa _ (hdisc t (sphere_subset_closedBall ht))).continuousAt
    exact (hmap.tendsto (z₀, t)).eventually (h1.eventually_ne (hcirc t ht))
  refine ⟨fun z ↦ (2 * Real.pi * I)⁻¹ * ∮ t in C(0, R), t⁻¹ * f (z + t • v), ?_⟩
  filter_upwards [hopen1, hopen2] with z hz1 hz2
  constructor
  · refine DifferentiableAt.const_mul ?_ _
    refine differentiableAt_circleIntegral_param (G := fun z t ↦ t⁻¹ * f (z + t • v)) fun t ht ↦ ?_
    rw [abs_of_pos hR] at ht
    have hzG : z + t • v ∈ G := (hDG _ (hz1 t (sphere_subset_closedBall ht)) (hz2 t ht)).1
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at ht
      exact hR.ne ht
    refine AnalyticAt.mul (analyticAt_snd.inv ht0) ?_
    refine AnalyticAt.comp (g := f) (f := fun p : (Fin e → ℂ) × ℂ ↦ p.1 + p.2 • v) (hfa _ hzG) ?_
    exact analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  · intro hzD
    have hzz : z + (0 : ℂ) • v = z := by rw [zero_smul, add_zero]
    have hcts (t : ℂ) (ht : z + t • v ∈ G) : ContinuousAt (fun t : ℂ ↦ f (z + t • v)) t :=
      ContinuousAt.comp (g := f) (f := fun t : ℂ ↦ z + t • v) (hf _ ht).continuousAt (by fun_prop)
    have hzb : z ∈ ball z₀ R₀ := by
      have h1 := hz1 0 (mem_closedBall_self hR.le)
      rwa [hzz] at h1
    have key := circleIntegral_of_bounded (h := fun t ↦ f (z + t • v)) (B := B) hR ?_ (fun t ht ↦ hcts t ?_) (hcts 0 ?_)
    · rw [hzz] at key
      rw [key, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
    · -- isolated singularities
      have han : AnalyticOnNhd ℂ (fun t : ℂ ↦ D (z + t • v)) (closedBall 0 R) := fun t ht ↦
        AnalyticAt.comp (g := D) (f := fun t : ℂ ↦ z + t • v) (hDa _ (hz1 t ht)) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      intro t₀ ht₀
      have h1 : ∀ᶠ t in 𝓝[≠] t₀, D (z + t • v) ≠ 0 := by
        rcases (han t₀ ht₀).eventually_eq_zero_or_eventually_ne_zero with h | h
        · have h2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected ht₀ h (mem_closedBall_self hR.le)
          refine (hzD ?_).elim
          change D (z + (0 : ℂ) • v) = 0 at h2
          rwa [hzz] at h2
        · exact h
      have h2 : ∀ᶠ t in 𝓝 t₀, z + t • v ∈ ball z₀ R₀ :=
        (show Continuous fun t : ℂ ↦ z + t • v by fun_prop).continuousAt.eventually (isOpen_ball.mem_nhds (hz1 t₀ ht₀))
      filter_upwards [h1, nhdsWithin_le_nhds h2] with t ht ht'
      obtain ⟨h3, h4⟩ := hDG _ ht' ht
      refine ⟨?_, h4⟩
      exact DifferentiableAt.comp (g := f) (f := fun t : ℂ ↦ z + t • v) t (hf _ h3) (by fun_prop)
    · exact (hDG _ (hz1 t (sphere_subset_closedBall ht)) (hz2 t ht)).1
    · rw [hzz]
      exact (hDG z hzb hzD).1

/-- **Riemann's extension theorem**: let `f` be holomorphic on the open set `G`. Near each point of the set `Δ`, suppose that `G` contains the points where some
holomorphic function `D ≠ 0` is not zero, and that `f` is bounded at these points. Then `f` extends to a holomorphic function on `Δ`. -/
theorem exists_extension_of_bounded {Δ G : Set (Fin e → ℂ)} (hG : IsOpen G) {f : (Fin e → ℂ) → ℂ}
    (hf : ∀ z ∈ G, DifferentiableAt ℂ f z)
    (h : ∀ z₀ ∈ Δ, ∃ (D : (Fin e → ℂ) → ℂ) (B : ℝ), AnalyticAt ℂ D z₀ ∧ (∃ᶠ z in 𝓝 z₀, D z ≠ 0) ∧ ∀ᶠ z in 𝓝 z₀, D z ≠ 0 → z ∈ G ∧ ‖f z‖ ≤ B) :
    ∃ F : (Fin e → ℂ) → ℂ, DifferentiableOn ℂ F Δ ∧ ∀ z ∈ Δ, z ∈ G → F z = f z := by
  have key : ∀ z₀ ∈ Δ, DifferentiableAt ℂ (fun z ↦ limUnder (𝓝[G] z) f) z₀ := by
    intro z₀ hz₀
    obtain ⟨D, B, hD, hne, hB⟩ := h z₀ hz₀
    obtain ⟨F, hF⟩ := exists_extension_of_bounded_near hG hf hD hne hB
    obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp (hF.and (hB.and hD.eventually_analyticAt))
    -- the points where `D ≠ 0` are dense
    have hdense : ∀ z ∈ ball z₀ R, ∃ᶠ w in 𝓝 z, D w ≠ 0 := by
      intro z hz hcon
      have h1 : AnalyticOnNhd ℂ D (ball z₀ R) := fun w hw ↦ (hRs hw).2.2
      have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hz (hcon.mono fun w hw ↦ not_not.mp hw)
      exact hne (by filter_upwards [ball_mem_nhds z₀ hR] with w hw using not_not.mpr (h2 hw))
    have hFG : ∀ z ∈ ball z₀ R, z ∈ G → F z = f z := by
      intro z hz hzG
      have h1 : ∃ᶠ w in 𝓝 z, F w = f w := by
        refine ((hdense z hz).and_eventually (isOpen_ball.mem_nhds hz)).mono fun w hw ↦ (hRs hw.2).1.2 hw.1
      have hc1 : ContinuousAt F z := (hRs hz).1.1.continuousAt
      have hc2 : ContinuousAt f z := (hf z hzG).continuousAt
      by_contra hcon
      exact h1 ((hc1.prodMk hc2).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hcon))
    refine (hRs (mem_ball_self hR)).1.1.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds z₀ hR] with z hz
    have hne' : (𝓝[G] z).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_frequently]
      exact ((hdense z hz).and_eventually (isOpen_ball.mem_nhds hz)).mono fun w hw ↦ ((hRs hw.2).2.1 hw.1).1
    refine Tendsto.limUnder_eq ?_
    have h1 : Tendsto F (𝓝[G] z) (𝓝 (F z)) := (hRs hz).1.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hwG hw using hFG w hw hwG
  refine ⟨fun z ↦ limUnder (𝓝[G] z) f, fun z hz ↦ (key z hz).differentiableWithinAt, fun z _ hzG ↦ ?_⟩
  have hne : (𝓝[G] z).NeBot := by
    rw [hG.nhdsWithin_eq hzG]
    infer_instance
  exact ((hf z hzG).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

end AnalyticGeometry
