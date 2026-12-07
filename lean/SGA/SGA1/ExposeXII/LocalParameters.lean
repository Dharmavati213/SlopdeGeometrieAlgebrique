/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.IsolatedPoint

/-!
# Parameters at a point of an analytic space

Let `Z` be a closed analytic subspace of an open subset of `ℂⁿ`, and `a ∈ Z`. There are a number `e` and holomorphic functions
`Φ = (Φ₁, …, Φ_e)` near `a`, such that `a` is an isolated point of `Φ⁻¹(0)`, and no germ `≠ 0` of a holomorphic function on `ℂᵉ` becomes zero on
`Z` (`exists_parameters`). We take the smallest possible `e`.
-/

noncomputable section

open Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData

namespace SGA.SGA1.ExposeXII.IsolatedPoint

variable {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) (a : D.zeroSet)

/-- There are `e` holomorphic functions whose common zeros have `a` as an isolated point. -/
def HasParameters (e : ℕ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Fin e → ℂ, AnalyticAt ℂ Φ a ∧ Φ a = 0 ∧ ∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a

lemma hasParameters_self : HasParameters D a n := by
  refine ⟨fun w ↦ w - a, analyticAt_id.sub analyticAt_const, sub_self _, Eventually.of_forall fun y hy ↦ Subtype.ext ?_⟩
  exact sub_eq_zero.mp hy

variable {D a}

/-- A linear map to a space with one dimension less, with a given line as kernel. -/
lemma exists_linearMap_ker {e : ℕ} {v : Fin (e + 1) → ℂ} (hv : v ≠ 0) :
    ∃ L : (Fin (e + 1) → ℂ) →L[ℂ] (Fin e → ℂ), ∀ w, L w = 0 → ∃ s : ℂ, w = s • v := by
  have h1 : Module.finrank ℂ ((Fin (e + 1) → ℂ) ⧸ (ℂ ∙ v)) = e := by
    have h2 := Submodule.finrank_quotient_add_finrank (ℂ ∙ v)
    rw [finrank_span_singleton hv, Module.finrank_fin_fun] at h2
    omega
  let ε : ((Fin (e + 1) → ℂ) ⧸ (ℂ ∙ v)) ≃ₗ[ℂ] (Fin e → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_fin_fun])
  refine ⟨(ε.toLinearMap ∘ₗ (ℂ ∙ v).mkQ).toContinuousLinearMap, fun w hw ↦ ?_⟩
  have h2 : ε ((ℂ ∙ v).mkQ w) = 0 := hw
  rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h2
  obtain ⟨s, hs⟩ := h2
  exact ⟨s, hs.symm⟩

/-- If a function of the parameters vanishes, then there are parameters with one function less. -/
lemma hasParameters_of_vanishing {e : ℕ} {Φ : (Fin n → ℂ) → Fin e → ℂ} (hΦ : AnalyticAt ℂ Φ a) (h0 : Φ a = 0)
    (hiso : ∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a) {G : (Fin e → ℂ) → ℂ} (hG : AnalyticAt ℂ G 0) (hG0 : ¬ ∀ᶠ w in 𝓝 0, G w = 0)
    (hvan : ∀ᶠ y : D.zeroSet in 𝓝 a, G (Φ y) = 0) : ∃ e', e = e' + 1 ∧ HasParameters D a e' := by
  have hGa : G 0 = 0 := by
    have h1 := hvan.self_of_nhds
    rwa [h0] at h1
  obtain ⟨R, hR, hRG⟩ := Metric.nhds_basis_ball.mem_iff.mp hG.eventually_analyticAt
  obtain ⟨v, hvR, hv⟩ : ∃ v ∈ Metric.ball (0 : Fin e → ℂ) R, G v ≠ 0 := by
    by_contra! hcon
    exact hG0 (by filter_upwards [Metric.ball_mem_nhds (0 : Fin e → ℂ) hR] with w hw using hcon w hw)
  have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h, hGa])
  -- the restriction of `G` to a line
  let g : ℂ → ℂ := fun s ↦ G (s • v)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hmem (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (R / ‖v‖)) : s • v ∈ Metric.ball (0 : Fin e → ℂ) R := by
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_smul]
    rwa [lt_div_iff₀ hvn] at hs
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 (R / ‖v‖)) := fun s hs ↦ by
    have h1 : AnalyticAt ℂ (fun s : ℂ ↦ s • v) s := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp (g := G) (f := fun s : ℂ ↦ s • v) (hRG (hmem s hs)) h1
  have h1R : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (R / ‖v‖) := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hvn, one_mul]
    exact mem_ball_zero_iff.mp hvR
  have h0R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R / ‖v‖) := Metric.mem_ball_self (by positivity)
  have hgne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s ≠ 0 := by
    rcases (hg 0 h0R).eventually_eq_zero_or_eventually_ne_zero with h | h
    · refine (hv ?_).elim
      have h2 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (Metric.isPreconnected_ball) h0R h h1R
      change G ((1 : ℂ) • v) = 0 at h2
      rwa [one_smul] at h2
    · exact h
  obtain ⟨η, hη, hηg⟩ := Metric.mem_nhdsWithin_iff.mp hgne
  -- one parameter less
  rcases e with _ | e
  · exact (hv0 (Subsingleton.elim _ _)).elim
  refine ⟨e, rfl, ?_⟩
  obtain ⟨L, hL⟩ := exists_linearMap_ker hv0
  have hΦc : Tendsto (fun y : D.zeroSet ↦ Φ y) (𝓝 a) (𝓝 0) := by
    have h2 : ContinuousAt Φ (a : Fin n → ℂ) := hΦ.continuousAt
    have h3 := h2.tendsto.comp (continuous_subtype_val.tendsto a)
    rwa [h0] at h3
  have hsmall : ∀ᶠ y : D.zeroSet in 𝓝 a, ‖Φ y‖ < η * ‖v‖ := by
    have h2 := hΦc.norm
    rw [norm_zero] at h2
    exact h2.eventually (gt_mem_nhds (by positivity))
  refine ⟨fun w ↦ L (Φ w), L.analyticAt _ |>.comp hΦ, ?_, ?_⟩
  · change L (Φ a) = 0
    rw [h0, map_zero]
  · filter_upwards [hiso, hvan, hsmall] with y hy1 hy2 hy3 hy4
    obtain ⟨s, hs⟩ := hL _ hy4
    refine hy1 ?_
    by_cases hs0 : s = 0
    · rw [hs, hs0, zero_smul]
    · have h2 : s ∈ Metric.ball (0 : ℂ) η ∩ {0}ᶜ := by
        refine ⟨?_, hs0⟩
        rw [hs, norm_smul] at hy3
        rw [mem_ball_zero_iff]
        exact lt_of_mul_lt_mul_right hy3 hvn.le
      refine (hηg h2 ?_).elim
      change G (s • v) = 0
      rw [← hs]
      exact hy2

variable (D a)

/-- **Parameters.** There are holomorphic functions with `a` as an isolated common zero, and such that no germ of a holomorphic function of
the parameters becomes zero in the local ring. -/
theorem exists_parameters : ∃ (e : ℕ) (Φ : (Fin n → ℂ) → Fin e → ℂ) (hΦ : AnalyticAt ℂ Φ a), Φ a = 0 ∧
    (∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a) ∧ Function.Injective (germMap D a hΦ) := by
  classical
  have hex : ∃ e, HasParameters D a e := ⟨n, hasParameters_self D a⟩
  obtain ⟨Φ, hΦ, h0, hiso⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Φ, hΦ, h0, hiso, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨G, hG, rfl⟩ := exists_germOf_eq t
  rw [germMap_germOf] at ht
  by_contra hne
  obtain ⟨b, hb, hb'⟩ := D.exists_eq_sum_of_classOf_eq_zero (hG.comp hΦ) ht
  have hvan : ∀ᶠ y : D.zeroSet in 𝓝 a, G (Φ y) = 0 := by
    filter_upwards [(continuous_subtype_val.tendsto a).eventually hb'] with y hy
    refine hy.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [D.f_eq_zero, mul_zero]
  have hG0 : ¬ ∀ᶠ w in 𝓝 (0 : Fin (Nat.find hex) → ℂ), G w = 0 := fun h ↦ hne (by
    have h1 : AnalyticAt ℂ (fun _ : Fin (Nat.find hex) → ℂ ↦ (0 : ℂ)) (Φ a) := analyticAt_const
    have h2 : germOf G hG = germOf (fun _ ↦ 0) h1 := (germOf_eq_germOf_iff hG h1).mpr (by rw [h0]; exact h)
    rw [h2]
    exact germOf_zero)
  obtain ⟨e', he, he'⟩ := hasParameters_of_vanishing hΦ h0 hiso (h0 ▸ hG) hG0 hvan
  exact Nat.find_min hex (by omega) he'

end SGA.SGA1.ExposeXII.IsolatedPoint
