/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.HolomorphicFrechet
import SGA.Foundations.Analytic.Stalk
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cauchy estimates and continuity of the Taylor coefficients

Let `σ` be a finite type, `x ∈ ℂ^σ` and `F` a function holomorphic near `x`. Its germ at `x`
corresponds to a convergent power series `(convergentStalkEquiv x).symm (germOf F _)`, the Taylor
series of `F` at `x`.

* `AnalyticGeometry.norm_coeff_germOf_le`: **Cauchy's estimates**: if `F` is holomorphic on a
  neighbourhood of the closed polydisc `P̄(x, R)` and `|F| ≤ M` on it, the Taylor coefficients
  satisfy `|aₐ| ≤ M R^{-|α|}`.
* `AnalyticGeometry.tendsto_coeff_germOf_of_tendstoUniformlyOn`: uniform convergence of
  holomorphic functions on a closed polydisc around `x` implies the convergence of each Taylor
  coefficient at `x`; similarly for locally uniform convergence
  (`AnalyticGeometry.tendsto_coeff_germOf_of_tendstoLocallyUniformlyOn`).
* `AnalyticGeometry.continuous_coeff_holomorphicTaylorSeries`: each Taylor coefficient at a point
  `x ∈ W` is a continuous function on the Fréchet space `𝒪(W)`; with
  `AnalyticGeometry.tendsto_coeff_holomorphicTaylorSeries` this is the form used with Cartan's
  closure theorem `AnalyticGeometry.mem_of_tendsto_coeff`.

The Taylor coefficients are computed by the Cauchy integral over the torus
(`AnalyticGeometry.cauchyCoeff`, after numbering the coordinates by `Fin n`).

References: Hörmander, *An introduction to complex analysis in several variables*, 2.2.3;
Grauert–Remmert, *Coherent analytic sheaves*, Chapter 2 §1.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric MvPowerSeries
open scoped NNReal ENNReal

namespace AnalyticGeometry

/-- A complex differentiable function on an open subset of `ℂⁿ` is holomorphic in each variable
separately. -/
lemma separatelyHolomorphicOn_of_differentiableOn {ι : Type*} [Finite ι] [DecidableEq ι]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {f : (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    SeparatelyHolomorphicOn f U := fun z hz j ↦ by
  have := Fintype.ofFinite ι
  have hd : DifferentiableAt ℂ f (Function.update z j (z j)) := by
    rw [Function.update_eq_self]
    exact hf.differentiableAt (hU.mem_nhds hz)
  exact hd.comp (z j) (hasFDerivAt_update z (z j)).differentiableAt

variable {σ : Type} [Fintype σ]

/-- The Taylor series at `x` of a function analytic at `x` is the convergent power series `b` such
that `F y = ∑ bₐ (y - x)ᵅ` near `x`. -/
lemma coe_convergentStalkEquiv_symm_germOf_eq {F : (σ → ℂ) → ℂ} {x : σ → ℂ}
    (hF : AnalyticAt ℂ F x) {b : MvPowerSeries σ ℂ} (hb : b ∈ convergent σ ℂ)
    (h : ∀ᶠ y in 𝓝 x, F y = tsumEval b (y - x)) :
    ((convergentStalkEquiv x).symm (germOf F hF) : MvPowerSeries σ ℂ) = b := by
  have : (convergentStalkEquiv x).symm (germOf F hF) = ⟨b, hb⟩ := by
    rw [RingEquiv.symm_apply_eq, convergentStalkEquiv_apply, convergentToStalk_apply,
      germOf_eq_germOf_iff]
    exact h
  rw [this]

/-- The Taylor series at `x` of a difference is the difference of the Taylor series. -/
lemma convergentStalkEquiv_symm_germOf_sub {F G : (σ → ℂ) → ℂ} {x : σ → ℂ}
    (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x) :
    (convergentStalkEquiv x).symm (germOf (F - G) (hF.sub hG)) =
      (convergentStalkEquiv x).symm (germOf F hF) -
        (convergentStalkEquiv x).symm (germOf G hG) := by
  rw [germOf_sub, map_sub]

/-- **Cauchy's estimates** in several variables: if `F` is holomorphic on an open set `U`
containing the closed polydisc `P̄(x, R)` and `|F| ≤ M` on `P̄(x, R)`, then the coefficients of
the Taylor series of `F` at `x` satisfy `|aₐ| ≤ M ∏ᵢ R^{-αᵢ}`. -/
theorem norm_coeff_germOf_le {U : Set (σ → ℂ)} (hU : IsOpen U) {F : (σ → ℂ) → ℂ}
    (hF : ∀ z ∈ U, AnalyticAt ℂ F z) {x : σ → ℂ} (hx : x ∈ U) {R : ℝ} (hR : 0 < R)
    (hxR : closedBall x R ⊆ U) {M : ℝ} (hM : ∀ z ∈ closedBall x R, ‖F z‖ ≤ M)
    (α : σ →₀ ℕ) :
    ‖coeff α ((convergentStalkEquiv x).symm (germOf F (hF x hx)) : MvPowerSeries σ ℂ)‖ ≤
      M * ∏ i, R⁻¹ ^ α i := by
  classical
  set n := Fintype.card σ
  set e : σ ≃ Fin n := Fintype.equivFin σ
  -- numbering the coordinates: `Φ w = w ∘ e`, `Ψ y = y ∘ e⁻¹`
  let Φ : (Fin n → ℂ) →L[ℂ] (σ → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (e i)
  let Ψ : (σ → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (e.symm k)
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y ↦ funext fun i ↦ by simp [Φ, Ψ]
  set f : (Fin n → ℂ) → ℂ := F ∘ Φ
  set c : Fin n → ℂ := Ψ x
  set V : Set (Fin n → ℂ) := Φ ⁻¹' U
  have hV : IsOpen V := hU.preimage Φ.continuous
  have hfV : DifferentiableOn ℂ f V := fun w hw ↦
    ((hF _ hw).differentiableAt.comp w Φ.differentiableAt).differentiableWithinAt
  have hΦc : ∀ w ∈ closedBall c R, Φ w ∈ closedBall x R := fun w hw ↦ by
    rw [mem_closedBall, dist_pi_le_iff hR.le]
    intro i
    have h1 := (dist_le_pi_dist w c (e i)).trans (mem_closedBall.mp hw)
    have h2 : c (e i) = x i := by simp [c, Ψ]
    rwa [h2] at h1
  have hΨb : ∀ y ∈ ball x R, Ψ y ∈ ball c R := fun y hy ↦ by
    rw [mem_ball, dist_pi_lt_iff hR]
    exact fun k ↦ (dist_le_pi_dist y x (e.symm k)).trans_lt (mem_ball.mp hy)
  have hcV : closedBall c R ⊆ V := fun w hw ↦ hxR (hΦc w hw)
  -- the expansion in the coordinates `Fin n`
  have hsum : ∀ y ∈ ball x R, HasSum (fun α' : Fin n → ℕ ↦
      cauchyCoeff f c R α' * ∏ k, (Ψ y k - c k) ^ α' k) (F y) := fun y hy ↦ by
    have := hasSum_cauchyCoeff hV hfV.continuousOn
      (separatelyHolomorphicOn_of_differentiableOn hV hfV) hR hcV (hΨb y hy)
    simpa [f, hΦΨ] using this
  -- back to the coordinates `σ`
  let E : (σ →₀ ℕ) ≃ (Fin n → ℕ) :=
    Finsupp.equivFunOnFinite.trans (e.arrowCongr (Equiv.refl ℕ))
  have hE : ∀ β k, E β k = β (e.symm k) := fun _ _ ↦ rfl
  have hprod : ∀ {T : Type} [CommMonoid T] (g : σ → T),
      ∏ k, g (e.symm k) = ∏ i, g i := fun g ↦ e.symm.prod_comp g
  let b : MvPowerSeries σ ℂ := fun β ↦ cauchyCoeff f c R (E β)
  have hb_coeff : ∀ β, coeff β b = cauchyCoeff f c R (E β) := fun _ ↦ rfl
  have hsum' : ∀ y ∈ ball x R, HasSum (fun β ↦ coeff β b * monomialEval (y - x) β) (F y) := by
    intro y hy
    have := (E.hasSum_iff (f := fun α' : Fin n → ℕ ↦
      cauchyCoeff f c R α' * ∏ k, (Ψ y k - c k) ^ α' k)).mpr (hsum y hy)
    convert this using 2 with β
    rw [Function.comp_apply, hb_coeff, monomialEval_eq_prod]
    congr 1
    rw [← hprod (fun i ↦ (y - x) i ^ β i)]
    rfl
  -- the series `b` converges
  have hR2 : (0 : ℝ) < R / 2 := half_pos hR
  set r : ℝ≥0 := ⟨R / 2, hR2.le⟩
  set w₀ : σ → ℂ := fun _ ↦ ((R / 2 : ℝ) : ℂ)
  have hw₀ : x + w₀ ∈ ball x R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hR]
    intro i
    simp only [w₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2]
    linarith
  have hs : Summable fun β ↦ coeff β b * monomialEval w₀ β := by
    simpa using (hsum' _ hw₀).summable
  have hw₀r : (fun i ↦ ‖w₀ i‖₊) = fun _ ↦ r := by
    funext i
    ext
    simp only [w₀, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2]
    rfl
  have hb : b ∈ convergent σ ℂ := by
    refine ⟨fun _ ↦ r, fun _ ↦ hR2, ?_⟩
    rw [weightedNorm, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    refine (summable_norm_iff.mpr hs).congr fun β ↦ ?_
    rw [NNReal.coe_mul, ← hw₀r, ← norm_monomialEval, coe_nnnorm, coe_nnnorm, norm_mul]
  -- `b` is the Taylor series of `F` at `x`
  have hev : ∀ᶠ y in 𝓝 x, F y = tsumEval b (y - x) := by
    filter_upwards [ball_mem_nhds x hR] with y hy
    exact (hsum' y hy).tsum_eq.symm
  rw [coe_convergentStalkEquiv_symm_germOf_eq _ hb hev, hb_coeff]
  -- Cauchy's estimate
  have hMθ : ∀ θ, ‖f (torusMap c (fun _ ↦ R) θ)‖ ≤ M := fun θ ↦ by
    refine hM _ (hΦc _ ?_)
    rw [mem_closedBall, dist_pi_le_iff hR.le]
    intro j
    rw [dist_eq_norm, norm_torusMap_sub c hR θ j]
  refine (norm_cauchyCoeff_le hR hMθ (E α)).trans (le_of_eq ?_)
  congr 1
  exact hprod (fun i ↦ R⁻¹ ^ α i)

/-- **Convergence of Taylor coefficients**: if holomorphic functions `Fᵢ` on an open set `U`
converge uniformly to a holomorphic function `G` on a closed polydisc `P̄(x, R) ⊆ U`, then every
Taylor coefficient of `Fᵢ` at `x` converges to the corresponding coefficient of `G`. -/
theorem tendsto_coeff_germOf_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {U : Set (σ → ℂ)} (hU : IsOpen U) {F : ι → (σ → ℂ) → ℂ} {G : (σ → ℂ) → ℂ}
    (hF : ∀ i, ∀ z ∈ U, AnalyticAt ℂ (F i) z) (hG : ∀ z ∈ U, AnalyticAt ℂ G z) {x : σ → ℂ}
    (hx : x ∈ U) {R : ℝ} (hR : 0 < R) (hxR : closedBall x R ⊆ U)
    (hlim : TendstoUniformlyOn F G l (closedBall x R)) (α : σ →₀ ℕ) :
    Tendsto (fun i ↦ coeff α
        ((convergentStalkEquiv x).symm (germOf (F i) (hF i x hx)) : MvPowerSeries σ ℂ)) l
      (𝓝 (coeff α ((convergentStalkEquiv x).symm (germOf G (hG x hx)) : MvPowerSeries σ ℂ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C : ℝ := ∏ i, R⁻¹ ^ α i
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ ↦ by positivity
  set η : ℝ := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim η hη] with i hi
  have hH : ∀ z ∈ U, AnalyticAt ℂ (F i - G) z := fun z hz ↦ (hF i z hz).sub (hG z hz)
  have hbound := norm_coeff_germOf_le hU hH hx hR hxR (M := η) (fun z hz ↦ by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hi z hz).le) α
  rw [convergentStalkEquiv_symm_germOf_sub (hF i x hx) (hG x hx), Subalgebra.coe_sub,
    map_sub] at hbound
  rw [dist_eq_norm]
  calc _ ≤ η * C := hbound
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith

/-- **Convergence of Taylor coefficients** under locally uniform convergence: if holomorphic
functions `Fᵢ` on an open set `U` converge locally uniformly on `U` to a holomorphic function `G`,
then for every `x ∈ U` every Taylor coefficient of `Fᵢ` at `x` converges to the corresponding
coefficient of `G`. -/
theorem tendsto_coeff_germOf_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι}
    {U : Set (σ → ℂ)} (hU : IsOpen U) {F : ι → (σ → ℂ) → ℂ} {G : (σ → ℂ) → ℂ}
    (hF : ∀ i, ∀ z ∈ U, AnalyticAt ℂ (F i) z) (hG : ∀ z ∈ U, AnalyticAt ℂ G z)
    (hlim : TendstoLocallyUniformlyOn F G l U) {x : σ → ℂ} (hx : x ∈ U) (α : σ →₀ ℕ) :
    Tendsto (fun i ↦ coeff α
        ((convergentStalkEquiv x).symm (germOf (F i) (hF i x hx)) : MvPowerSeries σ ℂ)) l
      (𝓝 (coeff α ((convergentStalkEquiv x).symm (germOf G (hG x hx)) : MvPowerSeries σ ℂ))) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  have hR : 0 < ε / 2 := half_pos hε
  have hxR : closedBall x (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  exact tendsto_coeff_germOf_of_tendstoUniformlyOn hU hF hG hx hR hxR
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hxR (isCompact_closedBall _ _))
    α

/-! ### Taylor coefficients on the Fréchet space `𝒪(W)` -/

/-- The Taylor series at a point `x ∈ W` of a holomorphic function on `W`, a convergent power
series in the variables `σ` (centred at `x`). -/
def holomorphicTaylorSeries {W : Opens (σ → ℂ)} (x : W) (f : holomorphicFunctions W) :
    convergent σ ℂ :=
  (convergentStalkEquiv (x : σ → ℂ)).symm (germOf (extendByZero ⇑(f : C(W, ℂ))) (f.2 x))

/-- The Taylor series at `x` of a holomorphic function on `W` is the convergent power series
corresponding to its germ in the stalk of the structure sheaf `𝒪` at `x`. -/
lemma convergentStalkEquiv_holomorphicTaylorSeries {W : Opens (σ → ℂ)} (x : W)
    (f : holomorphicFunctions W) :
    convergentStalkEquiv (x : σ → ℂ) (holomorphicTaylorSeries x f) =
      germOf (extendByZero ⇑(f : C(W, ℂ))) (f.2 x) :=
  RingEquiv.apply_symm_apply _ _

/-- If `fᵢ → g` in `𝒪(W)`, then every Taylor coefficient of `fᵢ` at every point `x ∈ W`
converges to the corresponding coefficient of `g`. -/
theorem tendsto_coeff_holomorphicTaylorSeries {W : Opens (σ → ℂ)} {ι : Type*} {l : Filter ι}
    {f : ι → holomorphicFunctions W} {g : holomorphicFunctions W} (h : Tendsto f l (𝓝 g))
    (x : W) (α : σ →₀ ℕ) :
    Tendsto (fun i ↦ coeff α (holomorphicTaylorSeries x (f i) : MvPowerSeries σ ℂ)) l
      (𝓝 (coeff α (holomorphicTaylorSeries x g : MvPowerSeries σ ℂ))) := by
  have h' : Tendsto (fun i ↦ (f i : C(W, ℂ))) l (𝓝 (g : C(W, ℂ))) :=
    (continuous_subtype_val.tendsto g).comp h
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly] at h'
  have hlim : TendstoLocallyUniformlyOn (fun i ↦ extendByZero ⇑(f i : C(W, ℂ)))
      (extendByZero ⇑(g : C(W, ℂ))) l (W : Set (σ → ℂ)) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have h1 : (fun i (y : (W : Set (σ → ℂ))) ↦ extendByZero ⇑(f i : C(W, ℂ)) (y : σ → ℂ)) =
        fun i y ↦ (f i : C(W, ℂ)) y := funext fun i ↦ funext fun y ↦ extendByZero_coe _ y
    have h2 : extendByZero ⇑(g : C(W, ℂ)) ∘ Subtype.val = fun y : (W : Set (σ → ℂ)) ↦
        (g : C(W, ℂ)) y := funext fun y ↦ extendByZero_coe _ y
    rw [h1, h2]
    exact h'
  exact tendsto_coeff_germOf_of_tendstoLocallyUniformlyOn W.2
    (fun i z hz ↦ analyticAt_extendByZero (f i) hz) (fun z hz ↦ analyticAt_extendByZero g hz)
    hlim x.2 α

/-- Every Taylor coefficient at a point `x ∈ W` is a continuous function on the Fréchet space
`𝒪(W)`. -/
theorem continuous_coeff_holomorphicTaylorSeries {W : Opens (σ → ℂ)} (x : W) (α : σ →₀ ℕ) :
    Continuous fun f : holomorphicFunctions W ↦
      coeff α (holomorphicTaylorSeries x f : MvPowerSeries σ ℂ) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_coeff_holomorphicTaylorSeries tendsto_id x α

/-- The form of `tendsto_coeff_holomorphicTaylorSeries` used with Cartan's closure theorem
`AnalyticGeometry.mem_of_tendsto_coeff`: for a sequence `Fⱼ → G` in `𝒪(W)^ι`, the Taylor
coefficients at `x` converge componentwise. -/
theorem tendsto_coeff_holomorphicTaylorSeries_pi {W : Opens (σ → ℂ)} {ι : Type*}
    {F : ℕ → ι → holomorphicFunctions W} {G : ι → holomorphicFunctions W}
    (h : Tendsto F atTop (𝓝 G)) (x : W) (i : ι) (α : σ →₀ ℕ) :
    Tendsto (fun j ↦ coeff α (holomorphicTaylorSeries x (F j i) : MvPowerSeries σ ℂ)) atTop
      (𝓝 (coeff α (holomorphicTaylorSeries x (G i) : MvPowerSeries σ ℂ))) :=
  tendsto_coeff_holomorphicTaylorSeries ((continuous_apply i).continuousAt.tendsto.comp h) x α

end AnalyticGeometry
