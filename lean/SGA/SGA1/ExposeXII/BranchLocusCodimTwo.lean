/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.BranchLocusHypersurface

/-!
# A branch locus extends across a set of codimension two

Let `V ⊆ ℂᵈ` be open and `Y ⊆ V` closed. Let `Z ⊆ V ∖ Y` be a rigid set, for example the branch locus of a finite covering of `V ∖ Y`. Suppose that `Y` has
codimension at least two at `y`, in this form: `Y` lies in a hypersurface `f = 0`, and for all coordinates `(z, w)` in which `f` is not identically zero on
the vertical line through `y`, the projection of `Y` to the `z`-space lies in a hypersurface `τ(z) = 0`, near `y`.

Then `Z ∪ Y` lies in a hypersurface near `y` (`RigidSet.exists_hypersurface_of_thin`). This is a case of the theorem of Remmert and Stein.

Proof. Choose the vertical line such that it has a point outside `Z` and `f = 0`. Then a small circle `|w| = r` on the line does not meet `Z ∪ Y`. Where
`τ(z) ≠ 0`, the part of `Z` in the disc `|w| < r` is the set of roots of a monic polynomial (`exists_polynomial_of_rigid`). Its coefficients are bounded, so
they become holomorphic everywhere when they are multiplied by `τ²`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

open SquarefreeFamily RootSets

variable {d : ℕ}

/-- **A rigid set off a set of codimension two lies in a hypersurface** (see the module docstring). -/
theorem RigidSet.exists_hypersurface_of_thin {V Y Z : Set (Fin d → ℂ)} (hV : IsOpen V) (H : RigidSet Z (V \ Y)) {y : Fin d → ℂ} (hy : y ∈ V)
    {f : (Fin d → ℂ) → ℂ} (hf : ∀ v ∈ V, AnalyticAt ℂ f v) (hfne : ∃ᶠ v in 𝓝 y, f v ≠ 0) (hYf : ∀ v ∈ V, v ∈ Y → f v = 0)
    (hthin : ∀ {e : ℕ} (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ), (∀ᶠ s in 𝓝[≠] (0 : ℂ), f (y + A.symm (0, s)) ≠ 0) →
      ∃ τ : (Fin e → ℂ) → ℂ, AnalyticAt ℂ τ 0 ∧ (∃ᶠ z in 𝓝 0, τ z ≠ 0) ∧ ∀ᶠ x in 𝓝 y, x ∈ Y → τ (chg y A x).1 = 0) :
    ∃ δ : (Fin d → ℂ) → ℂ, AnalyticAt ℂ δ y ∧ (∃ᶠ x in 𝓝 y, δ x ≠ 0) ∧ ∀ᶠ x in 𝓝 y, x ∈ Z ∨ x ∈ Y → δ x = 0 := by
  classical
  by_cases hyY : y ∈ Y
  swap
  · obtain ⟨δ, h1, h2, h3⟩ := H.hypersurface y ⟨hy, hyY⟩
    refine ⟨δ, h1, h2, ?_⟩
    filter_upwards [h3, H.isOpen.mem_nhds ⟨hy, hyY⟩] with x hx hxΩ h
    exact h.elim hx fun h' ↦ (hxΩ.2 h').elim
  have h0 : f y = 0 := hYf y hy hyY
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV y hy
  -- a point outside `Z` and `f = 0`
  obtain ⟨q, hqZ, hqf, hqR⟩ : ∃ q, q ∉ Z ∧ f q ≠ 0 ∧ q ∈ Metric.ball y R := by
    obtain ⟨q₀, hq₀, hq₀R⟩ := (hfne.and_eventually (Metric.ball_mem_nhds y hR)).exists
    obtain ⟨δ', -, h2, h3⟩ := H.hypersurface q₀ ⟨hRV hq₀R, fun h ↦ hq₀ (hYf _ (hRV hq₀R) h)⟩
    have h4 : ∀ᶠ q in 𝓝 q₀, f q ≠ 0 := (hf _ (hRV hq₀R)).continuousAt.eventually_ne hq₀
    obtain ⟨q, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := (((h2.and_eventually h3).and_eventually h4).and_eventually (Metric.isOpen_ball.mem_nhds hq₀R)).exists
    exact ⟨q, fun h ↦ h5 (h6 h), h7, h8⟩
  let v : Fin d → ℂ := q - y
  have hv : v ≠ 0 := fun h ↦ hqf (by rw [sub_eq_zero.mp h, h0])
  rcases d with _ | e
  · exact (hv (Subsingleton.elim _ _)).elim
  obtain ⟨A, hA⟩ := HypersurfaceCoordinates.exists_linearEquiv hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let Ψ : (Fin e → ℂ) × ℂ → Fin (e + 1) → ℂ := (chg y A).symm
  have hΨc : Continuous Ψ := (chg y A).symm.continuous
  have hAs (t : ℂ) : A.symm (0, t) = t • v := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hA]
  have hline (t : ℂ) : Ψ (0, t) = y + t • v := by
    refine (chg y A).symm_apply_eq.mpr ?_
    rw [chg_apply, add_sub_cancel_left, hA]
  -- the function on the line
  have hmem (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) (R / ‖v‖)) : y + t • v ∈ Metric.ball y R := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hvn] at ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact ht
  have hg : ∀ t ∈ Metric.ball (0 : ℂ) (R / ‖v‖), AnalyticAt ℂ (fun t : ℂ ↦ f (y + t • v)) t := fun t ht ↦
    AnalyticAt.comp (g := f) (f := fun t : ℂ ↦ y + t • v) (hf _ (hRV (hmem t ht))) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have h1R : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (R / ‖v‖) := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hvn, one_mul]
    exact mem_ball_iff_norm.mp hqR
  have h0R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R / ‖v‖) := Metric.mem_ball_self (by positivity)
  have hg1 : f (y + (1 : ℂ) • v) ≠ 0 := by
    rw [one_smul, add_sub_cancel]
    exact hqf
  have hgne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (y + t • v) ≠ 0 := by
    rcases (hg 0 h0R).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact (hg1 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hg Metric.isPreconnected_ball h0R h h1R)).elim
    · exact h
  -- the set `Z` meets the line in isolated points, off the zeros of `f`
  have hΩl (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) (R / ‖v‖)) (hft : f (y + t • v) ≠ 0) : y + t • v ∈ V \ Y :=
    ⟨hRV (hmem t ht), fun h ↦ hft (hYf _ (hRV (hmem t ht)) h)⟩
  have hiso := isolated_on_line (Z := Z) (l := fun t : ℂ ↦ y + t • v)
    (isPreconnected_ne_zero_plane Metric.isOpen_ball (convex_ball (0 : ℂ) (R / ‖v‖)) hg ⟨1, h1R, hg1⟩)
    (fun t _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (fun t ht ↦ H.hasLocalEquation (hΩl t ht.1 ht.2)) (t₁ := 1)
    ⟨h1R, hg1⟩ (by
      change y + (1 : ℂ) • v ∉ Z
      rw [one_smul, add_sub_cancel]
      exact hqZ)
  -- the projection of `Y`
  obtain ⟨τ, hτ, hτne, hτY⟩ := hthin A (by
    filter_upwards [hgne] with t ht
    rw [hAs]
    exact ht)
  have hΨ0 : Ψ 0 = y := by
    have h1 := hline 0
    rw [zero_smul, add_zero] at h1
    exact h1
  have hbox : ∀ᶠ x : (Fin e → ℂ) × ℂ in 𝓝 0, (Ψ x ∈ V ∧ (Ψ x ∈ Y → τ x.1 = 0)) ∧ AnalyticAt ℂ τ x.1 := by
    have h1 : ∀ᶠ x in 𝓝 (Ψ 0), x ∈ V ∧ (x ∈ Y → τ (chg y A x).1 = 0) := by
      rw [hΨ0]
      exact (hV.eventually_mem hy).and hτY
    refine ((hΨc.continuousAt.eventually h1).mono fun x hx ↦ ⟨hx.1, fun hxY ↦ ?_⟩).and
      ((continuousAt_fst (p := (0 : (Fin e → ℂ) × ℂ))).eventually hτ.eventually_analyticAt)
    have h2 := hx.2 hxY
    have h3 : chg y A (Ψ x) = x := (chg y A).apply_symm_apply x
    rwa [h3] at h2
  obtain ⟨β₁, hβ₁, hβ₁s⟩ := Metric.mem_nhds_iff.mp hbox
  obtain ⟨β₂, hβ₂, hβ₂s⟩ := Metric.mem_nhdsWithin_iff.mp hgne
  let β : ℝ := min (min β₁ β₂) (R / ‖v‖)
  have hβ : 0 < β := lt_min (lt_min hβ₁ hβ₂) (by positivity)
  have hββ₁ : β ≤ β₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hββ₂ : β ≤ β₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hβR : β ≤ R / ‖v‖ := min_le_right _ _
  have hfline (t : ℂ) (ht0 : 0 < ‖t‖) (ht : ‖t‖ < β) : t ∈ Metric.ball (0 : ℂ) (R / ‖v‖) ∧ f (y + t • v) ≠ 0 :=
    ⟨mem_ball_zero_iff.mpr (ht.trans_le hβR), hβ₂s ⟨mem_ball_zero_iff.mpr (ht.trans_le hββ₂), norm_pos_iff.mp ht0⟩⟩
  have hann (a b : ℝ) : IsCompact {t : ℂ | a ≤ ‖t‖ ∧ ‖t‖ ≤ b} := by
    refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ fun t ht ↦ mem_closedBall_zero_iff.mpr ht.2
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  -- an annulus on the line that does not meet `Z`
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hr₂β, hrZ⟩ : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < β ∧ ∀ t : ℂ, r₁ ≤ ‖t‖ → ‖t‖ ≤ r₂ → y + t • v ∉ Z := by
    have hfin : ({t : ℂ | β / 4 ≤ ‖t‖ ∧ ‖t‖ ≤ β / 2} ∩ {t | y + t • v ∈ Z}).Finite :=
      finite_of_isolated (hann _ _) fun t ht ↦ hiso t (hfline t (lt_of_lt_of_le (by positivity) ht.1) (ht.2.trans_lt (by linarith)))
    let N : Set ℝ := norm '' ({t : ℂ | β / 4 ≤ ‖t‖ ∧ ‖t‖ ≤ β / 2} ∩ {t | y + t • v ∈ Z})
    have hN : N.Finite := hfin.image _
    obtain ⟨r₁, ⟨h1, h2⟩, h3⟩ := (Set.Ioo_infinite (show β / 4 < β / 2 by linarith)).exists_notMem_finite hN
    obtain ⟨σ, hσ, hσN⟩ := Metric.isOpen_iff.mp hN.isClosed.isOpen_compl r₁ h3
    let r₂ : ℝ := min (r₁ + σ / 2) ((r₁ + β / 2) / 2)
    have h4 : r₁ < r₂ := lt_min (by linarith) (by linarith)
    have h5 : r₂ ≤ (r₁ + β / 2) / 2 := min_le_right _ _
    have h6 : r₂ ≤ r₁ + σ / 2 := min_le_left _ _
    refine ⟨r₁, r₂, by linarith, h4, by linarith, fun t ht1 ht2 htZ ↦ ?_⟩
    have h7 : ‖t‖ ∈ N := ⟨t, ⟨⟨by linarith, by linarith⟩, htZ⟩, rfl⟩
    refine hσN ?_ h7
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- nearby lines
  have hKz : ∀ᶠ z in 𝓝 (0 : Fin e → ℂ), ∀ t ∈ {t : ℂ | r₁ ≤ ‖t‖ ∧ ‖t‖ ≤ r₂}, Ψ (z, t) ∉ Z := by
    refine (hann r₁ r₂).eventually_forall_of_forall_eventually fun t ht ↦ ?_
    obtain ⟨h1, h2⟩ := hfline t (hr₁.trans_le ht.1) (ht.2.trans_lt hr₂β)
    have h3 := H.closed _ (hΩl t h1 h2) (hrZ t ht.1 ht.2)
    rw [← hline] at h3
    exact hΨc.continuousAt.eventually h3
  obtain ⟨ρ', hρ', hρ's⟩ := Metric.mem_nhds_iff.mp hKz
  let ρ : ℝ := min ρ' β
  have hρ : 0 < ρ := lt_min hρ' hβ
  have hρK {z : Fin e → ℂ} (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) (t : ℂ) (h1 : r₁ ≤ ‖t‖) (h2 : ‖t‖ ≤ r₂) : Ψ (z, t) ∉ Z :=
    hρ's (Metric.ball_subset_ball (min_le_left _ _) hz) t ⟨h1, h2⟩
  have hbox' {z : Fin e → ℂ} (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) {w : ℂ} (hw : ‖w‖ < r₂) :
      (Ψ (z, w) ∈ V ∧ (Ψ (z, w) ∈ Y → τ z = 0)) ∧ AnalyticAt ℂ τ z := by
    refine hβ₁s (Metric.ball_subset_ball hββ₁ ?_)
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)) (hw.trans hr₂β)
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hτa : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, AnalyticAt ℂ τ z := fun z hz ↦ (hbox' hz (w := 0) (by rw [norm_zero]; exact hr₂)).2
  have hτρ : ∃ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, τ z ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := (hτne.and_eventually (Metric.ball_mem_nhds 0 hρ)).exists
    exact ⟨z, hz', hz⟩
  -- the polynomial where `τ` is not zero
  let T : Set (Fin e → ℂ) := Metric.ball 0 ρ ∩ {z | τ z ≠ 0}
  have hT : IsOpen T := by
    have h1 : ContinuousOn τ (Metric.ball 0 ρ) := fun z hz ↦ (hτa z hz).continuousAt.continuousWithinAt
    exact h1.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hTc : IsPreconnected T := isPreconnected_ne_zero Metric.isOpen_ball
    ⟨⟨0, Metric.mem_ball_self hρ⟩, (convex_ball (0 : Fin e → ℂ) ρ).isPreconnected⟩ hτa hτρ
  have hO (z) (hz : z ∈ T) (w : ℂ) (hw : ‖w‖ < r₂) : (z, w) ∈ (chg y A).symm ⁻¹' (V \ Y) :=
    ⟨(hbox' hz.1 hw).1.1, fun h ↦ hz.2 ((hbox' hz.1 hw).1.2 h)⟩
  have hr (z) (hz : z ∈ T) (w : ℂ) (hw : ‖w‖ < r₂) (hwZ : (z, w) ∈ (chg y A).symm ⁻¹' Z) : ‖w‖ ≤ r₁ := by
    by_contra! hlt
    exact hρK hz.1 w hlt.le hw.le hwZ
  have hr₁n : ‖((r₁ : ℝ) : ℂ)‖ = r₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₁.le]
  have hw₁ (z) (hz : z ∈ T) : Ψ (z, ((r₁ : ℝ) : ℂ)) ∉ Z := hρK hz.1 _ hr₁n.ge (by rw [hr₁n]; exact hr₁₂.le)
  obtain ⟨n, c, hc, hcZ, -⟩ := exists_polynomial_of_rigid (H.rigid y A)
    (fun x hx hxS ↦ (chg y A).symm.continuous.continuousAt.eventually (H.closed _ hx hxS)) hT hTc hr₁₂ hO hr
    (fun z hz ↦ H.hasLocalPolynomial y A hr₁₂ (by filter_upwards [hT.mem_nhds hz] with z' hz' using hO z' hz')
      (by filter_upwards [hT.mem_nhds hz] with z' hz' using hr z' hz') (w₁ := ((r₁ : ℝ) : ℂ)) (by rw [hr₁n]; exact hr₁₂) (hw₁ z hz))
  -- the coefficients are bounded
  let B : ℝ := ∑ k : Fin n, r₂ ^ (n - (k : ℕ)) * n.choose k
  have hcB (z) (hz : z ∈ T) (k : Fin n) : ‖c z k‖ ≤ B := by
    have h1 := coeff_le_of_roots_le (p := poly (c z)) (f := RingHom.id ℂ) (B := r₂) (k : ℕ) (monic_poly _) (IsAlgClosed.splits _) (by
      rw [Polynomial.map_id]
      intro w hw
      exact ((hcZ z hz w).mp ((mem_roots (monic_poly _).ne_zero).mp hw)).1.le)
    rw [Polynomial.map_id, natDegree_poly, coeff_poly, dite_eq_left k.2] at h1
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun k : Fin n ↦ r₂ ^ (n - (k : ℕ)) * (n.choose k : ℝ)) (fun i _ ↦ by positivity) (Finset.mem_univ k)
  let a (k : Fin n) (z : Fin e → ℂ) : ℂ := if z ∈ T then τ z ^ 2 * c z k else 0
  have haT (k : Fin n) (z) (hz : z ∈ T) : a k z = τ z ^ 2 * c z k := ite_eq_left hz
  have ha0 (k : Fin n) (z) (hz : z ∉ T) : a k z = 0 := ite_eq_right hz
  have ha (k : Fin n) : DifferentiableOn ℂ (a k) (Metric.ball 0 ρ) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hτz : τ z = 0
    · refine SheetSeparation.differentiableAt_of_norm_le_sq (hτa z hz).differentiableAt hτz (C := B) (Eventually.of_forall fun z' ↦ ?_)
      by_cases hz' : z' ∈ T
      · rw [haT k z' hz', norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcB z' hz' k) (by positivity)
      · rw [ha0 k z' hz', norm_zero]
        have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ by positivity
        positivity
    · have hzT : z ∈ T := ⟨hz, hτz⟩
      have h1 : DifferentiableAt ℂ (fun z ↦ τ z ^ 2 * c z k) z :=
        ((hτa z hz).differentiableAt.pow 2).mul ((differentiableOn_pi.mp hc k).differentiableAt (hT.mem_nhds hzT))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hT.mem_nhds hzT] with z' hz' using haT k z' hz'
  -- the equation
  let δ₀ : (Fin e → ℂ) × ℂ → ℂ := fun x ↦ τ x.1 ^ 2 * x.2 ^ n + ∑ k, a k x.1 * x.2 ^ (k : ℕ)
  have hδ₀d : DifferentiableOn ℂ δ₀ (prodBox ρ r₂) := by
    have h1 (g : (Fin e → ℂ) → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 ρ)) :
        DifferentiableOn ℂ (fun x : (Fin e → ℂ) × ℂ ↦ g x.1) (prodBox ρ r₂) :=
      hg.comp differentiable_fst.differentiableOn fun x hx ↦ hx.1
    refine DifferentiableOn.add (((h1 τ fun z hz ↦ (hτa z hz).differentiableAt.differentiableWithinAt).pow 2).mul
      (differentiable_snd.pow n).differentiableOn) (DifferentiableOn.fun_sum fun k _ ↦ ?_)
    exact (h1 _ (ha k)).mul (differentiable_snd.pow _).differentiableOn
  have hδ₀T (z) (hz : z ∈ T) (w : ℂ) : δ₀ (z, w) = τ z ^ 2 * (poly (c z)).eval w := by
    rw [poly, eval_add, eval_pow, eval_X, eval_finsetSum, mul_add, Finset.mul_sum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, δ₀]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [haT k z hz, mul_assoc]
  have hδ₀0 (z) (hz : z ∉ T) (hτz : τ z = 0) (w : ℂ) : δ₀ (z, w) = 0 := by
    simp only [δ₀, hτz]
    rw [zero_pow two_ne_zero, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ha0 k z hz, zero_mul]
  have hδa {x : Fin (e + 1) → ℂ} (hx : chg y A x ∈ prodBox ρ r₂) : AnalyticAt ℂ (fun x ↦ δ₀ (chg y A x)) x :=
    analyticAt_comp_chg (isOpen_prodBox ρ r₂) hδ₀d hx
  have hy0 : chg y A y ∈ prodBox (e := e) ρ r₂ := by
    rw [chg_self]
    exact zero_mem_prodBox hρ hr₂
  refine ⟨fun x ↦ δ₀ (chg y A x), hδa hy0, ?_, ?_⟩
  · obtain ⟨z, hz, hτz⟩ := hτρ
    have hzT : z ∈ T := ⟨hz, hτz⟩
    refine dense_ne_zero (B := chg y A ⁻¹' prodBox ρ r₂) (convex_chg y A (convex_prodBox ρ r₂)).isPreconnected (fun x hx ↦ hδa hx)
      ⟨Ψ (z, ((r₁ : ℝ) : ℂ)), ?_, ?_⟩ hy0
    · rw [Set.mem_preimage, show chg y A (Ψ (z, ((r₁ : ℝ) : ℂ))) = (z, ((r₁ : ℝ) : ℂ)) from (chg y A).apply_symm_apply _]
      exact ⟨hz, mem_ball_zero_iff.mpr (by rw [hr₁n]; exact hr₁₂)⟩
    · rw [show chg y A (Ψ (z, ((r₁ : ℝ) : ℂ))) = (z, ((r₁ : ℝ) : ℂ)) from (chg y A).apply_symm_apply _, hδ₀T z hzT]
      refine mul_ne_zero (pow_ne_zero 2 hτz) fun h ↦ hw₁ z hzT ?_
      exact ((hcZ z hzT _).mp h).2
  · filter_upwards [((isOpen_prodBox ρ r₂).preimage (chg y A).continuous).mem_nhds hy0] with x hx hxZY
    have hw : ‖(chg y A x).2‖ < r₂ := mem_ball_zero_iff.mp hx.2
    have hxΨ : Ψ ((chg y A x).1, (chg y A x).2) = x := (chg y A).symm_apply_apply x
    by_cases hτz : τ (chg y A x).1 = 0
    · exact hδ₀0 _ (fun h ↦ h.2 hτz) hτz _
    · have hzT : (chg y A x).1 ∈ T := ⟨hx.1, hτz⟩
      have hxZ : x ∈ Z := hxZY.resolve_right fun hxY ↦ hτz ((hbox' hx.1 hw).1.2 (hxΨ.symm ▸ hxY))
      have h1 := hδ₀T _ hzT (chg y A x).2
      refine h1.trans ?_
      have h2 : (poly (c (chg y A x).1)).IsRoot (chg y A x).2 := (hcZ _ hzT _).mpr ⟨hw, by
        change Ψ ((chg y A x).1, (chg y A x).2) ∈ Z
        rw [hxΨ]
        exact hxZ⟩
      rw [IsRoot.def.mp h2, mul_zero]

end SGA.SGA1.ExposeXII
