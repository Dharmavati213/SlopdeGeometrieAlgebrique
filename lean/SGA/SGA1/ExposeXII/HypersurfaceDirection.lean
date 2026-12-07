/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.BranchLocusRigid

/-!
# A polynomial equation of a hypersurface, in given coordinates

`exists_polynomial_of_direction` is `HypersurfaceCoordinates.exists_coordinates` for given linear coordinates `(z, w)`: if `δ` is not identically zero on the
vertical line through the point, then near the point the zeros of `δ` are zeros of a monic polynomial in `w`, squarefree for some `z`, with small roots. The
size of the box can be bounded.

The file also has the facts on lines that are used with it:

* `RootSets.HasLocalEquation`: near a point, a set is the set of zeros of a holomorphic function.
* `isolated_on_line`: such a set meets a line in isolated points, if it does not contain all of a connected part of the line.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial

namespace SGA.SGA1.ExposeXII.HypersurfaceCoordinates

open IsolatedPoint GermLift FiniteModel SquarefreeFamily

/-- **The polynomial of a hypersurface in given coordinates.** The proof is the proof of `exists_coordinates`. -/
theorem exists_polynomial_of_direction {d e : ℕ} (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ) {V : Set (Fin d → ℂ)} (hV : IsOpen V)
    {δ : (Fin d → ℂ) → ℂ} (hδ : ∀ v ∈ V, AnalyticAt ℂ δ v) {v₀ : Fin d → ℂ} (hv₀ : v₀ ∈ V) (h0 : δ v₀ = 0)
    (hline : ∀ᶠ s in 𝓝[≠] (0 : ℂ), δ (v₀ + A.symm (0, s)) ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (n : ℕ) (c : (Fin e → ℂ) → Fin n → ℂ) (ρ ε : ℝ), 0 < ρ ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      DifferentiableOn ℂ c (Metric.ball 0 ρ) ∧ (∀ z ∈ Metric.ball 0 ρ, ∀ w, (poly (c z)).IsRoot w → ‖w‖ < ε / 2) ∧
      (∃ z₀ ∈ Metric.ball 0 ρ, (poly (c z₀)).Separable) ∧
      ∀ v, (A (v - v₀)).1 ∈ Metric.ball 0 ρ → ‖(A (v - v₀)).2‖ < ε → v ∈ V ∧ (δ v = 0 → (poly (c (A (v - v₀)).1)).eval (A (v - v₀)).2 = 0) := by
  classical
  obtain ⟨η₀, hη₀, hη₀g⟩ := Metric.mem_nhdsWithin_iff.mp hline
  -- the zeros of `δ`, and the projection
  let D := zeroLocus hV hδ
  let a : D.zeroSet := ⟨v₀, hv₀, fun _ ↦ h0⟩
  let T : (Fin d → ℂ) → (Fin e → ℂ) × ℂ := fun v ↦ A (v - v₀)
  have hTan (v) : AnalyticAt ℂ T v := (A : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ).analyticAt _ |>.comp (analyticAt_id.sub analyticAt_const)
  have hT0 : T v₀ = 0 := by
    change A (v₀ - v₀) = 0
    rw [sub_self, map_zero]
  let Φ : (Fin d → ℂ) → Fin e → ℂ := fun v ↦ (T v).1
  let G : (Fin d → ℂ) → ℂ := fun v ↦ (T v).2
  have hΦ : AnalyticAt ℂ Φ a := analyticAt_fst.comp (hTan v₀)
  have hG : AnalyticAt ℂ G a := analyticAt_snd.comp (hTan v₀)
  have hΦ0 : Φ a = 0 := congrArg Prod.fst hT0
  have hG0 : G a = 0 := congrArg Prod.snd hT0
  have hiso : ∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a := by
    have hGc : Tendsto (fun y : D.zeroSet ↦ G y.1) (𝓝 a) (𝓝 0) := by
      have h2 := hG.continuousAt.tendsto.comp (continuous_subtype_val.tendsto a)
      rwa [hG0] at h2
    filter_upwards [hGc.eventually (Metric.ball_mem_nhds 0 hη₀)] with y hy hy0
    have h2 : T y.1 = (0, G y.1) := Prod.ext hy0 rfl
    have h3 : y.1 = v₀ + A.symm (0, G y.1) := by
      rw [← h2, A.symm_apply_apply]
      abel
    have h5 : G y.1 = 0 := by
      by_contra hne0
      refine hη₀g ⟨hy, hne0⟩ ?_
      rw [← h3]
      exact y.2.2 (0 : Fin 1)
    refine Subtype.ext ?_
    rw [h3, h5]
    change v₀ + A.symm 0 = v₀
    rw [map_zero, add_zero]
  -- the monic equation of the last coordinate
  let Gm := Germs (Φ a)
  let _ : Algebra Gm (D.Fiber a) := (germMap D a hΦ).toAlgebra
  have hfin : Module.Finite Gm (D.Fiber a) := IsolatedPoint.finite hΦ hΦ0 hiso
  have hFa : IsLocalRing (D.Fiber a) := isLocalRing_fiber D a
  let γ : D.Fiber a := D.classOf a G hG
  have hγ : γ ∈ IsLocalRing.maximalIdeal (D.Fiber a) := by
    rw [mem_maximalIdeal_fiber_iff, evalFiber_classOf]
    exact hG0
  obtain ⟨p, hp, hp0, hpc⟩ := exists_monic_of_mem_maximalIdeal Gm (D.Fiber a) hγ
  obtain ⟨h₁, hh₁, hsep, hdvd, N, hN⟩ := exists_squarefree hp
  let n := h₁.natDegree
  choose c' hc' hcc' using fun k : Fin n ↦ exists_germOf_eq (h₁.coeff k)
  -- the coefficients vanish at the centre
  let evs : Gm →+* ℂ := evalStalk (Φ a)
  have hpX : p.map evs = Polynomial.X ^ p.natDegree := by
    ext k
    rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy k p.natDegree with hk | hk | hk
    · rw [ite_eq_right hk.ne]
      exact (mem_maximalIdeal_stalk_iff _).mp (hpc k hk)
    · rw [hk, hp.coeff_natDegree, map_one, ite_eq_left rfl]
    · rw [coeff_eq_zero_of_natDegree_lt hk, map_zero, ite_eq_right hk.ne']
  have hh₁X : h₁.map evs = Polynomial.X ^ n := by
    have h2 : h₁.map evs ∣ Polynomial.X ^ p.natDegree := by
      rw [← hpX]
      exact Polynomial.map_dvd evs hdvd
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X _).mp h2
    have h3 : h₁.map evs = Polynomial.X ^ i := eq_of_monic_of_associated (hh₁.map evs) (monic_X_pow i) hi
    have h4 := congrArg natDegree h3
    rw [hh₁.natDegree_map, natDegree_X_pow] at h4
    rw [h3, ← h4]
  have hc'0 (k : Fin n) : c' k (Φ a) = 0 := by
    have h2 := congrArg (fun q : ℂ[X] ↦ q.coeff k) hh₁X
    simp only [coeff_map, coeff_X_pow] at h2
    rw [ite_eq_right k.2.ne, ← hcc' k] at h2
    exact (evalStalk_germOf (c' k) (hc' k)).symm.trans h2
  -- the equation on the zeros of `δ`
  have hcΦ (k : Fin n) : AnalyticAt ℂ (fun v ↦ c' k (Φ v)) a := (hc' k).comp hΦ
  let H : (Fin d → ℂ) → ℂ := fun v ↦ G v ^ n + ∑ k, c' k (Φ v) * G v ^ (k : ℕ)
  have hsum : AnalyticAt ℂ (fun v ↦ ∑ k, c' k (Φ v) * G v ^ (k : ℕ)) a := Finset.univ.analyticAt_fun_sum fun k _ ↦ (hcΦ k).mul (hG.pow _)
  have hH : AnalyticAt ℂ H a := (hG.pow _).add hsum
  have hGpow (k : ℕ) : D.classOf a (fun w ↦ G w ^ k) (hG.pow k) = γ ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, ← D.classOf_one a]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_zero _)
    | succ k ih =>
      rw [pow_succ, ← ih, ← D.classOf_mul]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_succ _ _)
  have hHγ : D.classOf a H hH = aeval γ h₁ := by
    have h2 : D.classOf a H hH = D.classOf a (fun w ↦ G w ^ n) (hG.pow n) + D.classOf a _ hsum := (D.classOf_add (hG.pow n) hsum).symm ▸ rfl
    rw [h2, hGpow, classOf_sum_pow D a (fun k v ↦ c' k (Φ v)) hcΦ G hG, aeval_eq_sum_range, Finset.sum_range_succ, hh₁.coeff_natDegree, one_smul,
      Finset.sum_range]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl)
    rw [Algebra.smul_def, ← hcc' k]
    exact congrArg (· * γ ^ (k : ℕ)) (germMap_germOf D a hΦ (c' k) (hc' k)).symm
  have hHzero : ∀ᶠ y : D.zeroSet in 𝓝 a, H y = 0 := by
    refine eventually_eq_zero_of_pow hH (N := N) ?_
    rw [hHγ, ← map_pow]
    obtain ⟨q, hq⟩ := hN
    rw [hq, map_mul, hp0, zero_mul]
  -- a box
  obtain ⟨M, hM, hMsub⟩ := mem_nhds_subtype _ _ _ |>.mp hHzero
  let Ah : (Fin d → ℂ) ≃ₜ (Fin e → ℂ) × ℂ := (Homeomorph.subRight v₀).trans A.toHomeomorph
  have hAh (v) : Ah v = T v := rfl
  have hMV : M ∩ V ∈ 𝓝 v₀ := inter_mem hM (hV.mem_nhds hv₀)
  have hMA : Ah.symm ⁻¹' (M ∩ V) ∈ 𝓝 (0 : (Fin e → ℂ) × ℂ) := by
    have h2 : Ah.symm 0 = v₀ := by
      rw [Homeomorph.symm_apply_eq, hAh, hT0]
    refine Ah.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [h2]
    exact hMV
  obtain ⟨ε', hε', hε'sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hMA
  let ε : ℝ := min ε' ε₀
  have hε : 0 < ε := lt_min hε' hε₀
  have hεsub : Metric.ball (0 : (Fin e → ℂ) × ℂ) ε ⊆ Ah.symm ⁻¹' (M ∩ V) := (Metric.ball_subset_ball (min_le_left _ _)).trans hε'sub
  obtain ⟨η, hη, hηsum⟩ : ∃ η > 0, η * ∑ k : Fin n, ((ε / 2)⁻¹) ^ (n - (k : ℕ)) < 1 := by
    let S : ℝ := ∑ k : Fin n, ((ε / 2)⁻¹) ^ (n - (k : ℕ))
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
    refine ⟨(S + 1)⁻¹, by positivity, ?_⟩
    change (S + 1)⁻¹ * S < 1
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hcnear : ∀ᶠ z in 𝓝 (Φ a), ∀ k, AnalyticAt ℂ (c' k) z ∧ ‖c' k z‖ < η := eventually_all.mpr fun k ↦
    (hc' k).eventually_analyticAt.and ((hc' k).continuousAt.norm.eventually_lt continuousAt_const (by rw [hc'0, norm_zero]; exact hη))
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hcnear
  let ρ := min ρ₁ ε
  have hρ : 0 < ρ := lt_min hρ₁ hε
  let c : (Fin e → ℂ) → Fin n → ℂ := fun z k ↦ c' k z
  have hball : Metric.ball (Φ a) ρ = Metric.ball 0 ρ := by rw [hΦ0]
  have hcan (z) (hz : z ∈ Metric.ball (Φ a) ρ) (k) : AnalyticAt ℂ (c' k) z ∧ ‖c' k z‖ < η := hρ₁sub (Metric.ball_subset_ball (min_le_left _ _) hz) k
  refine ⟨n, c, ρ, ε, hρ, hε, min_le_right _ _, ?_, ?_, ?_, fun v hv1 hv2 ↦ ?_⟩
  · rw [← hball]
    intro z hz
    exact (differentiableAt_pi.mpr fun k ↦ (hcan z hz k).1.differentiableAt).differentiableWithinAt
  · rw [← hball]
    intro z hz w hw
    exact norm_lt_of_coeff_lt (c z) (by positivity) (fun k ↦ (hcan z hz k).2.le) hηsum hw
  · rw [← hball]
    refine exists_separable hρ (c := c) (fun k z hz ↦ (hcan z hz k).1) ?_ hh₁ rfl hsep
    have h2 : germPoly (a := c) (fun k z hz ↦ (hcan z hz k).1) (Metric.mem_ball_self hρ) = h₁ := by
      rw [germPoly]
      conv_rhs => rw [hh₁.as_sum, Finset.sum_range]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hcc' k]
    exact h2
  · have h2 : T v ∈ Metric.ball (0 : (Fin e → ℂ) × ℂ) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      refine max_lt ?_ hv2
      exact (mem_ball_zero_iff.mp hv1).trans_le (min_le_right _ _)
    have h3 := hεsub h2
    have h4 : Ah.symm (T v) = v := by rw [← hAh, Homeomorph.symm_apply_apply]
    rw [Set.mem_preimage, h4] at h3
    refine ⟨h3.2, fun hδv ↦ ?_⟩
    have h5 : H v = 0 := hMsub (show (⟨v, h3.2, fun _ ↦ hδv⟩ : D.zeroSet) ∈ Subtype.val ⁻¹' M from h3.1)
    rw [poly, eval_add, eval_pow, eval_X, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact h5

end SGA.SGA1.ExposeXII.HypersurfaceCoordinates

namespace SGA.SGA1.ExposeXII.RootSets

open SquarefreeFamily

variable {d e : ℕ}

/-- Near `p`, the set `Z` is the set of zeros of a holomorphic function. -/
def HasLocalEquation (Z : Set (Fin d → ℂ)) (p : Fin d → ℂ) : Prop :=
  ∃ F : (Fin d → ℂ) → ℂ, AnalyticAt ℂ F p ∧ ∀ᶠ x in 𝓝 p, x ∈ Z ↔ F x = 0

/-- A set with local equations meets a line in isolated points, if it does not contain a connected part of it. -/
theorem isolated_on_line {Z : Set (Fin d → ℂ)} {U : Set ℂ} (hUc : IsPreconnected U) {l : ℂ → Fin d → ℂ}
    (hl : ∀ t ∈ U, AnalyticAt ℂ l t) (hZ : ∀ t ∈ U, HasLocalEquation Z (l t)) {t₁ : ℂ} (ht₁ : t₁ ∈ U) (ht₁Z : l t₁ ∉ Z) :
    ∀ t ∈ U, ∀ᶠ s in 𝓝[≠] t, l s ∉ Z := by
  let N : Set ℂ := {t | ∀ᶠ s in 𝓝 t, l s ∈ Z}
  let N' : Set ℂ := {t | ∀ᶠ s in 𝓝[≠] t, l s ∉ Z}
  have hN : IsOpen N := isOpen_setOf_eventually_nhds
  have hN' : IsOpen N' := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.mp (show ∀ᶠ s in 𝓝[≠] t, l s ∉ Z from ht)
    filter_upwards [Metric.ball_mem_nhds t hη] with t' ht'
    by_cases htt : t' = t
    · rw [htt]
      exact ht
    · have h1 : Metric.ball t η ∩ {t}ᶜ ∈ 𝓝 t' := (Metric.isOpen_ball.inter isOpen_compl_singleton).mem_nhds ⟨ht', htt⟩
      change ∀ᶠ s in 𝓝[≠] t', l s ∉ Z
      filter_upwards [nhdsWithin_le_nhds h1] with s hs using hηs hs
  have hdisj : Disjoint N N' := by
    rw [Set.disjoint_left]
    intro t ht ht'
    have h1 : ∀ᶠ s in 𝓝[≠] t, l s ∈ Z ∧ l s ∉ Z :=
      (show ∀ᶠ s in 𝓝 t, l s ∈ Z from ht).filter_mono nhdsWithin_le_nhds |>.and ht'
    obtain ⟨s, hs, hs'⟩ := h1.exists
    exact hs' hs
  have hcov : U ⊆ N ∪ N' := by
    intro t ht
    obtain ⟨F, hF, hFZ⟩ := hZ t ht
    have h1 : AnalyticAt ℂ (fun s ↦ F (l s)) t := AnalyticAt.comp (g := F) (f := l) hF (hl t ht)
    have h2 := (hl t ht).continuousAt.eventually hFZ
    rcases h1.eventually_eq_zero_or_eventually_ne_zero with h | h
    · left
      filter_upwards [h, h2] with s hs hs' using hs'.mpr hs
    · right
      filter_upwards [h, nhdsWithin_le_nhds h2] with s hs hs' hsZ using hs (hs'.mp hsZ)
  have ht₁N : t₁ ∉ N := fun h ↦ ht₁Z (show ∀ᶠ s in 𝓝 t₁, l s ∈ Z from h).self_of_nhds
  exact hUc.subset_right_of_subset_union hN hN' hdisj hcov ⟨t₁, ht₁, (hcov ht₁).resolve_left ht₁N⟩

/-- Isolated points in a compact set: there are finitely many. -/
lemma finite_of_isolated {K P : Set ℂ} (hK : IsCompact K) (hP : ∀ t ∈ K, ∀ᶠ s in 𝓝[≠] t, s ∉ P) : (K ∩ P).Finite := by
  by_contra hinf
  obtain ⟨t, htK, ht⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK Set.inter_subset_left
  have h1 : ∃ᶠ s in 𝓝[≠] t, s ∈ K ∩ P := accPt_iff_frequently_nhdsNE.mp ht
  exact h1 ((hP t htK).mono fun s hs h ↦ hs h.2)

/-- A holomorphic function on a convex open subset of `ℂ`: the set where it is not zero is connected. -/
lemma isPreconnected_ne_zero_plane {B : Set ℂ} (hB : IsOpen B) (hBc : Convex ℝ B) {h : ℂ → ℂ} (hh : ∀ t ∈ B, AnalyticAt ℂ h t)
    (hne : ∃ t ∈ B, h t ≠ 0) : IsPreconnected (B ∩ {t | h t ≠ 0}) := by
  obtain ⟨c, hc, hc0⟩ := hne
  let B' : Set (Fin 1 → ℂ) := (fun z ↦ z 0) ⁻¹' B
  have hB' : IsOpen B' := hB.preimage (continuous_apply 0)
  have hB'c : Convex ℝ B' := hBc.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0)
  have h1 := isPreconnected_ne_zero hB' ⟨⟨fun _ ↦ c, hc⟩, hB'c.isPreconnected⟩ (g := fun z ↦ h (z 0))
    (fun z hz ↦ AnalyticAt.comp (g := h) (f := fun z : Fin 1 → ℂ ↦ z 0) (hh _ hz) (MvPowerSeries.analyticAt_apply 0 z)) ⟨fun _ ↦ c, hc, hc0⟩
  have h2 := h1.image (fun z : Fin 1 → ℂ ↦ z 0) (continuous_apply 0).continuousOn
  have h3 : (fun z : Fin 1 → ℂ ↦ z 0) '' (B' ∩ {z | h (z 0) ≠ 0}) = B ∩ {t | h t ≠ 0} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨hz, hz0⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨fun _ ↦ x, ⟨hx, hx0⟩, rfl⟩
  rwa [h3] at h2

end SGA.SGA1.ExposeXII.RootSets
