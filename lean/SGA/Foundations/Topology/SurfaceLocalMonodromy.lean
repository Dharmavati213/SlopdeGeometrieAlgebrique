/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceBranchedCovering
import SGA.Foundations.Topology.SurfaceCovering
import SGA.Foundations.Topology.SurfaceTurns
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Branched coverings of the sphere near a branch point

Let `p : Y → ℙ¹(ℂ)` be a branched covering of the sphere (`Complex.BranchedCoveringOfSphere`), `Y`
compact Hausdorff, and `t` a point of its branch locus `B`. Over a small punctured disc around `t`
the covering is the disjoint union of the punctured discs around the points `q` over `t`, and the
map is `w ↦ w ^ e_q` on each of them. Hence a loop `σ` around `t` acts on a fibre of the covering as
follows (`Complex.BranchedCoveringOfSphere.exists_ends`): its cycles correspond to the points `q`
over `t`, the cycle of `q` has length `e_q`, and `σ ^ e_q` lifts to a loop around `q`.

## References

* [O. Forster, *Lectures on Riemann Surfaces*, §4–5][forster1981]
-/

open Set Metric Topology OnePoint Filter

noncomputable section

namespace Complex.BranchedCoveringOfSphere

variable {Y : Type} [TopologicalSpace Y] {p : Y → OnePoint ℂ} (D : BranchedCoveringOfSphere Y p)

/-- The sphere minus the branch locus. -/
abbrev Base : Type := ↥((↑D.B : Set (OnePoint ℂ))ᶜ)

/-- The part of `Y` off the branch locus, a covering of the base. -/
abbrev Total : Type := ↥(p ⁻¹' (↑D.B : Set (OnePoint ℂ))ᶜ)

/-- The covering `Y ∖ p⁻¹(B) → ℙ¹(ℂ) ∖ B`. -/
def proj : C(D.Total, D.Base) :=
  ⟨fun y ↦ ⟨p y, y.2⟩, Continuous.subtype_mk (D.continuous.comp continuous_subtype_val) _⟩

lemma isCoveringMap_proj : IsCoveringMap D.proj := D.isCoveringMap

/-- `R` is a small radius around the branch point `t`: the disc of radius `R` in the standard
coordinate at `t` contains no other branch point and lies in the image of all the charts at the
points over `t`, and the points over this disc lie in exactly one of these charts. -/
structure LocalRadius (t : OnePoint ℂ) (R : ℝ) : Prop where
  mem : t ∈ D.B
  pos : 0 < R
  notMem : ∀ w : ℂ, w ≠ 0 → ‖w‖ < R → sphereCoordInv t w ∉ D.B
  lt : ∀ q, p q = t → ∀ w : ℂ, ‖w‖ < R → ‖w‖ < D.r q ^ D.e q
  cover : ∀ (y : Y) (w : ℂ), ‖w‖ < R → p y = sphereCoordInv t w → ∃ q, p q = t ∧ y ∈ D.W q
  disj : ∀ (q q' y : Y), p q = t → p q' = t → y ∈ D.W q → y ∈ D.W q' →
    ∀ w : ℂ, ‖w‖ < R → p y = sphereCoordInv t w → q = q'

theorem exists_localRadius [CompactSpace Y] [T2Space Y] {t : OnePoint ℂ} (ht : t ∈ D.B) :
    ∃ R, D.LocalRadius t R := by
  have hcont : Tendsto (sphereCoordInv t) (𝓝 0) (𝓝 t) := by
    have := (continuous_sphereCoordInv t).tendsto 0
    rwa [sphereCoordInv_zero] at this
  have hfin := D.finite_fibre t
  -- no other branch point
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), sphereCoordInv t w ∉ ((↑D.B : Set (OnePoint ℂ)) \ {t}) :=
    hcont.eventually_mem ((D.B.finite_toSet.subset
      (sdiff_subset : (↑D.B : Set (OnePoint ℂ)) \ {t} ⊆ _)).isClosed.isOpen_compl.mem_nhds
        (fun h ↦ h.2 rfl))
  -- inside the charts
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ q ∈ p ⁻¹' {t}, ‖w‖ < D.r q ^ D.e q := by
    refine (eventually_all_finite hfin).mpr fun q hq ↦ ?_
    have hqB : q ∈ p ⁻¹' (↑D.B : Set (OnePoint ℂ)) := by
      rw [mem_preimage, show p q = t from hq]; exact ht
    exact (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
      (gt_mem_nhds (pow_pos (D.r_pos q hqB) _))
  -- covered by the charts
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), sphereCoordInv t w ∉ p '' (⋃ q ∈ p ⁻¹' {t}, D.W q)ᶜ := by
    refine hcont.eventually (IsOpen.mem_nhds (IsClosed.isOpen_compl (self := ?_)) ?_)
    · refine ((isOpen_biUnion fun q hq ↦ D.isOpen_W q ?_).isClosed_compl.isCompact.image
        D.continuous).isClosed
      rw [mem_preimage, show p q = t from hq]; exact ht
    · rintro ⟨y, hy, hyt⟩
      refine hy (mem_iUnion₂.mpr ⟨y, hyt, D.mem_W y ?_⟩)
      rw [mem_preimage, hyt]; exact ht
  -- by one chart
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ q ∈ p ⁻¹' {t}, ∀ y ∈ D.W q, p y = sphereCoordInv t w → y ∈ U q := by
    refine (eventually_all_finite hfin).mpr fun q hq ↦ ?_
    have hqt : p q = t := hq
    have hqB : q ∈ p ⁻¹' (↑D.B : Set (OnePoint ℂ)) := by
      rw [mem_preimage, hqt]; exact ht
    have hr := D.r_pos q hqB
    let z₀ : ball (0 : ℂ) (D.r q) := ⟨0, mem_ball_self hr⟩
    have hz₀ : (D.φ q).symm z₀ = ⟨q, D.mem_W q hqB⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (D.φ_self q hqB).symm
    have hev : ∀ᶠ z in 𝓝 z₀, ((D.φ q).symm z : Y) ∈ U q :=
      (continuous_subtype_val.comp (D.φ q).symm.continuous).continuousAt.eventually_mem
        ((hU q).2.mem_nhds (by
          change (((D.φ q).symm z₀ : D.W q) : Y) ∈ U q
          rw [hz₀]
          exact (hU q).1))
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.mp hev
    have hev' : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < ε ^ D.e q :=
      (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually
        (gt_mem_nhds (pow_pos hε _))
    filter_upwards [hev'] with w hw y hy hyw
    have h := D.sphereCoord_eq q hqB ⟨y, hy⟩
    rw [hqt, hyw, sphereCoord_sphereCoordInv] at h
    have h' : ‖(D.φ q ⟨y, hy⟩ : ℂ)‖ < ε :=
      lt_of_pow_lt_pow_left₀ (D.e q) hε.le (by rw [← norm_pow, ← h]; exact hw)
    have h'' := @hεU (D.φ q ⟨y, hy⟩) (by
      change dist (D.φ q ⟨y, hy⟩ : ℂ) 0 < ε
      rwa [dist_zero_right])
    rwa [Homeomorph.symm_apply_apply] at h''
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp ((h1.and h2).and (h3.and h4))
  have hball' (w : ℂ) (hw : ‖w‖ < R) := @hball w (by rwa [dist_zero_right])
  refine ⟨R, ht, hR, fun w hw0 hw hB ↦ (hball' w hw).1.1 ⟨hB, fun h ↦ hw0 ?_⟩,
    fun q hq w hw ↦ (hball' w hw).1.2 q hq, fun y w hw hy ↦ ?_,
    fun q q' y hq hq' hy hy' w hw hyw ↦ ?_⟩
  · have := congrArg (sphereCoord t) (show sphereCoordInv t w = t from h)
    rwa [sphereCoord_sphereCoordInv, sphereCoord_self] at this
  · by_contra hcon
    push Not at hcon
    refine (hball' w hw).2.1 ⟨y, fun hy' ↦ ?_, hy⟩
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy'
    exact hcon q hq hyq
  · by_contra hne
    exact (hUd hq hq' hne).le_bot ⟨(hball' w hw).2.2 q hq y hy hyw,
      (hball' w hw).2.2 q' hq' y hy' hyw⟩

section Local

variable {D} {t : OnePoint ℂ} {R : ℝ} (h : D.LocalRadius t R)
include h

lemma LocalRadius.mem_preimage {q : Y} (hq : p q = t) : q ∈ p ⁻¹' (↑D.B : Set (OnePoint ℂ)) := by
  rw [Set.mem_preimage, hq]; exact h.mem

omit h in
/-- The radius of the disc at `q` over the disc of radius `R` at `t`. -/
def radius (D : BranchedCoveringOfSphere Y p) (R : ℝ) (q : Y) : ℝ := R ^ ((D.e q : ℝ)⁻¹)

lemma LocalRadius.radius_pow {q : Y} (hq : p q = t) : radius D R q ^ D.e q = R :=
  Real.rpow_inv_natCast_pow h.pos.le (D.e_pos q (h.mem_preimage hq)).ne'

lemma LocalRadius.radius_pos (q : Y) : 0 < radius D R q := Real.rpow_pos_of_pos h.pos _

/-- The punctured disc at `t`. -/
def baseDisc : C(PuncturedBall R, D.Base) :=
  ⟨fun w ↦ ⟨sphereCoordInv t w, h.notMem w w.2.2 (mem_ball_zero_iff.mp w.2.1)⟩,
    Continuous.subtype_mk ((continuous_sphereCoordInv t).comp continuous_subtype_val) _⟩

variable {q : Y} (hq : p q = t)
include hq

/-- The map `w ↦ w ^ e_q` between punctured discs. -/
def powPt (w : PuncturedBall (radius D R q)) : PuncturedBall R :=
  ⟨(w : ℂ) ^ D.e q, by
    refine ⟨?_, pow_ne_zero _ w.2.2⟩
    rw [mem_ball_zero_iff, norm_pow]
    exact (pow_lt_pow_left₀ (mem_ball_zero_iff.mp w.2.1) (norm_nonneg _)
      (D.e_pos q (h.mem_preimage hq)).ne').trans_eq (h.radius_pow hq)⟩

lemma mem_ball_of_puncturedBall (w : PuncturedBall (radius D R q)) :
    (w : ℂ) ∈ ball (0 : ℂ) (D.r q) := by
  have h1 := mem_ball_zero_iff.mp (powPt h hq w).2.1
  have h2 := h.lt q hq _ h1
  change ‖(w : ℂ) ^ D.e q‖ < _ at h2
  rw [norm_pow] at h2
  exact mem_ball_zero_iff.mpr
    (lt_of_pow_lt_pow_left₀ _ (D.r_pos q (h.mem_preimage hq)).le h2)

/-- The point of `Y` with coordinate `w` in the chart at `q`. -/
def chartPt (w : PuncturedBall (radius D R q)) : D.W q :=
  (D.φ q).symm ⟨w, mem_ball_of_puncturedBall h hq w⟩

lemma p_chartPt (w : PuncturedBall (radius D R q)) :
    p (chartPt h hq w) = sphereCoordInv t ((w : ℂ) ^ D.e q) := by
  have h1 := D.sphereCoord_eq q (h.mem_preimage hq) (chartPt h hq w)
  rw [chartPt, Homeomorph.apply_symm_apply, hq] at h1
  have h2 : sphereCoord t (p (chartPt h hq w)) = (w : ℂ) ^ D.e q := h1
  rw [← h2, sphereCoordInv_sphereCoord]
  rw [h2]
  exact pow_ne_zero _ w.2.2

lemma chartPt_mem (w : PuncturedBall (radius D R q)) :
    (chartPt h hq w : Y) ∈ p ⁻¹' (↑D.B : Set (OnePoint ℂ))ᶜ := by
  rw [Set.mem_preimage, p_chartPt h hq]
  exact h.notMem _ (pow_ne_zero _ w.2.2) (mem_ball_zero_iff.mp (powPt h hq w).2.1)

/-- The punctured disc at `q`. -/
def disc : C(PuncturedBall (radius D R q), D.Total) where
  toFun w := ⟨chartPt h hq w, chartPt_mem h hq w⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    ((D.φ q).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _

lemma proj_disc (w : PuncturedBall (radius D R q)) :
    D.proj (disc h hq w) = baseDisc h (powPt h hq w) :=
  Subtype.ext (p_chartPt h hq w)

lemma disc_mem (w : PuncturedBall (radius D R q)) : (disc h hq w : Y) ∈ D.W q :=
  (chartPt h hq w).2

lemma coord_disc (w : PuncturedBall (radius D R q)) : D.coord q (disc h hq w) = w := by
  rw [coord, dite_eq_left (disc_mem h hq w)]
  change (D.φ q (chartPt h hq w) : ℂ) = w
  rw [chartPt, Homeomorph.apply_symm_apply]

omit hq in
/-- Every point over the punctured disc at `t` lies in one of the punctured discs at the points
over `t`. -/
lemma exists_disc_eq (x : D.Total) (w : PuncturedBall R) (hx : D.proj x = baseDisc h w) :
    ∃ (q : Y) (hq : p q = t) (w₀ : PuncturedBall (radius D R q)),
      powPt h hq w₀ = w ∧ disc h hq w₀ = x := by
  have hx' : p x = sphereCoordInv t w := congrArg Subtype.val hx
  have hw := mem_ball_zero_iff.mp w.2.1
  obtain ⟨q, hq, hxq⟩ := h.cover x w hw hx'
  have h1 := D.sphereCoord_eq q (h.mem_preimage hq) ⟨x, hxq⟩
  rw [hq, hx', sphereCoord_sphereCoordInv] at h1
  have he := (D.e_pos q (h.mem_preimage hq)).ne'
  have hne : (D.φ q ⟨x, hxq⟩ : ℂ) ≠ 0 := fun h0 ↦ w.2.2 (by rw [mem_singleton_iff, h1, h0, zero_pow he])
  let w₀ : PuncturedBall (radius D R q) := ⟨D.φ q ⟨x, hxq⟩, by
    refine ⟨mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ (D.e q) (h.radius_pos q).le ?_), hne⟩
    rw [h.radius_pow hq, ← norm_pow, ← h1]
    exact hw⟩
  refine ⟨q, hq, w₀, Subtype.ext h1.symm, Subtype.ext ?_⟩
  change ((D.φ q).symm ⟨(D.φ q ⟨x, hxq⟩ : ℂ), _⟩ : Y) = x
  rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]

/-- The punctured discs at two points over `t` do not meet. -/
lemma eq_of_disc_eq {q' : Y} (hq' : p q' = t) {w : PuncturedBall (radius D R q)}
    {w' : PuncturedBall (radius D R q')} (hd : disc h hq w = disc h hq' w') : q = q' :=
  h.disj q q' (disc h hq w) hq hq' (disc_mem h hq w) (hd ▸ disc_mem h hq' w') _
    (mem_ball_zero_iff.mp (powPt h hq w).2.1) (p_chartPt h hq w)

lemma disc_injective : Function.Injective (disc h hq) := fun w w' hw ↦
  Subtype.ext (by rw [← coord_disc h hq w, hw, coord_disc])

/-! ### The monodromy of a small circle -/

lemma exp_pow_e (θ : ℝ) :
    exp (2 * Real.pi * ((θ / D.e q : ℝ) : ℂ) * I) ^ D.e q = exp (2 * Real.pi * θ * I) := by
  have he : ((D.e q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.e_pos q (h.mem_preimage hq)).ne'
  rw [← exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma powPt_rotPt (w : PuncturedBall (radius D R q)) (θ : ℝ) :
    powPt h hq (rotPt w (θ / D.e q)) = rotPt (powPt h hq w) θ :=
  Subtype.ext (by
    change ((w : ℂ) * exp (2 * Real.pi * ((θ / D.e q : ℝ) : ℂ) * I)) ^ D.e q = _
    rw [mul_pow, exp_pow_e h hq]
    rfl)

lemma powPt_rot (w : PuncturedBall (radius D R q)) (θ : ℝ) (s : unitInterval) :
    powPt h hq (rot w (θ / D.e q) s) = rot (powPt h hq w) θ s := by
  change powPt h hq (rotPt w (θ / D.e q * s)) = rotPt (powPt h hq w) (θ * s)
  rw [← powPt_rotPt h hq, div_mul_eq_mul_div]

omit hq in
/-- The class of the small circle around `t` through `w`. -/
def circ (w : PuncturedBall R) : FundamentalGroup D.Base (baseDisc h w) :=
  FundamentalGroup.map (baseDisc h) w (turnClass w 1)

omit hq in
lemma circ_pow (w : PuncturedBall R) (n : ℕ) :
    circ h w ^ n = FundamentalGroup.map (baseDisc h) w (turnClass w n) := by
  rw [circ, ← map_pow, ← turnClass_eq_pow]

lemma proj_rotPt (w : PuncturedBall (radius D R q)) (n : ℕ) :
    D.proj (disc h hq (rotPt w ((n : ℝ) / D.e q))) = baseDisc h (powPt h hq w) := by
  rw [proj_disc, powPt_rotPt, rotPt_natCast]

/-- The small circle around `t`, run `n` times, moves the point with coordinate `w` in the chart
at `q` to the point with coordinate `w exp(2πin/e_q)`. -/
lemma monodromy_circ_pow (w : PuncturedBall (radius D R q)) (n : ℕ) :
    D.isCoveringMap_proj.monodromy (circ h (powPt h hq w) ^ n) ⟨disc h hq w, proj_disc h hq w⟩ =
      ⟨disc h hq (rotPt w ((n : ℝ) / D.e q)), proj_rotPt h hq w n⟩ := by
  refine D.isCoveringMap_proj.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk ((rot w ((n : ℝ) / D.e q)).map (disc h hq).continuous)) ?_
  rw [circ_pow]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s ↦ ?_))
  change D.proj (disc h hq (rot w ((n : ℝ) / D.e q) s)) = baseDisc h (rot (powPt h hq w) n s)
  rw [proj_disc, powPt_rot]

/-- The loop around `q` through the point with coordinate `w`. -/
def loop (w : PuncturedBall (radius D R q)) : FundamentalGroup D.Total (disc h hq w) :=
  FundamentalGroup.map (disc h hq) w (turnClass w 1)

lemma isLoopAround_loop (w : PuncturedBall (radius D R q)) :
    D.IsLoopAround ((↑) : D.Total → Y) q (loop h hq w) :=
  (isLoopAround_turn w).map (disc h hq) (coord_disc h hq)

/-- The loop around `q` lies over the `e_q`-th power of the small circle around `t`. -/
lemma map_loop (w : PuncturedBall (radius D R q)) :
    Path.Homotopic.Quotient.map (loop h hq w) D.proj =
      Path.Homotopic.Quotient.cast (circ h (powPt h hq w) ^ D.e q) (proj_disc h hq w)
        (proj_disc h hq w) := by
  rw [circ_pow]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s ↦ ?_))
  change D.proj (disc h hq (rot w ((1 : ℕ) : ℝ) s)) =
    baseDisc h (rot (powPt h hq w) ((D.e q : ℕ) : ℝ) s)
  have he : ((D.e q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (D.e_pos q (h.mem_preimage hq)).ne'
  rw [proj_disc, ← powPt_rot, div_self he, Nat.cast_one]

end Local

end Complex.BranchedCoveringOfSphere
