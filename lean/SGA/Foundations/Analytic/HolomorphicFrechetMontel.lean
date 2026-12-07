/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.HolomorphicFrechet
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Montel's theorem in several variables

Let `W' ⊆ W` be open subsets of `ℂ^σ` (`σ` finite) such that the closure of `W'` is compact and
contained in `W`. Then the restriction `𝒪(W) → 𝒪(W')` is a compact operator for the topologies
of compact convergence (`AnalyticGeometry.isCompactOperator_holomorphicRestrict`): the
neighbourhood of `0` formed by the functions bounded by `1` on a compact neighbourhood `L` of
`closure W'` in `W` has relatively compact image.

The proof: if `L` is the closed `δ`-thickening of `closure W'`, the Schwarz lemma on the polydisc
of radius `δ` (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) gives
`|f(y) - f(x)| ≤ 2 δ⁻¹ |y - x|` for `x, y ∈ W'` close to each other and `|f| < 1` on `L`, so the
image is equicontinuous and pointwise bounded on `W'`; the Arzelà–Ascoli theorem
(`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`) concludes, and the limits are holomorphic
by Weierstrass's theorem (`AnalyticGeometry.isClosed_holomorphicFunctions`).

References: Gunning–Rossi, *Analytic functions of several complex variables*, Chapter I;
Grauert–Remmert, *Theory of Stein spaces*, Chapter V.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric

namespace AnalyticGeometry

variable {σ : Type} [Fintype σ]

/-- **Montel's theorem**: if `W' ⊆ W` are open subsets of `ℂ^σ` and the closure of `W'` is a
compact subset of `W`, the restriction `𝒪(W) → 𝒪(W')` is a compact operator for the topologies of
compact convergence. -/
theorem isCompactOperator_holomorphicRestrict {W W' : Opens (σ → ℂ)} (h : W' ≤ W)
    (hc : IsCompact (closure (W' : Set (σ → ℂ)))) (hcl : closure (W' : Set (σ → ℂ)) ⊆ W) :
    IsCompactOperator (holomorphicRestrict h) := by
  set K := closure (W' : Set (σ → ℂ))
  -- a compact neighbourhood `L` of `K` inside `W`
  obtain ⟨δ, hδ, hδW⟩ := hc.exists_cthickening_subset_open W.2 hcl
  set L := cthickening δ K
  have hL : IsCompact L := hc.cthickening
  set LW : Set W := Subtype.val ⁻¹' L
  have hLW : IsCompact LW :=
    (Topology.IsEmbedding.subtypeVal.isCompact_preimage_iff (by
      rw [Subtype.range_coe]
      exact hδW)).mpr hL
  -- the neighbourhood of `0`: functions bounded by `1` on `L`
  set V : Set C(W, ℂ) := {f | MapsTo f LW (ball 0 1)}
  have hV : IsOpen V := ContinuousMap.isOpen_setOfPred_mapsTo hLW isOpen_ball
  set U : Set (holomorphicFunctions W) := Subtype.val ⁻¹' V
  have hU : U ∈ 𝓝 (0 : holomorphicFunctions W) :=
    (hV.preimage continuous_subtype_val).mem_nhds fun x _ ↦ by simp
  -- the bound on `L`
  have hbound : ∀ f ∈ U, ∀ z ∈ L, ‖extendByZero ⇑(f : C(W, ℂ)) z‖ < 1 := by
    intro f hf z hz
    rw [extendByZero_of_mem _ (hδW hz)]
    simpa using hf (show (⟨z, hδW hz⟩ : W) ∈ LW from hz)
  -- the Schwarz lemma on polydiscs of radius `δ` centred at points of `K`
  have hschwarz : ∀ f ∈ U, ∀ x ∈ K, ∀ y ∈ ball x δ,
      dist (extendByZero ⇑(f : C(W, ℂ)) y) (extendByZero ⇑(f : C(W, ℂ)) x) ≤
        2 / δ * dist y x := by
    intro f hf x hx y hy
    have hball : ball x δ ⊆ L := ball_subset_closedBall.trans (closedBall_subset_cthickening hx δ)
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (fun z hz ↦ ?_) (fun z hz ↦ ?_) hy
    · exact (analyticAt_extendByZero f (hδW (hball hz))).differentiableAt.differentiableWithinAt
    · rw [mem_closedBall, dist_eq_norm]
      have h1 := hbound f hf z (hball hz)
      have h2 := hbound f hf x (hball (mem_ball_self hδ))
      linarith [norm_sub_le (extendByZero ⇑(f : C(W, ℂ)) z) (extendByZero ⇑(f : C(W, ℂ)) x)]
  -- the image of `U`
  set A : Set C(W', ℂ) := (fun f ↦ (holomorphicRestrict h f : C(W', ℂ))) '' U
  have hval : ∀ (f : holomorphicFunctions W) (y : W'),
      (holomorphicRestrict h f : C(W', ℂ)) y = extendByZero ⇑(f : C(W, ℂ)) y := fun f y ↦ by
    rw [extendByZero_of_mem _ (h y.2)]
    rfl
  have hequi : Equicontinuous ((DFunLike.coe : C(W', ℂ) → W' → ℂ) ∘ ((↑) : A → C(W', ℂ))) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    set η := min δ (ε * δ / 4)
    have hη : 0 < η := lt_min hδ (by positivity)
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (ball_mem_nhds _ hη)] with y hy
    rintro ⟨_, f, hf, rfl⟩
    simp only [Function.comp_apply]
    rw [hval, hval, dist_comm]
    have hyx : dist (y : σ → ℂ) x < η := hy
    have hyδ : (y : σ → ℂ) ∈ ball (x : σ → ℂ) δ := hyx.trans_le (min_le_left _ _)
    refine (hschwarz f hf x (subset_closure x.2) y hyδ).trans_lt ?_
    calc 2 / δ * dist (y : σ → ℂ) x ≤ 2 / δ * (ε * δ / 4) := by
          gcongr
          exact hyx.le.trans (min_le_right _ _)
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  -- Arzelà–Ascoli
  have hemb : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set W' | IsCompact K} ∘ (DFunLike.coe : C(W', ℂ) → W' → ℂ)) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
      have := ContinuousMap.range_toUniformOnFunIsCompact (α := W') (β := ℂ)
      exact this ▸ UniformOnFun.isClosed_setOfPred_continuous
        CompactlyCoherentSpace.isCoherentWith⟩
  have hA : IsCompact (closure A) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ hK ↦ hK) hemb
      (fun K _ ↦ hequi.equicontinuousOn K) fun K _ x _ ↦
        ⟨closedBall 0 1, isCompact_closedBall 0 1, by
          rintro _ ⟨f, hf, rfl⟩
          rw [mem_closedBall, dist_zero_right, hval]
          exact (hbound f hf x (closedBall_subset_cthickening (subset_closure x.2) δ
            (mem_closedBall_self hδ.le))).le⟩
  refine ⟨Subtype.val ⁻¹' closure A,
    (isClosed_holomorphicFunctions W').isClosedEmbedding_subtypeVal.isCompact_preimage hA,
    mem_of_superset hU fun f hf ↦ subset_closure ⟨f, hf, rfl⟩⟩

end AnalyticGeometry
