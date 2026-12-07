/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.OpenChart

/-!
# SGA 1, XII.5.4 for Riemann surfaces

Let `X` be a Riemann surface: a Hausdorff analytic space over `ℂ` in which every point has a neighbourhood isomorphic to an open subset of
`ℂ`. Then XII.5.4 holds for `X` (`nonempty_normalExtension_of_curve`): a normal finite covering of the complement of a closed analytic
subset `Y` without interior points, that is étale off another such subset, extends to a normal finite covering of `X`.

The reason is that `Y` is a set of isolated points, so it is a divisor with normal crossings.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y : Set X}

/-- A closed analytic subset of a Riemann surface without interior points is a divisor with normal crossings. -/
theorem nonempty_normalCrossingsChart_of_curve (hY : IsAnalyticSubset Y) (hint : interior Y = ∅) {y : X} (hy : y ∈ Y)
    (K : OpenChart s y) (hK : K.n = 1) : Nonempty (NormalCrossingsChart s Y y) := by
  obtain ⟨k, g, hg, hgY⟩ := K.exists_equations hY
  have hκ := K.isOpenImmersion
  obtain ⟨V', hV', hsub, hcV', hmem⟩ : ∃ (V' : Set (Fin K.n → ℂ)) (_ : IsOpen V') (hsub : V' ⊆ K.V) (_ : K.c ∈ V'),
      ∀ z (hz : z ∈ V'), K.κ.base (openPoint (hV := K.isOpen_V) z (hsub hz)) ∈ Y → z = K.c := by
    obtain ⟨n, V, hV, κ, hκ, hκs, c, hcV, hcy⟩ := K
    dsimp only at hK
    subst hK
    dsimp only at k g hg hgY ⊢
    have hc : (fun _ : Fin 1 ↦ c 0) = c := funext fun i ↦ by rw [Subsingleton.elim i 0]
    have hι : AnalyticAt ℂ (fun t : ℂ ↦ (fun _ : Fin 1 ↦ t)) (c 0) :=
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ).analyticAt (c 0)
    have hιc : Tendsto (fun z : Fin 1 → ℂ ↦ z 0) (𝓝 c) (𝓝 (c 0)) := (continuous_apply 0).tendsto c
    have hz0 (z : Fin 1 → ℂ) : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ by rw [Subsingleton.elim i 0]
    have han (i : Fin k) : AnalyticAt ℂ (fun t : ℂ ↦ g i fun _ ↦ t) (c 0) := by
      have h1 : AnalyticAt ℂ (g i) (fun _ : Fin 1 ↦ c 0) := by
        rw [hc]
        exact (hg i).self_of_nhds
      exact h1.comp hι
    by_cases hall : ∀ i, ∀ᶠ t in 𝓝 (c 0), g i (fun _ ↦ t) = 0
    · -- then `Y` is a neighbourhood of `y`
      exfalso
      have h1 : ∀ᶠ z in 𝓝 c, ∀ i, g i z = 0 := by
        refine eventually_all.mpr fun i ↦ ?_
        filter_upwards [hιc.eventually (hall i)] with z hz
        rwa [hz0] at hz
      have h2 : ∀ᶠ p in 𝓝 (openPoint (hV := hV) c hcV), κ.base p ∈ Y := by
        have h3 : Tendsto (fun p : ((AffineSpace.model 1).restrictU V hV).zeroSet ↦ (p.1 : Fin 1 → ℂ))
            (𝓝 (openPoint (hV := hV) c hcV)) (𝓝 c) := continuous_subtype_val.tendsto _
        filter_upwards [h3.eventually h1, h3.eventually hgY] with p hp hp'
        obtain ⟨hz, h4⟩ := hp'
        exact h4.mpr hp
      have hκe : IsOpenEmbedding κ.base := hκ.base_open
      have h3 : Y ∈ 𝓝 y := by
        rw [← hcy, ← hκe.map_nhds_eq]
        exact h2
      have h4 : y ∈ interior Y := mem_interior_iff_mem_nhds.mpr h3
      rw [hint] at h4
      exact h4
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have h1 := (han i).eventually_eq_zero_or_eventually_ne_zero.resolve_left hi
      rw [eventually_nhdsWithin_iff] at h1
      have h2 : ∀ᶠ z in 𝓝 c, z ≠ c → g i z ≠ 0 := by
        filter_upwards [hιc.eventually h1] with z hz hzc
        have h3 := hz (fun h ↦ hzc (by rw [← hz0 z, ← hc]; funext; exact h))
        rwa [hz0] at h3
      obtain ⟨N, hN, hNo, hcN⟩ := eventually_nhds_iff.mp (h2.and hgY)
      refine ⟨V ∩ N, hV.inter hNo, Set.inter_subset_left, ⟨hcV, hcN⟩, fun z hz hzY ↦ ?_⟩
      by_contra hzc
      obtain ⟨hzV, h3⟩ := (hN z hz.2).2
      exact (hN z hz.2).1 hzc (h3.mp hzY i)
  obtain ⟨κ', hκ'o, hκ's, hκ'b⟩ := K.exists_shrink hV' hsub
  have hbc : κ'.base (openPoint K.c hcV') = y := (hκ'b K.c hcV').trans K.base_c
  refine ⟨⟨K.n, V', hV', κ', hκ'o, hκ's, K.c, hcV', hbc, Finset.univ, fun z hz ↦ ⟨fun h ↦ ?_, ?_⟩⟩⟩
  · rw [hκ'b] at h
    rw [hmem z hz h]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  · rintro ⟨i, -, hi⟩
    have h1 : z = K.c := by
      funext i'
      have h2 : i' = i := by
        apply Fin.ext
        have := i.2
        have := i'.2
        omega
      rw [h2, hi]
    have h2 : κ'.base (openPoint z hz) = y := by
      subst h1
      exact hbc
    rw [h2]
    exact hy

/-- **XII.5.4 for Riemann surfaces.** Let `X` be a normal Hausdorff analytic space over `ℂ` in which every point has a neighbourhood
isomorphic to an open subset of `ℂ`. Let `Y` and `S` be closed analytic subsets without interior points, and `U'` a normal finite covering
of `X ∖ Y` that is étale off `S`. Then `U'` extends to a normal finite covering of `X`.

Difference from SGA: `X` has dimension one. (A normal space of dimension one has such charts; this is not proved here.) -/
theorem nonempty_normalExtension_of_curve [T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s) (hn : IsNormalSpace X)
    (hK : ∀ x : X, ∃ K : OpenChart s x, K.n = 1) (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ) {U' : LocallyRingedSpace.{0}}
    [T2Space U'.toPresheafedSpace] (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r₀ ≫ partOverι (𝟙 X) hY.isClosed) ≫ s)) (hU'n : IsNormalSpace U') (hr₀ : IsFiniteCovering r₀)
    {S : Set X} (hS : IsAnalyticSubset S) (hSint : interior S = ∅)
    (het : ∀ z : U', (r₀ ≫ partOverι (𝟙 X) hY.isClosed).base z ∉ S → ∃ (W : Opens U') (_ : z ∈ W),
      LocallyRingedSpace.IsOpenImmersion (U'.ofRestrict W.isOpenEmbedding ≫ r₀)) :
    Nonempty (NormalExtension s (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) := by
  have hYS : IsAnalyticSubset (Y ∪ S) := isAnalyticSubset_union hY hS
  have hint : interior (Y ∪ S) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hY.isClosed hSint]
    exact interior_eq_empty_iff_dense_compl.mpr hdense
  obtain ⟨r₁, hr₁, hfin, hl⟩ := exists_restrict_etale hY.isClosed hYS.isClosed r₀ hr₀.isFiniteMap Set.subset_union_left
    fun z hz ↦ het z fun hzS ↦ hz (Or.inr hzS)
  have hT2' := t2Space_restrict (partOver (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hYS.isClosed)
  have hE := nonempty_normalExtension_of_normalCrossings hX hn hYS (interior_eq_empty_iff_dense_compl.mp hint)
    (fun y hy ↦ by
      obtain ⟨K, hK1⟩ := hK y
      exact nonempty_normalCrossingsChart_of_curve hYS hint hy K hK1) r₁ hfin hl
  rw [hr₁] at hE
  exact nonempty_normalExtension_of_larger hX hY hYS hint r₀ hU' hU'n hr₀ hE

end SGA.SGA1.ExposeXII
