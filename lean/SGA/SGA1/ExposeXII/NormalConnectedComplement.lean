/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticSpacePoints
import SGA.Foundations.Analytic.WeaklyHolomorphicLocalModel

/-!
# SGA 1, XII.2.5: a connected normal analytic space stays connected off a thin closed subset

Let `X` be an analytic space over `ℂ` whose local rings are domains (for example a normal analytic space), and `Y` a nowhere dense
closed analytic subset.

* `exists_open_disjoint_or`: if `X ∖ Y` is the union of two disjoint open sets, then every point of `X` has a neighbourhood that does
  not meet one of them.
* `isConnected_compl_of_isAnalyticSubset`: if `X` is connected, then `X ∖ Y` is connected.

SGA reduces to the case where `X` and `Y` are smooth. Here the proof uses that weakly holomorphic functions are meromorphic
(`LocalModelData.exists_quotient`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry

namespace SGA.SGA1.ExposeXII

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} (hX : IsAnalyticSpaceOver ℂ X s)

include hX in
/-- Local irreducibility: let `Y` be a nowhere dense analytic subset and `A`, `B` disjoint open sets with `X ∖ Y ⊆ A ∪ B`. A point
whose local ring is a domain has a neighbourhood that does not meet `A` or does not meet `B`. -/
theorem exists_open_disjoint_or {Y : Set X} (hY : IsAnalyticSubset Y) (hint : interior Y = ∅) (x : X)
    [IsDomain (X.presheaf.stalk x)] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : Yᶜ ⊆ A ∪ B) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ (Disjoint W A ∨ Disjoint W B) := by
  obtain ⟨W, hxW, k, a, ha⟩ := hY x
  obtain ⟨n, D, ι, d, c, hc, hιW, hι, rfl, -, hac⟩ := hX.exists_chart_sections hxW a
  have hdom : IsDomain (D.Fiber d) := isDomain_fiber ι d
  have hemb : IsOpenEmbedding ι.base := hι.base_open
  -- `Y` in the chart
  have hYc (z : D.zeroSet) : ι.base z ∈ Y ↔ ∀ i, c i z = 0 := by
    rw [ha _ (hιW z)]
    refine forall_congr' fun i ↦ ?_
    rw [isUnit_germ_iff ι z W (hιW z) (a i), hac i z, LocalModelData.evalFiber_classOf, not_not]
  -- one of the equations is not zero at `d`
  obtain ⟨i, hi⟩ : ∃ i, D.classOf d (c i) (hc i d (D.mem_U d)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₁ : ∀ᶠ z in 𝓝 d, ∀ i, c i (z : D.zeroSet) = 0 :=
      eventually_all.mpr fun i ↦ D.eventually_eq_zero_of_classOf d (hc i d (D.mem_U d)) (hcon i)
    have h₂ : ∀ᶠ y in 𝓝 (ι.base d), y ∈ Y := by
      rw [← hemb.map_nhds_eq d, eventually_map]
      exact h₁.mono fun z hz ↦ (hYc z).mpr hz
    have h₃ : ι.base d ∈ interior Y := mem_interior_iff_mem_nhds.mpr h₂
    rw [hint] at h₃
    exact h₃
  have hcov' : ∀ᶠ z in 𝓝 d, c i (z : D.zeroSet) ≠ 0 → z ∈ ι.base ⁻¹' A ∪ ι.base ⁻¹' B :=
    Eventually.of_forall fun z hz ↦ hcov fun hzY ↦ hz ((hYc z).mp hzY i)
  have hkey := D.eventually_notMem_or_of_disjoint d (hc i d (D.mem_U d)) hi
    (hA.preimage hemb.continuous) (hB.preimage hemb.continuous) (hAB.preimage _) hcov'
  have hfin (S : Set X) (hS : ∀ᶠ z in 𝓝 d, z ∉ ι.base ⁻¹' S) :
      ∃ W' : Set X, IsOpen W' ∧ ι.base d ∈ W' ∧ Disjoint W' S := by
    have h₁ : ∀ᶠ y in 𝓝 (ι.base d), y ∉ S := by
      rw [← hemb.map_nhds_eq d, eventually_map]
      exact hS
    obtain ⟨W', h, hW', hdW'⟩ := eventually_nhds_iff.mp h₁
    exact ⟨W', hW', hdW', Set.disjoint_left.mpr h⟩
  rcases hkey with h | h
  · obtain ⟨W', hW', hd, hdis⟩ := hfin A h
    exact ⟨W', hW', hd, Or.inl hdis⟩
  · obtain ⟨W', hW', hd, hdis⟩ := hfin B h
    exact ⟨W', hW', hd, Or.inr hdis⟩

include hX in
/-- XII.2.5: let `X` be a connected analytic space over `ℂ` and `Y` a nowhere dense closed analytic subset. If the local rings of `X`
are domains (for example, if `X` is normal), then `X ∖ Y` is connected.

Differences from SGA: SGA asks that `X` be normal; only domains are needed. `X` need not be Hausdorff. -/
theorem isConnected_compl_of_isAnalyticSubset [ConnectedSpace X] (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))
    {Y : Set X} (hY : IsAnalyticSubset Y) (hint : interior Y = ∅) : IsConnected Yᶜ := by
  have hdense : Dense Yᶜ := interior_eq_empty_iff_dense_compl.mp hint
  refine ⟨hdense.nonempty, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdis
  have hYo : IsOpen Yᶜ := hY.isClosed.isOpen_compl
  let A : Set X := Yᶜ ∩ u
  let B : Set X := Yᶜ ∩ v
  have hA : IsOpen A := hYo.inter hu
  have hB : IsOpen B := hYo.inter hv
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun y hy hy' ↦ by
    have : y ∈ Yᶜ ∩ (u ∩ v) := ⟨hy.1, hy.2, hy'.2⟩
    rw [hdis] at this
    exact this
  have hcov' : Yᶜ ⊆ A ∪ B := fun y hy ↦ (hcov hy).elim (fun h ↦ Or.inl ⟨hy, h⟩) fun h ↦ Or.inr ⟨hy, h⟩
  -- the points that are not near `A`, and the points that are not near `B`
  let SA : Set X := {x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Disjoint W A}
  let SB : Set X := {x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Disjoint W B}
  have hSA : IsOpen SA := isOpen_iff_forall_mem_open.mpr fun x ⟨W, hW, hx, h⟩ ↦ ⟨W, fun y hy ↦ ⟨W, hW, hy, h⟩, hW, hx⟩
  have hSB : IsOpen SB := isOpen_iff_forall_mem_open.mpr fun x ⟨W, hW, hx, h⟩ ↦ ⟨W, fun y hy ↦ ⟨W, hW, hy, h⟩, hW, hx⟩
  have hunion : (Set.univ : Set X) ⊆ SA ∪ SB := fun x _ ↦ by
    have := hdom x
    obtain ⟨W, hW, hx, h | h⟩ := exists_open_disjoint_or hX hY hint x hA hB hAB hcov'
    · exact Or.inl ⟨W, hW, hx, h⟩
    · exact Or.inr ⟨W, hW, hx, h⟩
  have hinter : Set.univ ∩ (SA ∩ SB) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨-, ⟨W, hW, hx, h⟩, ⟨W', hW', hx', h'⟩⟩
    obtain ⟨y, ⟨hyW, hyW'⟩, hyY⟩ := hdense.inter_open_nonempty (W ∩ W') (hW.inter hW') ⟨x, hx, hx'⟩
    rcases hcov' hyY with hy | hy
    · exact Set.disjoint_left.mp h hyW hy
    · exact Set.disjoint_left.mp h' hyW' hy
  have hpre : IsPreconnected (Set.univ : Set X) := isPreconnected_univ
  rw [isPreconnected_iff_subset_of_disjoint] at hpre
  have hmem (S : Set X) (hS : (Set.univ : Set X) ⊆ {x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Disjoint W S}) (y : X) : y ∉ S := fun hy ↦ by
    obtain ⟨W, -, hyW, h⟩ := hS (Set.mem_univ y)
    exact Set.disjoint_left.mp h hyW hy
  rcases hpre SA SB hSA hSB hunion hinter with h | h
  · exact Or.inr fun y hy ↦ ((hcov' hy).resolve_left (hmem A h y)).2
  · exact Or.inl fun y hy ↦ ((hcov' hy).resolve_right (hmem B h y)).2

end SGA.SGA1.ExposeXII
