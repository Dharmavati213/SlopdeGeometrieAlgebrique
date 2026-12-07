/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.FibrewiseDenseOpen

/-!
# SGA 4, Exposé XVI, 3.2.1: open and closed sets

In the situation of 3.2 (`p : X → S` smooth, `j : U → X` a quasi-compact open immersion whose fibres
are dense in those of `X`), every open and closed subset of `U` is the trace of exactly one open and
closed subset of `X` (`existsUnique_isClopen_preimage`). By 3.2.2 this is what is needed for 3.2.1:
étale coverings of `X` are determined by their restriction to `U`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1.ExposeXIII

variable {X S U : Scheme.{u}} (p : X ⟶ S) [Smooth p] (j : U ⟶ X) [IsOpenImmersion j]
  [QuasiCompact j]

/-- The part `U₁` over `U` of the strict localization `X₁` is connected. -/
theorem connectedSpace_pullback_strictLocalization {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) :
    ConnectedSpace ↥(pullback ξ.fromSpecStrictLocalization j) := by
  let q := pullback.fst ξ.fromSpecStrictLocalization j ≫ p.strictLocalizationMap ξ
  have hconn : GeometricallyConnected q := geometricallyConnected_fst_strictLocalizationMap ξ p j hU
  have hflat : Flat (p.strictLocalizationMap ξ) :=
    flat_strictLocalizationMap_of_smooth_opens (W := ⊤) ξ p trivial
  have hq : Flat q := inferInstance
  have hqc : QuasiCompact q := inferInstance
  have hs : Surjective q := inferInstance
  have hquot : Topology.IsQuotientMap q := Flat.isQuotientMap_of_surjective q
  have hfib : ∀ s, _root_.IsConnected (q ⁻¹' {s}) := fun s => q.isConnected_preimage_singleton s
  have hne : Nonempty ↥(pullback ξ.fromSpecStrictLocalization j) :=
    (hs.surj (closedPoint _)).nonempty
  obtain ⟨x⟩ := hne
  have h := hquot.preimage_connectedComponent hfib x
  have hlocal : PreconnectedSpace ↥(Spec (ξ ≫ p).strictLocalization) := by
    rw [preconnectedSpace_iff_clopen]
    intro C hC
    by_cases hc : closedPoint (ξ ≫ p).strictLocalization ∈ C
    · exact Or.inr (Set.eq_univ_of_forall fun y =>
        (IsLocalRing.specializes_closedPoint y).mem_open hC.isOpen hc)
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun y hy => ?_)
      exact (IsLocalRing.specializes_closedPoint y).mem_open hC.compl.isOpen hc hy
  have huniv : connectedComponent (q x) = Set.univ := PreconnectedSpace.connectedComponent_eq_univ _
  rw [huniv, Set.preimage_univ] at h
  exact connectedSpace_iff_univ.2 (h ▸ isConnected_connectedComponent)

/-- The closures of the two parts of an open and closed decomposition of `U` do not meet. -/
theorem disjoint_closure_image (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) {A : Set U}
    (hA : IsClopen A) : closure (j '' A) ∩ closure (j '' Aᶜ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨h1, h2⟩
  let ξ := X.fromSpecAlgClosure z
  have hz : ξ.fromSpecStrictLocalization (closedPoint _) = z := by
    rw [ξ.fromSpecStrictLocalization_closedPoint]
    exact X.fromSpecAlgClosure_apply z
  have hconn := connectedSpace_pullback_strictLocalization p j ξ hU
  -- each point of the closure gives a point of `U₁`
  have key : ∀ C : Set U, IsClopen C → z ∈ closure (j '' C) →
      ∃ w : ↥(pullback ξ.fromSpecStrictLocalization j), pullback.snd ξ.fromSpecStrictLocalization j w ∈ C := by
    intro C hC hzC
    let V : U.Opens := ⟨C, hC.isOpen⟩
    have := quasiCompact_ι_of_isClosed V hC.isClosed
    have hr : j '' C = Set.range (fun x => (V.ι ≫ j).base x) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
    rw [hr] at hzC
    obtain ⟨x, hx⟩ := exists_specializes_of_mem_closure_range (V.ι ≫ j) hzC
    have hx' : j x.1 ⤳ ξ.fromSpecStrictLocalization (closedPoint _) := hz.symm ▸ hx
    obtain ⟨y, -, hy⟩ := Flat.generalizingMap ξ.fromSpecStrictLocalization hx'
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback y x.1 hy
    exact ⟨w, hw ▸ x.2⟩
  obtain ⟨w₁, hw₁⟩ := key A hA h1
  obtain ⟨w₂, hw₂⟩ := key Aᶜ hA.compl h2
  have hcl : IsClopen ((pullback.snd ξ.fromSpecStrictLocalization j) ⁻¹' A) :=
    hA.preimage (pullback.snd ξ.fromSpecStrictLocalization j).continuous
  rcases isClopen_iff.1 hcl with h | h
  · exact (h ▸ hw₁ : w₁ ∈ (∅ : Set _))
  · exact hw₂ (h.symm ▸ Set.mem_univ w₂ : w₂ ∈ (pullback.snd ξ.fromSpecStrictLocalization j) ⁻¹' A)

omit [Smooth p] [IsOpenImmersion j] [QuasiCompact j] in
/-- The image of `U` is dense in `X`. -/
theorem denseRange_of_dense_fibres (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) :
    DenseRange j := by
  intro x
  let s := p x
  obtain ⟨y, hy⟩ : x ∈ Set.range (p.fiberι s) := by rw [p.range_fiberι]; rfl
  have h : y ∈ closure (p.fiberι s ⁻¹' Set.range j) := hU s y
  rw [← hy]
  exact closure_mono (Set.image_preimage_subset _ _)
    ((image_closure_subset_closure_image (p.fiberι s).continuous) ⟨y, h, rfl⟩)

/-- The statement about open and closed sets in XVI.3.2.1 (through 3.2.2): every open and closed
subset of `U` is the trace of exactly one open and closed subset of `X`. -/
theorem existsUnique_isClopen_preimage (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) {A : Set U}
    (hA : IsClopen A) : ∃! C : Set X, IsClopen C ∧ j ⁻¹' C = A := by
  have hd := denseRange_of_dense_fibres p j hU
  have hunion : closure (j '' A) ∪ closure (j '' Aᶜ) = Set.univ := by
    rw [← closure_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]
    exact hd.closure_range
  have hdisj := disjoint_closure_image p j hU hA
  have hcompl : closure (j '' A) = (closure (j '' Aᶜ))ᶜ := by
    refine Set.Subset.antisymm (fun z hz hz' => ?_) fun z hz => ?_
    · exact (hdisj ▸ (⟨hz, hz'⟩ : z ∈ closure (j '' A) ∩ closure (j '' Aᶜ)) : z ∈ (∅ : Set X))
    · exact ((hunion ▸ Set.mem_univ z :
        z ∈ closure (j '' A) ∪ closure (j '' Aᶜ))).resolve_right hz
  refine ⟨closure (j '' A), ⟨⟨isClosed_closure, ?_⟩, ?_⟩, ?_⟩
  · rw [hcompl]
    exact isClosed_closure.isOpen_compl
  · ext u
    constructor
    · intro hu
      by_contra hn
      have : j u ∈ closure (j '' A) ∩ closure (j '' Aᶜ) :=
        ⟨hu, subset_closure ⟨u, hn, rfl⟩⟩
      rw [hdisj] at this
      exact this
    · exact fun hu => subset_closure ⟨u, hu, rfl⟩
  · rintro C ⟨hC, rfl⟩
    refine Set.Subset.antisymm ?_ ?_
    · rw [Set.image_preimage_eq_inter_range]
      exact fun x hx => hC.isOpen.inter_closure ⟨hx, hd x⟩
    · exact hC.isClosed.closure_subset_iff.2 (Set.image_preimage_subset _ _)

end SGA.SGA4.ExposeXVI
