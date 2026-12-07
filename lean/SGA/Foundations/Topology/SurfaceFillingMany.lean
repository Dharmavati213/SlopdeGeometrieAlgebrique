/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.PathConnectedHelpers
import SGA.Foundations.Topology.SurfaceEnds

/-!
# Filling in several punctures of a branched covering of the sphere

Let `p : Y → ℙ¹(ℂ)` be a branched covering of the sphere (`Complex.BranchedCoveringOfSphere`), `Y`
compact, Hausdorff and connected.

* `Complex.BranchedCoveringOfSphere.pathConnectedSpace_total`: `Y` minus the points over the branch
  locus is path-connected.
* `Complex.BranchedCoveringOfSphere.fill`: filling in a finite set `T` of these points kills exactly
  the loops around the points of `T` in the fundamental group.

## References

* [A. Hatcher, *Algebraic Topology*, §1.2][hatcher02]
-/

open Set Metric Topology OnePoint Filter

noncomputable section

/-- The Riemann sphere is locally path-connected. -/
instance OnePoint.instLocallyPathConnectedSpaceComplex : LocallyPathConnectedSpace (OnePoint ℂ) := by
  refine LocallyPathConnectedSpace.of_isOpen_cover fun x ↦ ?_
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨Complex.inftyNhd 1, Complex.isOpen_inftyNhd 1, Complex.infty_mem_inftyNhd 1, ?_⟩
    have : LocallyPathConnectedSpace (ball (0 : ℂ) (1 : ℝ)⁻¹) := isOpen_ball.locallyPathConnectedSpace
    exact (Complex.inftyChart 1 one_pos).symm.locallyPathConnectedSpace
  | coe w =>
    refine ⟨range ((↑) : ℂ → OnePoint ℂ), OnePoint.isOpen_range_coe, mem_range_self w, ?_⟩
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).locallyPathConnectedSpace

/-- A connected space stays connected when a point with a disc chart is removed. -/
theorem isPreconnected_compl_singleton_of_chart {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    [PreconnectedSpace Z] {q : Z} {W : Set Z} {r : ℝ} (hW : IsOpen W) (hqW : q ∈ W)
    (φ : W ≃ₜ ball (0 : ℂ) r) (hφ : (φ ⟨q, hqW⟩ : ℂ) = 0) : IsPreconnected ({q}ᶜ : Set Z) := by
  have hr : 0 < r := pos_of_mem_ball (φ ⟨q, hqW⟩).2
  -- the punctured chart domain is connected
  have h1 : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
    have h2 : ball (0 : ℂ) r \ {0} = Complex.exp '' {z | Complex.exp z ∈ ball (0 : ℂ) r} := by
      ext z
      constructor
      · rintro ⟨hz, hz0⟩
        exact ⟨Complex.log z, by rwa [mem_ofPred_eq, Complex.exp_log hz0], Complex.exp_log hz0⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, Complex.exp_ne_zero z⟩
    rw [h2]
    refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
    have h3 : {z | Complex.exp z ∈ ball (0 : ℂ) r} = Complex.re ⁻¹' Iio (Real.log r) := by
      ext z
      rw [mem_ofPred_eq, mem_ball_zero_iff, Complex.norm_exp, mem_preimage, mem_Iio,
        Real.lt_log_iff_exp_lt hr]
    rw [h3]
    exact ((convex_Iio (Real.log r)).linear_preimage Complex.reLm).isPreconnected
  have h2 : IsPreconnected (W \ {q}) := by
    have h3 : W \ {q} = (fun z : ball (0 : ℂ) r ↦ ((φ.symm z : W) : Z)) ''
        (Subtype.val ⁻¹' (ball (0 : ℂ) r \ {0})) := by
      ext z
      constructor
      · rintro ⟨hz, hzq⟩
        refine ⟨φ ⟨z, hz⟩, ⟨(φ ⟨z, hz⟩).2, fun h0 ↦ hzq ?_⟩, by simp⟩
        have : φ ⟨z, hz⟩ = φ ⟨q, hqW⟩ := Subtype.ext (h0.trans hφ.symm)
        exact congrArg Subtype.val (φ.injective this)
      · rintro ⟨w, ⟨-, hw0⟩, rfl⟩
        refine ⟨(φ.symm w).2, fun h0 ↦ hw0 ?_⟩
        have : φ.symm w = ⟨q, hqW⟩ := Subtype.ext h0
        rw [← φ.apply_symm_apply w, this]
        exact hφ
    rw [h3]
    refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp φ.symm.continuous).continuousOn
    exact h1.preimage_of_isOpenMap Subtype.val_injective isOpen_ball.isOpenMap_subtype_val
      (by rw [Subtype.range_coe]; exact sdiff_subset)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv huv0
  have hq : IsOpen ({q}ᶜ : Set Z) := isOpen_compl_singleton
  have hWq : W \ {q} ⊆ {q}ᶜ := fun z hz ↦ hz.2
  -- the side containing the punctured chart domain is everything
  have key : ∀ u v : Set Z, IsOpen u → IsOpen v → ({q}ᶜ : Set Z) ⊆ u ∪ v →
      ({q}ᶜ : Set Z) ∩ (u ∩ v) = ∅ → W \ {q} ⊆ u → ({q}ᶜ : Set Z) ⊆ u := by
    intro u v hu hv huv huv0 hWu
    have hpre : IsPreconnected (univ : Set Z) := isPreconnected_univ
    rw [isPreconnected_iff_subset_of_disjoint] at hpre
    have hc : (univ : Set Z) ⊆ ((u ∩ {q}ᶜ) ∪ W) ∪ (v ∩ {q}ᶜ) := by
      intro z _
      by_cases hz : z = q
      · exact Or.inl (Or.inr (hz ▸ hqW))
      · rcases huv hz with h | h
        · exact Or.inl (Or.inl ⟨h, hz⟩)
        · exact Or.inr ⟨h, hz⟩
    have hd : (univ : Set Z) ∩ (((u ∩ {q}ᶜ) ∪ W) ∩ (v ∩ {q}ᶜ)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro z ⟨-, h1 | h1, h2⟩
      · exact (huv0 ▸ ⟨h1.2, h1.1, h2.1⟩ : z ∈ (∅ : Set Z))
      · exact (huv0 ▸ ⟨h2.2, hWu ⟨h1, h2.2⟩, h2.1⟩ : z ∈ (∅ : Set Z))
    rcases hpre _ _ ((hu.inter hq).union hW) (hv.inter hq) hc hd with h | h
    · intro z hz
      rcases h (mem_univ z) with h | h
      · exact h.1
      · exact hWu ⟨h, hz⟩
    · exact absurd rfl (h (mem_univ q)).2
  rcases (isPreconnected_iff_subset_of_disjoint.mp h2) u v hu hv (hWq.trans huv)
    (by
      refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
      exact (huv0 ▸ ⟨hWq hz.1, hz.2⟩ : z ∈ (∅ : Set Z))) with h | h
  · exact Or.inl (key u v hu hv huv huv0 h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

namespace Complex.BranchedCoveringOfSphere

variable {Y : Type} [TopologicalSpace Y] {p : Y → OnePoint ℂ} (D : BranchedCoveringOfSphere Y p)

/-- A chart of an open subset `A` of `Y` at a point `q` over the branch locus, with the same
coordinate as the given chart near `q`. -/
theorem exists_chart_subtype {A : Set Y} (hA : IsOpen A) {q : Y} (hqB : q ∈ p ⁻¹' (↑D.B : Set _))
    (hqA : q ∈ A) :
    ∃ (W : Set A) (ε : ℝ) (φ : W ≃ₜ ball (0 : ℂ) ε) (hqW : (⟨q, hqA⟩ : A) ∈ W), 0 < ε ∧ IsOpen W ∧
      (φ ⟨⟨q, hqA⟩, hqW⟩ : ℂ) = 0 ∧
      ∀ y : A, D.coord q y ∈ ball (0 : ℂ) ε \ {0} → chartCoord φ y = D.coord q y := by
  have hr := D.r_pos q hqB
  let z₀ : ball (0 : ℂ) (D.r q) := ⟨0, mem_ball_self hr⟩
  have hz₀ : (D.φ q).symm z₀ = ⟨q, D.mem_W q hqB⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (D.φ_self q hqB).symm
  have hev : ∀ᶠ z in 𝓝 z₀, ((D.φ q).symm z : Y) ∈ A :=
    (continuous_subtype_val.comp (D.φ q).symm.continuous).continuousAt.eventually_mem
      (hA.mem_nhds (by
        change (((D.φ q).symm z₀ : D.W q) : Y) ∈ A
        rw [hz₀]
        exact hqA))
  obtain ⟨ε₁, hε₁, hεA⟩ := Metric.eventually_nhds_iff.mp hev
  set ε := min ε₁ (D.r q) with hεdef
  have hε : 0 < ε := lt_min hε₁ hr
  have hεr : ball (0 : ℂ) ε ⊆ ball (0 : ℂ) (D.r q) := ball_subset_ball (min_le_right _ _)
  have hmemA (z : ball (0 : ℂ) (D.r q)) (hz : (z : ℂ) ∈ ball (0 : ℂ) ε) :
      ((D.φ q).symm z : Y) ∈ A :=
    hεA (by
      change dist (z : ℂ) 0 < ε₁
      exact (mem_ball.mp hz).trans_le (min_le_left _ _))
  let W₀ : Set (D.W q) := {y | (D.φ q y : ℂ) ∈ ball (0 : ℂ) ε}
  have hW₀ : IsOpen W₀ := isOpen_ball.preimage (continuous_subtype_val.comp (D.φ q).continuous)
  let W : Set A := {y | ∃ hy : (y : Y) ∈ D.W q, (⟨y, hy⟩ : D.W q) ∈ W₀}
  have hWo : IsOpen W := by
    have h1 : IsOpen (Subtype.val '' W₀ : Set Y) :=
      (D.isOpen_W q hqB).isOpenMap_subtype_val _ hW₀
    have h2 : W = Subtype.val ⁻¹' (Subtype.val '' W₀ : Set Y) := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨⟨y, hy⟩, hy', rfl⟩
      · rintro ⟨y', hy', hyy⟩
        have hy : (y : Y) ∈ D.W q := hyy ▸ y'.2
        exact ⟨hy, by
          have : y' = ⟨y, hy⟩ := Subtype.ext hyy
          rwa [← this]⟩
    rw [h2]
    exact h1.preimage continuous_subtype_val
  have hWmem (y : W) : ((y : A) : Y) ∈ D.W q := y.2.choose
  have hWball (y : W) : (D.φ q ⟨(y : A), hWmem y⟩ : ℂ) ∈ ball (0 : ℂ) ε := y.2.choose_spec
  let φ : W ≃ₜ ball (0 : ℂ) ε :=
    { toFun := fun y ↦ ⟨D.φ q ⟨(y : A), hWmem y⟩, hWball y⟩
      invFun := fun z ↦ ⟨⟨(D.φ q).symm ⟨z, hεr z.2⟩, hmemA _ z.2⟩,
        ((D.φ q).symm ⟨z, hεr z.2⟩).2, by
          change (D.φ q ((D.φ q).symm ⟨z, hεr z.2⟩) : ℂ) ∈ ball (0 : ℂ) ε
          rw [Homeomorph.apply_symm_apply]
          exact z.2⟩
      left_inv := fun y ↦ Subtype.ext (Subtype.ext (by
        change (((D.φ q).symm (D.φ q ⟨(y : A), hWmem y⟩) : D.W q) : Y) = _
        rw [Homeomorph.symm_apply_apply]))
      right_inv := fun z ↦ Subtype.ext (by
        change (D.φ q ((D.φ q).symm ⟨z, hεr z.2⟩) : ℂ) = z
        rw [Homeomorph.apply_symm_apply])
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        ((D.φ q).continuous.comp (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _))) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp ((D.φ q).symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))) _) _ }
  have hqW : (⟨q, hqA⟩ : A) ∈ W := ⟨D.mem_W q hqB, by
    change (D.φ q ⟨q, D.mem_W q hqB⟩ : ℂ) ∈ ball (0 : ℂ) ε
    rw [D.φ_self q hqB]
    exact mem_ball_self hε⟩
  refine ⟨W, ε, φ, hqW, hε, hWo, D.φ_self q hqB, fun y hy ↦ ?_⟩
  have hyW : (y : Y) ∈ D.W q := by
    by_contra hcon
    exact hy.2 (by rw [coord, dite_eq_right hcon]; rfl)
  have hc : D.coord q y = D.φ q ⟨y, hyW⟩ := by rw [coord, dite_eq_left hyW]
  have hyW' : y ∈ W := ⟨hyW, by
    change (D.φ q ⟨y, hyW⟩ : ℂ) ∈ ball (0 : ℂ) ε
    rw [← hc]
    exact hy.1⟩
  rw [chartCoord_of_mem φ hyW', hc]
  rfl

variable [CompactSpace Y] [T2Space Y]

omit [CompactSpace Y] in
/-- `Y` minus finitely many points over the branch locus is connected. -/
theorem isPreconnected_compl [PreconnectedSpace Y] {T : Set Y} (hT : T.Finite)
    (hTB : T ⊆ p ⁻¹' (↑D.B : Set _)) : IsPreconnected Tᶜ := by
  induction T, hT using Set.Finite.induction_on with
  | empty => rw [compl_empty]; exact isPreconnected_univ
  | @insert q S hq hS ih =>
    have ih := ih ((subset_insert q S).trans hTB)
    have hA : IsOpen (Sᶜ : Set Y) := hS.isClosed.isOpen_compl
    have : PreconnectedSpace ↥(Sᶜ : Set Y) := Subtype.preconnectedSpace ih
    obtain ⟨W, ε, φ, hqW, hε, hW, hφ, -⟩ := D.exists_chart_subtype hA
      (hTB (mem_insert q S)) (show q ∈ (Sᶜ : Set Y) from hq)
    have h := (isPreconnected_compl_singleton_of_chart hW hqW φ hφ).image Subtype.val
      continuous_subtype_val.continuousOn
    convert h using 1
    ext y
    simp only [mem_compl_iff, mem_insert_iff, not_or, mem_image, mem_singleton_iff, Subtype.exists,
      Subtype.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨y, h2, h1, rfl⟩
    · rintro ⟨y', h2, h1, rfl⟩
      exact ⟨h1, h2⟩

omit [CompactSpace Y] in
/-- `Y` minus the points over the branch locus is path-connected. -/
theorem pathConnectedSpace_total [ConnectedSpace Y] [Nonempty D.Total] :
    PathConnectedSpace D.Total := by
  have h := D.isPreconnected_compl D.finite_preimage subset_rfl
  have : PreconnectedSpace D.Total := Subtype.preconnectedSpace h
  have : ConnectedSpace D.Total := ⟨inferInstance⟩
  have hU : IsOpen ((↑D.B : Set (OnePoint ℂ))ᶜ) := D.B.finite_toSet.isClosed.isOpen_compl
  have : LocallyPathConnectedSpace D.Base := hU.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace D.Total :=
    D.isCoveringMap_proj.isLocalHomeomorph.locallyPathConnectedSpace
  exact PathConnectedSpace.of_locallyPathConnectedSpace

omit [CompactSpace Y] in
/-- **Filling in several punctures.** Let `T` be a finite set of points over the branch locus, and
`A` the space `Y` minus the other points over the branch locus. Then `A` is path-connected, the
inclusion of `Y ∖ p⁻¹(B)` in `A` is onto on fundamental groups, and a homomorphism from
`π₁(Y ∖ p⁻¹(B))` that kills a loop around each point of `T` factors through `π₁(A)`. -/
theorem fill [PathConnectedSpace D.Total] (T : Set Y) (hT : T.Finite)
    (hTB : T ⊆ p ⁻¹' (↑D.B : Set _)) (A : Set Y)
    (hA : A = p ⁻¹' (↑D.B : Set (OnePoint ℂ))ᶜ ∪ T) (x : D.Total) :
    PathConnectedSpace A ∧ ∃ ι : C(D.Total, A), (∀ y, (ι y : Y) = y) ∧
      Function.Surjective (FundamentalGroup.map ι x) ∧
      ∀ (G : Type) [Group G] (f : FundamentalGroup D.Total x →* G),
        (∀ q ∈ T, ∃ c, D.IsLoopAround ((↑) : D.Total → Y) q c ∧ f c = 1) →
        ∃ f' : FundamentalGroup A (ι x) →* G, f'.comp (FundamentalGroup.map ι x) = f := by
  induction T, hT using Set.Finite.induction_on generalizing A with
  | empty =>
    rw [union_empty] at hA
    subst hA
    refine ⟨‹_›, ContinuousMap.id _, fun _ ↦ rfl, ?_, fun G _ f _ ↦ ⟨f, ?_⟩⟩
    · intro c
      induction c using Path.Homotopic.Quotient.ind with | mk γ => ?_
      exact ⟨Path.Homotopic.Quotient.mk γ, rfl⟩
    · ext c
      induction c using Path.Homotopic.Quotient.ind with | mk γ => ?_
      rfl
  | @insert q S hq hS ih =>
    have hqB : q ∈ p ⁻¹' (↑D.B : Set _) := hTB (mem_insert q S)
    set A₀ : Set Y := p ⁻¹' (↑D.B : Set (OnePoint ℂ))ᶜ ∪ S with hA₀
    obtain ⟨hpc, ι₀, hι₀, hsurj, hfac⟩ := ih ((subset_insert q S).trans hTB) A₀ rfl
    have hAo : IsOpen A := by
      have : A = (D.finite_preimage.toFinset \ (hS.insert q).toFinset : Set Y)ᶜ := by
        rw [hA]
        ext y
        rw [mem_union, mem_preimage, mem_compl_iff, mem_compl_iff, Set.mem_sdiff,
          Set.Finite.coe_toFinset, Set.Finite.coe_toFinset, mem_preimage, not_and_not_right]
        exact ⟨fun h hB ↦ h.resolve_left (fun h' ↦ h' hB), fun h ↦ by
          by_cases hB : p y ∈ (↑D.B : Set (OnePoint ℂ))
          · exact Or.inr (h hB)
          · exact Or.inl hB⟩
      rw [this]
      exact (D.finite_preimage.toFinset.finite_toSet.sdiff).isClosed.isOpen_compl
    have hqA : q ∈ A := by rw [hA]; exact Or.inr (mem_insert q S)
    have hA₀A : A₀ ⊆ A := by
      rw [hA]
      exact union_subset_union_right _ (subset_insert q S)
    have hqA₀ : q ∉ A₀ := by
      rintro (h | h)
      · exact h hqB
      · exact hq h
    obtain ⟨W, ε, φ, hqW, hε, hW, hφ, hcoord⟩ := D.exists_chart_subtype hAo hqB hqA
    let ι₁ : C(A₀, A) := ⟨inclusion hA₀A, continuous_inclusion hA₀A⟩
    have hι₁ : IsEmbedding ι₁ := IsEmbedding.inclusion hA₀A
    have hι₁r : range ι₁ = {(⟨q, hqA⟩ : A)}ᶜ := by
      change range (inclusion hA₀A) = _
      rw [range_inclusion]
      ext y
      rw [mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro h rfl
        exact hqA₀ h
      · intro h
        have hy : (y : Y) ∈ p ⁻¹' (↑D.B : Set (OnePoint ℂ))ᶜ ∪ insert q S := hA ▸ y.2
        rcases hy with hy | hy
        · exact Or.inl hy
        · rcases hy with hy | hy
          · exact absurd (Subtype.ext hy) h
          · exact Or.inr hy
    have hpc' : PathConnectedSpace A :=
      FundamentalGroup.pathConnectedSpace_of_range_eq_compl_singleton ι₁ hι₁r hqW φ hφ
    refine ⟨hpc', ι₁.comp ι₀, fun y ↦ hι₀ y, ?_, fun G _ f hf ↦ ?_⟩
    · have h1 := FundamentalGroup.surjective_map_of_range_eq_compl_singleton hι₁ hι₁r hW hqW φ hφ
        (ι₀ x)
      have h2 := h1.comp hsurj
      intro c
      obtain ⟨c', hc'⟩ := h2 c
      refine ⟨c', hc'.symm ▸ ?_⟩
      induction c' using Path.Homotopic.Quotient.ind with | mk γ => ?_
      rfl
    · obtain ⟨f₁, hf₁⟩ := hfac G f fun q' hq' ↦ hf q' (mem_insert_of_mem q hq')
      obtain ⟨c, hc, hfc⟩ := hf q (mem_insert q S)
      have hcA : FundamentalGroup.IsLoopAround (fun y : A₀ ↦ chartCoord φ (ι₁ y)) 0
          (FundamentalGroup.map ι₀ x c) := by
        have h1 : FundamentalGroup.IsLoopAround (fun y : A₀ ↦ D.coord q y) 0
            (FundamentalGroup.map ι₀ x c) := hc.map ι₀ fun y ↦ by rw [hι₀]
        exact h1.congr hε fun y hy ↦ hcoord (ι₁ y) hy
      obtain ⟨f₂, hf₂, -⟩ := FundamentalGroup.existsUnique_hom_of_range_eq_compl_singleton hι₁ hι₁r
        hW hqW φ hφ (ι₀ x) hcA f₁ (by rw [← MonoidHom.comp_apply, hf₁, hfc])
      refine ⟨f₂, ?_⟩
      ext c'
      have h1 := DFunLike.congr_fun hf₂ (FundamentalGroup.map ι₀ x c')
      have h2 := DFunLike.congr_fun hf₁ c'
      refine Eq.trans ?_ (h1.trans h2)
      induction c' using Path.Homotopic.Quotient.ind with | mk γ => ?_
      rfl

end Complex.BranchedCoveringOfSphere
