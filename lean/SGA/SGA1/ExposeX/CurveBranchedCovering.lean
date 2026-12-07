/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceBranchedCovering
import SGA.Foundations.Topology.SurfaceChartInsert
import SGA.Foundations.Topology.PuncturedDiscConnected
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopTopology

/-!
# Charts of a branched covering of the sphere

Let `Y` be a compact Hausdorff space, locally connected, and `p : Y → ℙ¹(ℂ)` a continuous map that is
a covering with fibres of `d` points outside a finite set `B`. If the points over `B` have connected
punctured neighbourhoods, `p` is a branched covering of the sphere
(`Complex.BranchedCoveringOfSphere`): in suitable coordinates it is `w ↦ w ^ e` near each point over
`B` (`exists_branchedCoveringOfSphere`).

This is the topology behind X.2.6 and X.3.10: for a smooth curve `X` over `ℂ` and a finite morphism
`X → ℙ¹`, the map `X(ℂ) → ℙ¹(ℂ)` is such a map.

## References

* [O. Forster, *Lectures on Riemann Surfaces*, §5 (Theorem 5.10)][forster1981]
-/

open Set Metric Topology OnePoint Filter Complex

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXII ExposeXIII.LoopTopology

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
  {p : Y → OnePoint ℂ}

/-- A chart at a point `q` over `t ∈ B` in which `p` is `w ↦ w ^ e`. -/
theorem exists_chart_pow (hp : Continuous p) (B : Finset (OnePoint ℂ))
    (hcov : IsCoveringMap (((↑B : Set (OnePoint ℂ))ᶜ).restrictPreimage p))
    (hfin : ∀ z, (p ⁻¹' {z}).Finite) {q : Y} (hqB : p q ∈ B)
    (hP : ∀ y, p y = p q → HasConnectedPuncturedNhds y) :
    ∃ (W : Set Y) (r : ℝ) (e : ℕ) (φ : W ≃ₜ ball (0 : ℂ) r) (hqW : q ∈ W), IsOpen W ∧ 0 < r ∧
      0 < e ∧ (φ ⟨q, hqW⟩ : ℂ) = 0 ∧ ∀ y : W, sphereCoord (p q) (p y) = (φ y : ℂ) ^ e := by
  set t := p q with ht
  have hclosed : IsClosedMap p := hp.isClosedMap
  obtain ⟨M, hM, hend⟩ := exists_mem_nhds_forall_connectedComponentIn hp hclosed hfin (a := t)
    fun y hy ↦ hP y hy
  -- a small disc at `t`
  have hBt : IsOpen ((↑B : Set (OnePoint ℂ)) \ {t})ᶜ :=
    (B.finite_toSet.sdiff).isClosed.isOpen_compl
  have hnhds : M ∩ ((↑B : Set (OnePoint ℂ)) \ {t})ᶜ ∈ 𝓝 t :=
    inter_mem hM (hBt.mem_nhds fun h ↦ h.2 rfl)
  have hcont : Tendsto (sphereCoordInv t) (𝓝 0) (𝓝 t) := by
    have := (continuous_sphereCoordInv t).tendsto 0
    rwa [sphereCoordInv_zero] at this
  obtain ⟨R, hR, hRM⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_mem hnhds)
  have hRM' (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) :
      sphereCoordInv t w ∈ M ∩ ((↑B : Set (OnePoint ℂ)) \ {t})ᶜ := hRM hw
  set S : Set (OnePoint ℂ) := sphereDisc t R \ {t} with hS
  have hSimg : S = sphereCoordInv t '' (ball (0 : ℂ) R \ {0}) := by
    rw [hS, sphereDisc, image_sdiff (sphereCoordInv_injective t), image_singleton,
      sphereCoordInv_zero]
  have hinsert : insert t S = sphereDisc t R := by
    rw [hS, insert_sdiff_singleton, insert_eq_of_mem (mem_sphereDisc_self hR)]
  have hSM : S ⊆ M := by
    rintro _ ⟨⟨w, hw, rfl⟩, -⟩
    exact (hRM' w hw).1
  have htS : t ∉ S := fun h ↦ h.2 rfl
  have hSB : S ⊆ (↑B : Set (OnePoint ℂ))ᶜ := by
    rintro z ⟨⟨w, hw, rfl⟩, hz⟩ hB
    exact (hRM' w hw).2 ⟨hB, hz⟩
  have hSo : IsOpen S := (isOpen_sphereDisc t R).sdiff isClosed_singleton
  have hballc : IsPreconnected (ball (0 : ℂ) R \ {0}) := by
    have h1 : ball (0 : ℂ) R \ {0} = Complex.exp '' (Complex.exp ⁻¹' (ball (0 : ℂ) R \ {0})) := by
      rw [image_preimage_eq_inter_range, Complex.range_exp]
      ext z
      simp
    rw [h1]
    have h2 := (isSimplyConnected_exp_preimage_ball_diff_zero hR)
    have : SimplyConnectedSpace ↥(Complex.exp ⁻¹' (ball (0 : ℂ) R \ {0})) := h2.simplyConnectedSpace
    exact (isPreconnected_iff_preconnectedSpace.mpr inferInstance).image _
      Complex.continuous_exp.continuousOn
  have hSc : IsPreconnected S := by
    rw [hSimg]
    exact hballc.image _ (continuous_sphereCoordInv t).continuousOn
  have hcovS : IsCoveringMap (S.restrictPreimage p) := by
    have hBo : IsOpen ((↑B : Set (OnePoint ℂ))ᶜ) := B.finite_toSet.isClosed.isOpen_compl
    exact ((IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hBo (hBo.preimage hp) hcov).mono
      hSB).isCoveringMap_restrictPreimage
  -- a connected punctured neighbourhood of `q` over the disc
  have hdisc : p ⁻¹' sphereDisc t R ∈ 𝓝 q :=
    ((isOpen_sphereDisc t R).preimage hp).mem_nhds (mem_sphereDisc_self hR)
  have hother : (p ⁻¹' {t} \ {q})ᶜ ∈ 𝓝 q :=
    (((hfin t).sdiff).isClosed.isOpen_compl).mem_nhds fun h ↦ h.2 rfl
  obtain ⟨N, hNW, hNo, hqN, hNc, hNne⟩ := hP q rfl _ (inter_mem hdisc hother)
  have hNS : N \ {q} ⊆ p ⁻¹' S := by
    rintro y ⟨hyN, hyq⟩
    refine ⟨(hNW hyN).1, fun h ↦ ?_⟩
    exact (hNW hyN).2 ⟨h, hyq⟩
  obtain ⟨e₀, he₀⟩ := hNne
  set K := connectedComponentIn (p ⁻¹' S) e₀ with hK
  have hKS : K ⊆ p ⁻¹' S := connectedComponentIn_subset _ _
  have hKo : IsOpen K := (hSo.preimage hp).connectedComponentIn
  have hNK : N \ {q} ⊆ K := hNc.subset_connectedComponentIn he₀ hNS
  have hqK : q ∉ K := fun h ↦ (hKS h).2 rfl
  have hWo : IsOpen (insert q K) := by
    have : insert q K = K ∪ N := by
      ext y
      constructor
      · rintro (rfl | hy)
        · exact Or.inr hqN
        · exact Or.inl hy
      · rintro (hy | hy)
        · exact Or.inr hy
        · by_cases hyq : y = q
          · exact Or.inl hyq
          · exact Or.inr (hNK ⟨hy, hyq⟩)
    rw [this]
    exact hKo.union hNo
  -- `q` is the only point over `t` in the closure of `K`
  have hqcl : q ∈ closure K := by
    rw [mem_closure_iff_nhds]
    intro G hG
    have := (hP q rfl).neBot
    obtain ⟨y, hy, hyq⟩ := (nhdsWithin_neBot.mp this) (inter_mem hG (hNo.mem_nhds hqN))
    exact ⟨y, hy.1, hNK ⟨hy.2, hyq⟩⟩
  obtain ⟨y₀, hy₀, -, huniq, -⟩ := hend S hSM htS (by
    rw [hinsert]
    exact (isOpen_sphereDisc t R).mem_nhds (mem_sphereDisc_self hR)) hSo hSc hcovS e₀ (hNS he₀)
  have hclos (y : Y) (hy : p y = t) (hyK : y ∈ closure K) : y = q :=
    (huniq y hy hyK).trans (huniq q rfl hqcl).symm
  -- `K` is a connected covering of the punctured disc
  have hmemK (y : K) : sphereCoord t (p y) ∈ ball (0 : ℂ) R \ {0} := by
    have h1 := sphereCoord_mem_ball (hKS y.2).1
    refine ⟨h1.1, fun h0 ↦ (hKS y.2).2 ?_⟩
    rw [mem_singleton_iff, ← h1.2, mem_singleton_iff.mp h0, sphereCoordInv_zero]
  let pK : K → ↥(ball (0 : ℂ) R \ {0}) := fun y ↦ ⟨sphereCoord t (p y), hmemK y⟩
  have hcontK : Continuous pK :=
    Continuous.subtype_mk ((continuousOn_sphereCoord t R).comp_continuous
      (hp.comp continuous_subtype_val) fun y ↦ (hKS y.2).1) _
  have hcovK : IsCoveringMap pK := by
    -- the disc without its centre, in the sphere and in `ℂ`
    have hS1 (z : ↥S) : sphereCoord t z ∈ ball (0 : ℂ) R \ {0} := by
      have h1 := sphereCoord_mem_ball z.2.1
      refine ⟨h1.1, fun h0 ↦ z.2.2 ?_⟩
      rw [mem_singleton_iff, ← h1.2, mem_singleton_iff.mp h0, sphereCoordInv_zero]
    have hS2 (w : ↥(ball (0 : ℂ) R \ {0})) : sphereCoordInv t w ∈ S := by
      rw [hSimg]
      exact mem_image_of_mem _ w.2
    have hS3 : Continuous fun z : ↥S ↦ sphereCoord t z :=
      (continuousOn_sphereCoord t R).comp_continuous continuous_subtype_val fun z ↦ z.2.1
    have hS4 : Continuous fun w : ↥(ball (0 : ℂ) R \ {0}) ↦ sphereCoordInv t w :=
      (continuous_sphereCoordInv t).comp continuous_subtype_val
    let H : ↥S ≃ₜ ↥(ball (0 : ℂ) R \ {0}) :=
      { toFun := fun z ↦ ⟨sphereCoord t z, hS1 z⟩
        invFun := fun w ↦ ⟨sphereCoordInv t w, hS2 w⟩
        left_inv := fun z ↦ Subtype.ext (sphereCoord_mem_ball z.2.1).2
        right_inv := fun w ↦ Subtype.ext (sphereCoord_sphereCoordInv t w)
        continuous_toFun := hS3.subtype_mk hS1
        continuous_invFun := hS4.subtype_mk hS2 }
    have : LocallyConnectedSpace ↥(p ⁻¹' S) := (hSo.preimage hp).locallyConnectedSpace
    have hclopen : IsClopen (connectedComponent (⟨e₀, hNS he₀⟩ : p ⁻¹' S)) := isClopen_connectedComponent
    have hfinS : ∀ z, (S.restrictPreimage p ⁻¹' {z}).Finite := fun z ↦ by
      refine ((hfin z).preimage Subtype.val_injective.injOn).subset fun y hy ↦ ?_
      exact congrArg Subtype.val hy
    have h1 := hcovS.comp_subtypeVal_of_isClopen hfinS hclopen
    -- the component as a subset of `Y`
    have hKimg : K = Subtype.val '' connectedComponent (⟨e₀, hNS he₀⟩ : p ⁻¹' S) :=
      connectedComponentIn_eq_image (hNS he₀)
    have hKmem (y : K) : (⟨y, hKS y.2⟩ : p ⁻¹' S) ∈
        connectedComponent (⟨e₀, hNS he₀⟩ : p ⁻¹' S) := by
      have h2 : (y : Y) ∈ Subtype.val '' connectedComponent (⟨e₀, hNS he₀⟩ : p ⁻¹' S) :=
        hKimg ▸ y.2
      obtain ⟨y', hy', hyy⟩ := h2
      have : y' = ⟨y, hKS y.2⟩ := Subtype.ext hyy
      rwa [← this]
    let J : K ≃ₜ connectedComponent (⟨e₀, hNS he₀⟩ : p ⁻¹' S) :=
      { toFun := fun y ↦ ⟨⟨y, hKS y.2⟩, hKmem y⟩
        invFun := fun y ↦ ⟨y, hKimg ▸ mem_image_of_mem _ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _ }
    exact (h1.comp_homeomorph J).homeomorph_comp H
  have hfinK : ∀ b, (pK ⁻¹' {b}).Finite := fun b ↦ by
    refine ((hfin (sphereCoordInv t b)).preimage Subtype.val_injective.injOn).subset fun y hy ↦ ?_
    have h1 : sphereCoord t (p y) = b := congrArg Subtype.val hy
    rw [mem_preimage, mem_preimage, mem_singleton_iff, ← h1]
    exact (sphereCoord_mem_ball (hKS y.2).1).2.symm
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr (hNS he₀))
  obtain ⟨n, hn, φ₀, hφ₀⟩ := exists_homeomorph_powRestrict_of_connectedSpace
    (isOpen_ball.sdiff isClosed_singleton) (fun h ↦ h.2 rfl)
    (isSimplyConnected_exp_preimage_ball_diff_zero hR) hcovK hfinK
  have hφ₀' (y : K) : (φ₀ y : ℂ) ^ n = sphereCoord t (p y) := congrArg Subtype.val (hφ₀ y)
  -- the punctured disc of the chart
  set ρ : ℝ := R ^ ((n : ℝ)⁻¹) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hR _
  have hρn : ρ ^ n = R := Real.rpow_inv_natCast_pow hR.le hn
  have hpow (w : ℂ) : w ^ n ∈ ball (0 : ℂ) R \ {0} ↔ w ∈ ball (0 : ℂ) ρ \ {0} := by
    rw [Set.mem_sdiff, Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, norm_pow, ← hρn,
      pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le hn, mem_singleton_iff, mem_singleton_iff,
      pow_eq_zero_iff hn]
  let φ : K ≃ₜ PuncturedBall ρ := φ₀.trans (Homeomorph.setCongr (Set.ext hpow))
  have hφ (y : K) : (φ y : ℂ) ^ n = sphereCoord t (p y) := hφ₀' y
  have hcoordq : ContinuousAt (fun y ↦ sphereCoord t (p y)) q :=
    ((continuousOn_sphereCoord t R).continuousAt ((isOpen_sphereDisc t R).mem_nhds
      (mem_sphereDisc_self hR))).comp hp.continuousAt
  have hnear : ∀ ε > 0, ∃ G ∈ 𝓝 q, ∀ y : K, (y : Y) ∈ G → ‖(φ y : ℂ)‖ < ε := by
    intro ε hε
    refine ⟨_, hcoordq.preimage_mem_nhds (ball_mem_nhds _ (pow_pos hε n)), fun y hy ↦ ?_⟩
    have h1 : sphereCoord t (p y) ∈ ball (sphereCoord t (p q)) (ε ^ n) := hy
    rw [← ht, sphereCoord_self, mem_ball_zero_iff, ← hφ, norm_pow] at h1
    exact lt_of_pow_lt_pow_left₀ n hε.le h1
  have hsmall : ∀ G ∈ 𝓝 q, ∃ ε > 0, ∀ y : K, ‖(φ y : ℂ)‖ < ε → (y : Y) ∈ G := by
    intro G hG
    -- points of `K` over a small disc are near `q`
    obtain ⟨G', hG'G, hG'o, hqG'⟩ := mem_nhds_iff.mp hG
    have hF : IsClosed (p '' (closure K \ G')) :=
      hclosed _ (isClosed_closure.sdiff hG'o)
    have htF : t ∉ p '' (closure K \ G') := by
      rintro ⟨y, ⟨hyK, hyG⟩, hyt⟩
      exact hyG (hclos y hyt hyK ▸ hqG')
    obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually_mem (hF.isOpen_compl.mem_nhds htF))
    refine ⟨min 1 δ, lt_min one_pos hδ, fun y hy ↦ ?_⟩
    by_contra hyG
    have hy1 : ‖(φ y : ℂ)‖ < 1 := hy.trans_le (min_le_left _ _)
    have hyδ : ‖(φ y : ℂ)‖ < δ := hy.trans_le (min_le_right _ _)
    have h2 : ‖sphereCoord t (p y)‖ < δ := by
      rw [← hφ, norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) hy1.le hn).trans_lt hyδ
    have h3 : sphereCoordInv t (sphereCoord t (p y)) ∈ (p '' (closure K \ G'))ᶜ :=
      hδF (by rwa [dist_zero_right])
    rw [(sphereCoord_mem_ball (hKS y.2).1).2] at h3
    exact h3 ⟨y, ⟨subset_closure y.2, fun h ↦ hyG (hG'G h)⟩, rfl⟩
  obtain ⟨ψ, hψq, hψ⟩ := exists_homeomorph_insert hqK hρ φ hnear hsmall
  refine ⟨insert q K, ρ, n, ψ, mem_insert q K, hWo, hρ, Nat.pos_of_ne_zero hn, hψq, fun y ↦ ?_⟩
  obtain ⟨y, rfl | hy⟩ := y
  · rw [hψq, zero_pow hn]
    exact sphereCoord_self _
  · rw [hψ ⟨y, hy⟩, hφ]

/-- **A covering of the sphere minus points, with connected punctured neighbourhoods at the missing
points, is a branched covering of the sphere.** -/
theorem exists_branchedCoveringOfSphere (hp : Continuous p) (B : Finset (OnePoint ℂ)) (d : ℕ)
    (hcov : IsCoveringMap fun y : p ⁻¹' (↑B : Set (OnePoint ℂ))ᶜ ↦
      (⟨p y, y.2⟩ : ((↑B : Set (OnePoint ℂ))ᶜ : Set (OnePoint ℂ))))
    (hcard : ∀ z ∉ B, (p ⁻¹' {z}).ncard = d) (hfin : ∀ z, (p ⁻¹' {z}).Finite)
    (hP : ∀ y, p y ∈ B → HasConnectedPuncturedNhds y) :
    ∃ D : BranchedCoveringOfSphere Y p, D.B = B ∧ D.d = d := by
  classical
  have key (q : Y) : ∃ (W : Set Y) (r : ℝ) (e : ℕ) (φ : W ≃ₜ ball (0 : ℂ) r), p q ∈ B →
      ∃ hqW : q ∈ W, IsOpen W ∧ 0 < r ∧ 0 < e ∧ (φ ⟨q, hqW⟩ : ℂ) = 0 ∧
        ∀ y : W, sphereCoord (p q) (p y) = (φ y : ℂ) ^ e := by
    by_cases hq : p q ∈ B
    · obtain ⟨W, r, e, φ, hqW, h1, h2, h3, h4, h5⟩ := exists_chart_pow hp B hcov hfin hq
        fun y hy ↦ hP y (hy ▸ hq)
      exact ⟨W, r, e, φ, fun _ ↦ ⟨hqW, h1, h2, h3, h4, h5⟩⟩
    · have h0 : IsEmpty (ball (0 : ℂ) (0 : ℝ)) := by
        rw [ball_zero]
        infer_instance
      exact ⟨∅, 0, 1, Homeomorph.empty, fun h ↦ absurd h hq⟩
  choose W r e φ h using key
  let D : BranchedCoveringOfSphere Y p :=
    { B := B
      d := d
      continuous := hp
      isCoveringMap := hcov
      card_fibre := hcard
      finite_fibre := hfin
      W := W
      r := r
      e := e
      φ := φ
      isOpen_W := fun q hq ↦ (h q hq).choose_spec.1
      mem_W := fun q hq ↦ (h q hq).choose
      r_pos := fun q hq ↦ (h q hq).choose_spec.2.1
      e_pos := fun q hq ↦ (h q hq).choose_spec.2.2.1
      φ_self := fun q hq ↦ (h q hq).choose_spec.2.2.2.1
      sphereCoord_eq := fun q hq ↦ (h q hq).choose_spec.2.2.2.2 }
  exact ⟨D, rfl, rfl⟩

end SGA.SGA1.ExposeX
