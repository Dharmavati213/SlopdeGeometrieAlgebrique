/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GrauertRemmertCodimTwo
import SGA.SGA1.ExposeXII.LocalParameters
import SGA.SGA1.ExposeXII.LocalParametrizationGerm

/-!
# Local parametrization of analytic spaces

Near a point whose local ring is a domain, an analytic space has a finite map to a ball in `ℂᵈ`, which is étale off the zeros of a holomorphic
function `δ` (`exists_parametrization_model`, `nonempty_localParametrization`). In particular `LocalParametrizationStatement` is true
(`localParametrizationStatement`). Reference: Grauert–Remmert, *Coherent analytic sheaves*, 3.3 and 3.4.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData

namespace SGA.SGA1.ExposeXII

open LocallyRingedSpace IsolatedPoint FiniteMapSheets

/-- The inclusion of a smaller open part of a local model in a larger one. -/
def inclusionLE {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) {O₁ O₂ : Set (Fin n → ℂ)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (h : O₂ ⊆ O₁) :
    AnalyticMap (D.restrictU O₂ hO₂) (D.restrictU O₁ hO₁) where
  toFun := id
  analyticAt _ _ := analyticAt_id
  mapsTo _ hy := ⟨hy.1.1, h hy.1.2⟩
  mem_ideal y i := by
    rw [stalkPullback_germOf]
    exact Ideal.subset_span ⟨i, rfl⟩

lemma inclusionLE_comp {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) {O₁ O₂ : Set (Fin n → ℂ)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (h : O₂ ⊆ O₁) :
    (inclusionLE D hO₁ hO₂ h).toHom ≫ (inclusionMap D O₁ hO₁).toHom = (inclusionMap D O₂ hO₂).toHom :=
  (AnalyticMap.toHom_comp (inclusionMap D O₁ hO₁) (inclusionLE D hO₁ hO₂ h)).symm

lemma isOpenImmersion_of_comp {A B C : LocallyRingedSpace.{0}} (f : A ⟶ B) (g : B ⟶ C) [LocallyRingedSpace.IsOpenImmersion g]
    [hfg : LocallyRingedSpace.IsOpenImmersion (f ≫ g)] : LocallyRingedSpace.IsOpenImmersion f := by
  have hr : Set.range (f ≫ g).base ⊆ Set.range g.base := by
    rintro _ ⟨a, rfl⟩
    exact ⟨f.base a, rfl⟩
  have h : f = LocallyRingedSpace.IsOpenImmersion.lift g (f ≫ g) hr := LocallyRingedSpace.IsOpenImmersion.lift_uniq _ _ _ _ rfl
  rw [h]
  exact LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _

lemma isOpenImmersion_inclusionLE {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) {O₁ O₂ : Set (Fin n → ℂ)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (h : O₂ ⊆ O₁) : LocallyRingedSpace.IsOpenImmersion (inclusionLE D hO₁ hO₂ h).toHom := by
  have h1 := isOpenImmersion_inclusion D O₁ hO₁
  have h2 : LocallyRingedSpace.IsOpenImmersion ((inclusionLE D hO₁ hO₂ h).toHom ≫ (inclusionMap D O₁ hO₁).toHom) := by
    rw [inclusionLE_comp]
    exact isOpenImmersion_inclusion D O₂ hO₂
  exact isOpenImmersion_of_comp _ (inclusionMap D O₁ hO₁).toHom

/-- The zeros of a function in a ball. -/
abbrev ballZeros {e : ℕ} (ρ : ℝ) (δ : (Fin e → ℂ) → ℂ) : Set (openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball).toLocallyRingedSpace :=
  zeros Metric.isOpen_ball δ

/-- A section of the sheaf of holomorphic functions, as a function. -/
def sectionFun {e : ℕ} {V : Set (Fin e → ℂ)} {hV : IsOpen V} {W : Opens (openModel V hV).toLocallyRingedSpace}
    (s : (openModel V hV).toLocallyRingedSpace.presheaf.obj (op W)) (z : Fin e → ℂ) : ℂ :=
  open Classical in if h : ∃ hz : z ∈ (openModel V hV).zeroSet, (⟨z, hz⟩ : (openModel V hV).zeroSet) ∈ W then
    value (openModel V hV) ⟨z, h.choose⟩ h.choose_spec s else 0

lemma sectionFun_apply {e : ℕ} {V : Set (Fin e → ℂ)} {hV : IsOpen V} {W : Opens (openModel V hV).toLocallyRingedSpace}
    (s : (openModel V hV).toLocallyRingedSpace.presheaf.obj (op W)) (z : (openModel V hV).zeroSet) (hz : z ∈ W) :
    sectionFun s z.1 = value (openModel V hV) z hz s := by
  have h : ∃ hz : z.1 ∈ (openModel V hV).zeroSet, (⟨z.1, hz⟩ : (openModel V hV).zeroSet) ∈ W := ⟨z.2, hz⟩
  exact dite_eq_left h

lemma analyticAt_sectionFun {e : ℕ} {V : Set (Fin e → ℂ)} {hV : IsOpen V} {W : Opens (openModel V hV).toLocallyRingedSpace}
    (s : (openModel V hV).toLocallyRingedSpace.presheaf.obj (op W)) (z : (openModel V hV).zeroSet) (hz : z ∈ W) :
    ∃ hf : AnalyticAt ℂ (sectionFun s) z.1, s.1 ⟨z, hz⟩ = (openModel V hV).classOf z (sectionFun s) hf := by
  let D := openModel V hV
  obtain ⟨V', hzV', F, hF, hFV⟩ := exists_classOf_eq (D := D) (W := W) s ⟨z, hz⟩
  have hnhds : ∀ᶠ w in 𝓝 z.1, F w = sectionFun s w := by
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp (V' ⊓ W).2
    have hzO : z.1 ∈ O := by
      have h1 : z ∈ (Subtype.val ⁻¹' O : Set D.zeroSet) := by
        rw [hOV]
        exact ⟨hzV', hz⟩
      exact h1
    filter_upwards [hO.mem_nhds hzO, hV.mem_nhds z.2.1.2] with w hwO hwV
    have hwZ : w ∈ D.zeroSet := ⟨⟨trivial, hwV⟩, fun i ↦ i.elim0⟩
    have hw : (⟨w, hwZ⟩ : D.zeroSet) ∈ V' ⊓ W := by
      have h1 : (⟨w, hwZ⟩ : D.zeroSet) ∈ (Subtype.val ⁻¹' O : Set D.zeroSet) := hwO
      rw [hOV] at h1
      exact h1
    have h2 := sectionFun_apply s ⟨w, hwZ⟩ hw.2
    rw [h2]
    have h3 : s.1 ⟨⟨w, hwZ⟩, hw.2⟩ = D.classOf ⟨w, hwZ⟩ F (hF ⟨w, hwZ⟩ hw.1) := hFV ⟨w, hwZ⟩ hw.2 hw.1
    change F w = D.evalFiber ⟨w, hwZ⟩ (s.1 ⟨⟨w, hwZ⟩, hw.2⟩)
    rw [h3]
    exact (D.evalFiber_classOf ⟨w, hwZ⟩ F _).symm
  refine ⟨(hF z hzV').congr hnhds, ?_⟩
  rw [hFV z hz hzV']
  exact D.classOf_congr _ hnhds

/-- A set in a local model that contains no point of a dense set has no interior points. -/
lemma interior_eq_empty_of_frequently {n : ℕ} {D : LocalModelData ℂ (Fin n → ℂ)} {S : Set D.zeroSet} (P : (Fin n → ℂ) → Prop)
    (hP : ∀ y : D.zeroSet, y ∈ S → P y.1) (h : ∀ y : D.zeroSet, ∃ᶠ z : D.zeroSet in 𝓝 y, ¬ P z.1) : interior S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  refine h y ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
  exact not_not.mpr (hP z hz)

lemma interior_ballZeros {e : ℕ} {ρ : ℝ} {δ : (Fin e → ℂ) → ℂ} (hδ : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, AnalyticAt ℂ δ z)
    (hne : ∃ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, δ z ≠ 0) : interior (ballZeros ρ δ) = ∅ := by
  refine interior_eq_empty_of_frequently (D := openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball) (S := ballZeros ρ δ)
    (fun z ↦ δ z = 0) (fun _ h ↦ h) fun y ↦ ?_
  have h1 := dense_ne_zero (n := e) (B := Metric.ball (0 : Fin e → ℂ) ρ) (g := δ) Metric.isPreconnected_ball hδ hne (z := y.1) y.2.1.2
  have hemb : IsOpenEmbedding (Subtype.val : (openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball).zeroSet → Fin e → ℂ) := by
    refine ⟨IsEmbedding.subtypeVal, ?_⟩
    have h2 : Set.range (Subtype.val : (openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball).zeroSet → Fin e → ℂ) = Metric.ball 0 ρ := by
      ext w
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2.1.2, fun hw ↦ ⟨⟨w, ⟨⟨trivial, hw⟩, fun i ↦ i.elim0⟩⟩, rfl⟩⟩
    rw [h2]
    exact Metric.isOpen_ball
  intro h2
  refine h1 ?_
  have h3 := hemb.map_nhds_eq y
  rw [← h3]
  exact h2

/-- **Local parametrization of a local model** near a point whose local ring is a domain: there is a finite map of a small neighbourhood to a ball,
étale off the zeros of a holomorphic function `δ`. The zeros of `δ` and their inverse image have no interior points. A given function that is
not zero in the local ring is nonzero off the inverse image. -/
theorem exists_parametrization_model {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) (a : D.zeroSet) [IsDomain (D.Fiber a)] (G : (Fin n → ℂ) → ℂ)
    (hG : AnalyticAt ℂ G a) (hG0 : D.classOf a G hG ≠ 0) {N : Set (Fin n → ℂ)} (hN : N ∈ 𝓝 (a : Fin n → ℂ)) :
    ∃ (e : ℕ) (O : Set (Fin n → ℂ)) (hO : IsOpen O) (_ : (a : Fin n → ℂ) ∈ O) (_ : O ⊆ N) (ρ : ℝ) (_ : 0 < ρ)
      (Ψ : AnalyticMap (D.restrictU O hO) (openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball)) (δ : (Fin e → ℂ) → ℂ),
      IsFiniteMap Ψ.toHom ∧ (∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, AnalyticAt ℂ δ z) ∧
      interior (ballZeros ρ δ) = ∅ ∧ interior (Ψ.toHom.base ⁻¹' ballZeros ρ δ) = ∅ ∧
      (∀ y : (D.restrictU O hO).toLocallyRingedSpace, Ψ.toHom.base y ∉ ballZeros ρ δ →
        ∃ (W : Opens (D.restrictU O hO).toLocallyRingedSpace) (_ : y ∈ W),
          LocallyRingedSpace.IsOpenImmersion ((D.restrictU O hO).toLocallyRingedSpace.ofRestrict W.isOpenEmbedding ≫ Ψ.toHom)) ∧
      ∀ y : (D.restrictU O hO).zeroSet, Ψ.toHom.base y ∉ ballZeros ρ δ → G y.1 ≠ 0 := by
  obtain ⟨e, Φ, hΦ, h0, hiso, hinj⟩ := exists_parameters D a
  -- a first neighbourhood
  obtain ⟨O₁, hO₁, haO₁, hO₁N, han₁, ρ₁, hρ₁, -, hmap₁, hfin₁, hfib₁⟩ :=
    exists_finite_map hΦ h0 hiso (inter_mem hN hG.eventually_analyticAt) one_pos
  let D₁ := D.restrictU O₁ hO₁
  let D₂ := openModel (Metric.ball (0 : Fin e → ℂ) ρ₁) Metric.isOpen_ball
  let Ψ₁ : AnalyticMap D₁ D₂ := ballMap (D := D) hO₁ han₁ hmap₁
  let a₁ : D₁.zeroSet := ⟨a, mem_zeroSet_restrictU.mpr ⟨a.2, haO₁⟩⟩
  have hdom : IsDomain (D₁.Fiber a₁) := inferInstanceAs (IsDomain (D.Fiber a))
  obtain ⟨hAd, hAi⟩ := isNormalSpace_openModel (n := e) (B := Metric.ball (0 : Fin e → ℂ) ρ₁) Metric.isOpen_ball (Ψ₁.pointMap a₁)
  have hΨinj : Function.Injective (Ψ₁.fiberMap a₁) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨H, hH, rfl⟩ := D₂.classOf_surjective _ t
    rw [Ψ₁.fiberMap_classOf] at ht
    have h1 : germMap D a hΦ (germOf H hH) = 0 := (germMap_germOf D a hΦ H hH).trans ht
    have h2 : germOf H hH = 0 := hinj (h1.trans (map_zero _).symm)
    change Ideal.Quotient.mk _ (germOf H hH) = 0
    rw [h2, map_zero]
  have hG₁ : ∀ x ∈ D₁.U, AnalyticAt ℂ G x := fun x hx ↦ (hO₁N hx.2).2
  obtain ⟨W, hW₀, δ₁, hδ₁, het⟩ := exists_etale_off_hypersurface Ψ₁ hfin₁ (y₀ := a₁) (fun y hy ↦ Subtype.ext (hfib₁ y.1 y.2 (by
    have h1 := congrArg Subtype.val hy
    exact h1.trans h0))) hΨinj (D₁.globalSection G hG₁) hG0
  -- a small ball inside `W`
  let z₀ : D₂.zeroSet := Ψ₁.pointMap a₁
  have hz₀ : z₀.1 = 0 := h0
  obtain ⟨ρ₀, hρ₀, hρ₀W⟩ : ∃ ρ₀ > 0, ∀ z : D₂.zeroSet, z.1 ∈ Metric.ball (0 : Fin e → ℂ) ρ₀ → z ∈ W := by
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp W.2
    have h1 : (0 : Fin e → ℂ) ∈ O := by
      have h2 : z₀ ∈ (Subtype.val ⁻¹' O : Set D₂.zeroSet) := by
        rw [hOW]
        exact hW₀
      rw [← hz₀]
      exact h2
    obtain ⟨ρ₀, hρ₀, h2⟩ := Metric.isOpen_iff.mp hO 0 h1
    refine ⟨ρ₀, hρ₀, fun z hz ↦ ?_⟩
    have h3 : z ∈ (Subtype.val ⁻¹' O : Set D₂.zeroSet) := h2 hz
    rw [hOW] at h3
    exact h3
  let δ := sectionFun δ₁
  have hδan (z : D₂.zeroSet) (hz : z ∈ W) : AnalyticAt ℂ δ z.1 := (analyticAt_sectionFun δ₁ z hz).choose
  have hδne : ¬ ∀ᶠ z in 𝓝 (0 : Fin e → ℂ), δ z = 0 := by
    intro h
    refine hδ₁ ((D₂.stalkIso z₀).injective ?_)
    obtain ⟨hf, hf'⟩ := analyticAt_sectionFun δ₁ z₀ hW₀
    have h1 : D₂.stalkIso z₀ (D₂.toLocallyRingedSpace.presheaf.germ W z₀ hW₀ δ₁) = δ₁.1 ⟨z₀, hW₀⟩ := stalkIso_germ W z₀ hW₀ δ₁
    refine h1.trans (hf'.trans (Eq.trans ?_ (map_zero _).symm))
    rw [← D₂.classOf_zero z₀]
    refine D₂.classOf_congr hf ?_
    rw [hz₀]
    exact h
  have hδa : AnalyticAt ℂ δ (Φ a) := hδan z₀ hW₀
  -- where the pullback of `δ` is not identically zero
  have hcomp0 : D.classOf a (fun w ↦ δ (Φ w)) (hδa.comp hΦ) ≠ 0 := by
    intro h
    have h1 := germMap_germOf D a hΦ δ hδa
    have h2 := hinj ((h1.trans h).trans (map_zero _).symm)
    refine hδne ?_
    have h3 : AnalyticAt ℂ (fun _ : Fin e → ℂ ↦ (0 : ℂ)) (Φ a) := analyticAt_const
    have h4 : germOf δ hδa = germOf (fun _ ↦ 0) h3 := h2.trans germOf_zero.symm
    have h5 := (germOf_eq_germOf_iff _ h3).mp h4
    rwa [h0] at h5
  have hδΦ : ∀ᶠ x in 𝓝 (a : Fin n → ℂ), AnalyticAt ℂ (fun w ↦ δ (Φ w)) x :=
    (hδa.comp hΦ).eventually_analyticAt
  obtain ⟨M, hMsub, hM, haM⟩ := mem_nhds_iff.mp hδΦ
  let D₃ := D.restrictU M hM
  let a₃ : D₃.zeroSet := ⟨a, mem_zeroSet_restrictU.mpr ⟨a.2, haM⟩⟩
  have hD₃ : IsAnalyticSpaceOver ℂ D₃.toLocallyRingedSpace D₃.toSpecField := SinCovering.isAnalyticSpaceOver_localModel D₃
  have hdom₃ : IsDomain (D₃.toLocallyRingedSpace.presheaf.stalk a₃) := by
    have : IsDomain (D₃.Fiber a₃) := inferInstanceAs (IsDomain (D.Fiber a))
    exact (D₃.stalkIso a₃).toMulEquiv.isDomain _
  let σ₃ := D₃.globalSection (fun w ↦ δ (Φ w)) fun x hx ↦ hMsub hx.2
  have hfreq := eventually_frequently_isUnit hD₃ (N := ⊤) σ₃ a₃ trivial (fun h ↦ hcomp0 (by
    have h1 := congrArg (D₃.stalkIso a₃) h
    rw [map_zero] at h1
    exact (stalkIso_germ ⊤ a₃ trivial σ₃).symm.trans h1))
  obtain ⟨M', hM'sub, hM', haM'⟩ := mem_nhds_iff.mp hfreq
  obtain ⟨M'', hM'', hM''eq⟩ := isOpen_induced_iff.mp hM'
  have haM'' : (a : Fin n → ℂ) ∈ M'' := by
    have h1 : a₃ ∈ (Subtype.val ⁻¹' M'' : Set D₃.zeroSet) := by
      rw [hM''eq]
      exact haM'
    exact h1
  -- the second neighbourhood
  obtain ⟨O, hO, haO, hOsub, han, ρ, hρ, hρle, hmap, hfin, -⟩ := exists_finite_map hΦ h0 hiso
    (inter_mem (inter_mem (hO₁.mem_nhds haO₁) (hM.mem_nhds haM)) (hM''.mem_nhds haM'')) (lt_min hρ₀ hρ₁)
  have hOO₁ : O ⊆ O₁ := fun x hx ↦ (hOsub hx).1.1
  let Ψ : AnalyticMap (D.restrictU O hO) (openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball) := ballMap (D := D) hO han hmap
  have hball : Metric.ball (0 : Fin e → ℂ) ρ ⊆ Metric.ball 0 ρ₁ := Metric.ball_subset_ball (hρle.trans (min_le_right _ _))
  have hballW (z : D₂.zeroSet) (hz : z.1 ∈ Metric.ball (0 : Fin e → ℂ) ρ) : z ∈ W :=
    hρ₀W z (Metric.ball_subset_ball (hρle.trans (min_le_left _ _)) hz)
  have hzD₂ (z : Fin e → ℂ) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) : z ∈ D₂.zeroSet := ⟨⟨trivial, hball hz⟩, fun i ↦ i.elim0⟩
  have hδball : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, AnalyticAt ℂ δ z := fun z hz ↦ hδan ⟨z, hzD₂ z hz⟩ (hballW _ hz)
  have hδex : ∃ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, δ z ≠ 0 := by
    by_contra! hcon
    exact hδne (by filter_upwards [Metric.ball_mem_nhds (0 : Fin e → ℂ) hρ] with z hz using hcon z hz)
  let i₁ := inclusionLE D hO₁ hO hOO₁
  have hi₁ : LocallyRingedSpace.IsOpenImmersion i₁.toHom := isOpenImmersion_inclusionLE D hO₁ hO hOO₁
  let i₂ : AnalyticMap (openModel (Metric.ball (0 : Fin e → ℂ) ρ) Metric.isOpen_ball) D₂ := inclusionLE (AffineSpace.model e) _ _ hball
  have hi₂ : LocallyRingedSpace.IsOpenImmersion i₂.toHom := isOpenImmersion_inclusionLE (AffineSpace.model e) _ _ hball
  have hsq : Ψ.toHom ≫ i₂.toHom = i₁.toHom ≫ Ψ₁.toHom :=
    (AnalyticMap.toHom_comp i₂ Ψ).symm.trans (AnalyticMap.toHom_comp Ψ₁ i₁)
  -- a point off the zeros of `δ`
  have hgood (y : (D.restrictU O hO).zeroSet) (hy : Ψ.toHom.base y ∉ ballZeros ρ δ) :
      ∃ h : Ψ₁.pointMap (i₁.pointMap y) ∈ W, value D₂ (Ψ₁.pointMap (i₁.pointMap y)) h δ₁ ≠ 0 := by
    have h1 : Ψ₁.pointMap (i₁.pointMap y) ∈ W := hballW _ (hmap y.1 (mem_zeroSet_restrictU.mp y.2).2)
    refine ⟨h1, fun h2 ↦ hy ?_⟩
    have h3 := sectionFun_apply δ₁ (Ψ₁.pointMap (i₁.pointMap y)) h1
    rw [h2] at h3
    exact h3
  refine ⟨e, O, hO, haO, fun x hx ↦ (hO₁N (hOO₁ hx)).1, ρ, hρ, Ψ, δ, hfin, hδball, ?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact interior_ballZeros hδball hδex
  · -- nor does their inverse image
    refine interior_eq_empty_of_frequently (D := D.restrictU O hO) (S := Ψ.toHom.base ⁻¹' ballZeros ρ δ) (fun z ↦ δ (Φ z) = 0)
      (fun _ h ↦ h) fun y ↦ ?_
    have hyO := (mem_zeroSet_restrictU.mp y.2).2
    let y₃ : D₃.zeroSet := ⟨y.1, mem_zeroSet_restrictU.mpr ⟨(mem_zeroSet_restrictU.mp y.2).1, (hOsub hyO).1.2⟩⟩
    have hy₃ : y₃ ∈ M' := by
      rw [← hM''eq]
      exact (hOsub hyO).2
    have h1 : ∃ᶠ z in 𝓝 y₃, ∃ hz : z ∈ (⊤ : Opens D₃.toLocallyRingedSpace), IsUnit (D₃.toLocallyRingedSpace.presheaf.germ ⊤ z hz σ₃) := hM'sub hy₃
    let i₃ : AnalyticMap (D.restrictU O hO) D₃ := inclusionLE D hM hO fun x hx ↦ (hOsub hx).1.2
    have hi₃ : LocallyRingedSpace.IsOpenImmersion i₃.toHom := isOpenImmersion_inclusionLE D hM hO fun x hx ↦ (hOsub hx).1.2
    have h2 : IsOpenEmbedding i₃.pointMap := hi₃.base_open
    intro h3
    refine h1 ?_
    have h4 : Filter.map i₃.pointMap (𝓝 y) = 𝓝 y₃ := h2.map_nhds_eq y
    rw [← h4, Filter.eventually_map]
    filter_upwards [h3] with z hz hz'
    obtain ⟨hz1, hz2⟩ := hz'
    have h5 : value D₃ (W := ⊤) (i₃.pointMap z) trivial σ₃ ≠ 0 := (isUnit_germ_iff_value (W := ⊤) (i₃.pointMap z) trivial σ₃).mp hz2
    have h6 : value D₃ (W := ⊤) (i₃.pointMap z) trivial σ₃ = δ (Φ z.1) := D₃.evalFiber_classOf (i₃.pointMap z) _ _
    exact h5 (h6.trans (not_not.mp hz))
  · -- étale off the zeros of `δ`
    obtain ⟨h1, h2⟩ := hgood y hy
    obtain ⟨-, N₁, hyN₁, hN₁⟩ := het (i₁.pointMap y) h1 h2
    let W₁ : Opens (D.restrictU O hO).toLocallyRingedSpace := (Opens.map i₁.toHom.base).obj N₁
    refine ⟨W₁, hyN₁, ?_⟩
    let j := (D.restrictU O hO).toLocallyRingedSpace.ofRestrict W₁.isOpenEmbedding
    let j₁ := D₁.toLocallyRingedSpace.ofRestrict N₁.isOpenEmbedding
    have hr : Set.range (j ≫ i₁.toHom).base ⊆ Set.range j₁.base := by
      rintro _ ⟨x, rfl⟩
      have h3 : Set.range j₁.base = (N₁ : Set D₁.toLocallyRingedSpace) := TopologicalSpace.Opens.set_range_inclusion' N₁
      rw [h3]
      exact x.2
    let l := LocallyRingedSpace.IsOpenImmersion.lift j₁ (j ≫ i₁.toHom) hr
    have hl : l ≫ j₁ = j ≫ i₁.toHom := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    have hlo : LocallyRingedSpace.IsOpenImmersion l := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
    have h4 : (j ≫ Ψ.toHom) ≫ i₂.toHom = l ≫ j₁ ≫ Ψ₁.toHom := by
      rw [Category.assoc, hsq, ← Category.assoc, ← hl, Category.assoc]
    have h5 : LocallyRingedSpace.IsOpenImmersion ((j ≫ Ψ.toHom) ≫ i₂.toHom) := by
      rw [h4]
      have : LocallyRingedSpace.IsOpenImmersion (j₁ ≫ Ψ₁.toHom) := hN₁
      infer_instance
    exact isOpenImmersion_of_comp (j ≫ Ψ.toHom) i₂.toHom
  · -- `G` is not zero there
    obtain ⟨h1, h2⟩ := hgood y hy
    have h3 := (het (i₁.pointMap y) h1 h2).1
    have h4 : D₁.evalFiber (i₁.pointMap y) ((D₁.globalSection G hG₁).1 ⟨i₁.pointMap y, trivial⟩) = G y.1 := D₁.evalFiber_classOf _ _ _
    rwa [h4] at h3

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ}

/-- **Local parametrization of an analytic space** near a point whose local ring is a domain, adapted to a closed analytic subset without
interior points. -/
theorem nonempty_localParametrization (hX : IsAnalyticSpaceOver ℂ X s) {Y : Set X} (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ) (y : X)
    [hdom : IsDomain (X.presheaf.stalk y)] : Nonempty (LocalParametrization s Y y) := by
  -- a function that vanishes on `Y` and is not zero at `y`
  obtain ⟨W, hyW, k, f, hf⟩ := hY y
  obtain ⟨i, hi⟩ : ∃ i, X.presheaf.germ W y hyW (f i) ≠ 0 := by
    by_contra! hcon
    choose O hO hyO hO0 using fun i ↦ exists_le_forall_germ_eq_zero hyW (f i) (hcon i)
    let O' : Opens X := W ⊓ ⨅ i, O i
    have hyO' : y ∈ O' := ⟨hyW, mem_iInf_opens hyO⟩
    obtain ⟨z, hz, hzY⟩ := hdense.inter_open_nonempty O' O'.2 ⟨y, hyO'⟩
    refine hzY ((hf z hz.1).mpr fun i hu ↦ ?_)
    have h1 := hO0 i z ((iInf_le O i) hz.2)
    rw [h1] at hu
    exact not_isUnit_zero hu
  obtain ⟨n, D, ι, d, c, hc, hιW, hι, rfl, hs, hac⟩ := hX.exists_chart_sections hyW (κ := Unit) fun _ ↦ f i
  have hdomF : IsDomain (D.Fiber d) := isDomain_fiber ι d
  have hcne : D.classOf d (c ()) (hc () d (D.mem_U d)) ≠ 0 := by
    intro h
    refine hi ((chartStalkEquiv ι d).injective ?_)
    rw [map_zero]
    exact (chartStalkEquiv_germ ι d W hyW (f i)).trans ((hac () d).trans h)
  obtain ⟨e, O, hO, hdO, -, ρ, hρ, Ψ, δ, hfin, hδan, hδ1, hδ2, het, hG⟩ :=
    exists_parametrization_model D d (c ()) (hc () d (D.mem_U d)) hcne univ_mem
  have hincl := isOpenImmersion_inclusion D O hO
  refine ⟨
    { X₀ := (D.restrictU O hO).toLocallyRingedSpace
      ω := (inclusionMap D O hO).toHom ≫ ι
      isOpenImmersion := inferInstance
      mem_range := ⟨⟨d, mem_zeroSet_restrictU.mpr ⟨d.2, hdO⟩⟩, rfl⟩
      d := e
      V := Metric.ball 0 ρ
      isOpen_V := Metric.isOpen_ball
      q := Ψ.toHom
      comp := by
        rw [Category.assoc, hs, (isKLinear_iff_comp_toSpecField _).mp Ψ.isKLinear_toHom,
          (isKLinear_iff_comp_toSpecField _).mp (inclusionMap D O hO).isKLinear_toHom]
      isFiniteMap := hfin
      δ := δ
      analyticAt := hδan
      interior_zeros := hδ1
      interior_preimage := hδ2
      etale := het
      subset := fun x hx ↦ ?_ }⟩
  by_contra hcon
  have h1 := hG x hcon
  let z : D.zeroSet := (inclusionMap D O hO).pointMap x
  have hzY : ι.base z ∈ Y := hx
  have h2 := (hf (ι.base z) (hιW z)).mp hzY i
  rw [isUnit_germ_iff ι z W (hιW z) (f i), hac () z, evalFiber_classOf, not_not] at h2
  exact h1 h2

/-- Every point of a normal analytic space has local parametrizations, adapted to a closed analytic subset without interior points. -/
theorem localParametrizationStatement : LocalParametrizationStatement := fun _ _ hX _ hn _ hY hdense y ↦
  have := (hn y).1
  nonempty_localParametrization hX hY hdense y

/-- XII.5.4, under one condition: the theorem holds for étale coverings of the complement of a hypersurface in an open subset of `ℂᵈ`. -/
theorem grauertRemmertStatement_of_hypersurface (hH : GrauertRemmertHypersurfaceStatement) : GrauertRemmertStatement :=
  grauertRemmertStatement_of_parametrization localParametrizationStatement hH

end SGA.SGA1.ExposeXII
