/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.CoveringBoxes
import SGA.SGA1.ExposeXII.LocalParametrizationProof

/-!
# A finite covering of an open subset of `ℂᵈ` is étale off a hypersurface, near each point

Let `W` be a normal analytic space and `r : W ⟶ Ω` a finite map to an open subset of `ℂᵈ`. Assume that the maps of local rings are injective. (For normal
spaces this says that each component of `W` dominates `Ω`; this is SGA's definition of a finite covering, XII.5.0.)

* `frequently_ne_zero`: if a holomorphic function on `Ω` is not identically zero near `r(w)`, its pull-back is not identically zero near `w`.
* `exists_etale_near`: near `w`, the map `r` is étale off the zeros of a holomorphic function `δ ≠ 0` on `Ω`.
* `branchLocus`: the set of points of `Ω` over which `r` is not étale. It is closed (`eventually_notMem_branchLocus`), and near each point it lies in a
  hypersurface (`exists_hypersurface_branchLocus`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- A morphism is étale at a point if it is an open immersion near the point. -/
def IsEtaleAt {A B : LocallyRingedSpace.{0}} (q : A ⟶ B) (a : A) : Prop :=
  ∃ (N : Opens A) (_ : a ∈ N), LocallyRingedSpace.IsOpenImmersion (A.ofRestrict N.isOpenEmbedding ≫ q)

/-- Being étale at a point can be checked on an open part of the source. -/
lemma IsEtaleAt.of_comp {A B C : LocallyRingedSpace.{0}} (u : A ⟶ B) [hu : LocallyRingedSpace.IsOpenImmersion u] (q : B ⟶ C) (a : A)
    (h : IsEtaleAt (u ≫ q) a) : IsEtaleAt q (u.base a) := by
  obtain ⟨N, haN, hN⟩ := h
  let N' : Opens B := ⟨u.base '' (N : Set A), hu.base_open.isOpenMap _ N.2⟩
  refine ⟨N', ⟨a, haN, rfl⟩, ?_⟩
  have hr : Set.range (B.ofRestrict N'.isOpenEmbedding).base = Set.range (A.ofRestrict N.isOpenEmbedding ≫ u).base := by
    have h1 : Set.range (B.ofRestrict N'.isOpenEmbedding).base = (N' : Set B) := TopologicalSpace.Opens.set_range_inclusion' N'
    have h2 : Set.range (A.ofRestrict N.isOpenEmbedding).base = (N : Set A) := TopologicalSpace.Opens.set_range_inclusion' N
    rw [h1]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
  obtain ⟨i, hi⟩ := exists_iso_of_range_eq _ _ hr
  have h1 : B.ofRestrict N'.isOpenEmbedding ≫ q = i.hom ≫ A.ofRestrict N.isOpenEmbedding ≫ u ≫ q := by
    rw [← hi]
    simp only [Category.assoc]
  rw [h1]
  have h2 : LocallyRingedSpace.IsOpenImmersion (A.ofRestrict N.isOpenEmbedding ≫ u ≫ q) := hN
  infer_instance

/-- An étale map followed by an open immersion. -/
lemma IsEtaleAt.comp_isOpenImmersion {A B C : LocallyRingedSpace.{0}} {q : A ⟶ B} {a : A} (h : IsEtaleAt q a) (g : B ⟶ C)
    [LocallyRingedSpace.IsOpenImmersion g] : IsEtaleAt (q ≫ g) a := by
  obtain ⟨N, haN, hN⟩ := h
  refine ⟨N, haN, ?_⟩
  rw [← Category.assoc]
  infer_instance

lemma isOpen_isEtaleAt {A B : LocallyRingedSpace.{0}} (q : A ⟶ B) : IsOpen {a | IsEtaleAt q a} := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨N, haN, hN⟩
  filter_upwards [N.2.mem_nhds haN] with a' ha' using ⟨N, ha', hN⟩

section Translation

variable {d : ℕ}

/-- The translation by a vector, as a map of open subsets of `ℂᵈ`. -/
def translate (x₀ : Fin d → ℂ) {V V' : Set (Fin d → ℂ)} (hV : IsOpen V) (hV' : IsOpen V') (h : ∀ x ∈ V, x + x₀ ∈ V') :
    AnalyticMap (openModel V hV) (openModel V' hV') where
  toFun x := x + x₀
  analyticAt _ _ := analyticAt_id.add analyticAt_const
  mapsTo _ hy := ⟨trivial, h _ hy.1.2⟩
  mem_ideal _ i := i.elim0

lemma isOpenImmersion_translate (x₀ : Fin d → ℂ) {V V' : Set (Fin d → ℂ)} (hV : IsOpen V) (hV' : IsOpen V') (h : ∀ x ∈ V, x + x₀ ∈ V') :
    LocallyRingedSpace.IsOpenImmersion (translate x₀ hV hV' h).toHom := by
  let V₁ : Set (Fin d → ℂ) := {x | x - x₀ ∈ V}
  have hV₁ : IsOpen V₁ := hV.preimage (by fun_prop)
  let Φ : AnalyticMap (openModel V hV) (openModel V₁ hV₁) := translate x₀ hV hV₁ fun x hx ↦ by
    change x + x₀ - x₀ ∈ V
    rwa [add_sub_cancel_right]
  let Ψ : AnalyticMap (openModel V₁ hV₁) (openModel V hV) := translate (-x₀) hV₁ hV fun x hx ↦ by
    rw [← sub_eq_add_neg]
    exact hx
  let i := isoOfInverse Φ Ψ (fun x ↦ neg_add_cancel_right x x₀) (fun y ↦ add_neg_cancel_right y x₀)
  have hsub : V₁ ⊆ V' := fun x hx ↦ by
    have h1 := h _ (show x - x₀ ∈ V from hx)
    rwa [sub_add_cancel] at h1
  let J : AnalyticMap (openModel V₁ hV₁) (openModel V' hV') := inclusionLE (AffineSpace.model d) hV' hV₁ hsub
  have hJ : LocallyRingedSpace.IsOpenImmersion J.toHom := isOpenImmersion_inclusionLE (AffineSpace.model d) hV' hV₁ hsub
  have h1 : (translate x₀ hV hV' h).toHom = i.hom ≫ J.toHom := by
    have h2 : translate x₀ hV hV' h = J.comp Φ := AnalyticMap.ext_toFun rfl
    rw [h2, AnalyticMap.toHom_comp]
    rfl
  rw [h1]
  infer_instance

end Translation

section Local

variable {d : ℕ} {Ω : Set (Fin d → ℂ)} {hΩ : IsOpen Ω} {W : LocallyRingedSpace.{0}} {r : W ⟶ (openModel Ω hΩ).toLocallyRingedSpace}

/-- A chart of `W` at a point, in which the map `r` is given by holomorphic functions. -/
lemma exists_chart_coord (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (w₀ : W) :
    ∃ (n : ℕ) (D : LocalModelData ℂ (Fin n → ℂ)) (ι : D.toLocallyRingedSpace ⟶ W) (a : D.zeroSet) (c : Fin d → (Fin n → ℂ) → ℂ)
      (hc : ∀ i, ∀ z ∈ D.U, AnalyticAt ℂ (c i) z), LocallyRingedSpace.IsOpenImmersion ι ∧ ι.base a = w₀ ∧ IsKLinear (ι ≫ r) ∧
        ∀ (y : D.zeroSet) (i : Fin d), coordPullback (ι ≫ r) y i = D.classOf y (c i) (hc i y (D.mem_U y)) := by
  obtain ⟨n, D, ι, a, c, hc, hιW, hι, hιa, hιs, hac⟩ := hW.exists_chart_sections (x := w₀) (W := (Opens.map r.base).obj ⊤) trivial
    (fun i : Fin d ↦ r.c.app (op ⊤) ((openModel Ω hΩ).coord i))
  refine ⟨n, D, ι, a, c, hc, hι, hιa, ?_, fun y i ↦ hac i y⟩
  rw [isKLinear_iff_comp_toSpecField, Category.assoc]
  exact hιs

/-- The points, in a chart. -/
lemma chart_apply {n : ℕ} {D : LocalModelData ℂ (Fin n → ℂ)} {f : D.toLocallyRingedSpace ⟶ (openModel Ω hΩ).toLocallyRingedSpace}
    (hf : IsKLinear f) {c : Fin d → (Fin n → ℂ) → ℂ} (hc : ∀ i, ∀ z ∈ D.U, AnalyticAt ℂ (c i) z)
    (hfc : ∀ (y : D.zeroSet) (i : Fin d), coordPullback f y i = D.classOf y (c i) (hc i y (D.mem_U y))) (y : D.zeroSet) (i : Fin d) :
    (f.base y : (openModel Ω hΩ).zeroSet).1 i = c i y.1 := by
  rw [base_apply_eq hf, hfc]
  exact D.evalFiber_classOf _ _ _

/-- If the map of local rings is injective, so is the map in a chart. -/
lemma injective_fiberMapOf {n : ℕ} {D : LocalModelData ℂ (Fin n → ℂ)} {ι : D.toLocallyRingedSpace ⟶ W} [LocallyRingedSpace.IsOpenImmersion ι]
    (y : D.zeroSet) (hinj : Function.Injective (r.stalkMap (ι.base y)).hom) : Function.Injective (fiberMapOf (ι ≫ r) y) := by
  have h1 : Function.Injective ((ι ≫ r).stalkMap y).hom := by
    have h2 : (ι ≫ r).stalkMap y = r.stalkMap (ι.base y) ≫ ι.stalkMap y := stalkMap_comp ι r y
    have h3 : IsIso (ι.stalkMap y) := inferInstance
    have h4 : Function.Injective (ι.stalkMap y).hom := (CategoryTheory.asIso (ι.stalkMap y)).commRingCatIsoToRingEquiv.injective
    rw [h2]
    exact h4.comp hinj
  exact (D.stalkIso y).injective.comp (h1.comp ((openModel Ω hΩ).stalkIso _).symm.injective)

/-- **The pull-back of a holomorphic function that is not identically zero is not identically zero.** -/
theorem frequently_ne_zero (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (w : W) [hdom : IsDomain (W.presheaf.stalk w)]
    (hinj : Function.Injective (r.stalkMap w).hom) {g : (Fin d → ℂ) → ℂ} (hg : AnalyticAt ℂ g (r.base w : (openModel Ω hΩ).zeroSet).1)
    (hne : ∃ᶠ x in 𝓝 (r.base w : (openModel Ω hΩ).zeroSet).1, g x ≠ 0) : ∃ᶠ w' in 𝓝 w, g (r.base w' : (openModel Ω hΩ).zeroSet).1 ≠ 0 := by
  obtain ⟨n, D, ι, a, c, hc, hι, rfl, hK, hcoord⟩ := exists_chart_coord hW w
  intro hcon
  have hcon' : ∀ᶠ y in 𝓝 a, g ((ι ≫ r).base y : (openModel Ω hΩ).zeroSet).1 = 0 := by
    have h1 := (ι.base.hom.continuous.tendsto a).eventually hcon
    filter_upwards [h1] with y hy using not_not.mp hy
  have hdomF : IsDomain (D.Fiber a) := isDomain_fiber ι a
  let Ψ : (Fin n → ℂ) → Fin d → ℂ := fun z i ↦ c i z
  have hΨ : AnalyticAt ℂ Ψ a := analyticAt_pi_iff.mpr fun i ↦ hc i a (D.mem_U a)
  have hpt (y : D.zeroSet) : Ψ y.1 = ((ι ≫ r).base y : (openModel Ω hΩ).zeroSet).1 :=
    funext fun i ↦ (chart_apply hK hc hcoord y i).symm
  have hg' : AnalyticAt ℂ g (Ψ a) := by
    rw [hpt a]
    exact hg
  have h1 := fiberMapOf_classOf_eq hK a hΨ (fun i ↦ (hcoord a i).symm) (G := g) hg hg'
  have h2 : D.classOf a (fun z ↦ g (Ψ z)) (hg'.comp hΨ) = 0 := by
    have h3 := D.isNilpotent_classOf_of_eventually_eq_zero a (fun z ↦ g (Ψ z)) (hg'.comp hΨ) (by
      filter_upwards [hcon'] with y hy
      rw [hpt y]
      exact hy)
    exact h3.eq_zero
  have h3 : (openModel Ω hΩ).classOf ((ι ≫ r).base a) g hg = 0 :=
    injective_fiberMapOf a hinj (h1.trans (h2.trans (map_zero _).symm))
  obtain ⟨b, -, hb⟩ := (openModel Ω hΩ).exists_eq_sum_of_classOf_eq_zero hg h3
  refine hne ?_
  filter_upwards [hb] with x hx
  rw [hx, not_not]
  exact Finset.sum_eq_zero fun i _ ↦ i.elim0

/-- **A finite map from a normal space is étale off a hypersurface**, near each point of the source. -/
theorem exists_etale_near (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (hfin : ∀ x, (r.base ⁻¹' {x}).Finite)
    (w₀ : W) [hdom : IsDomain (W.presheaf.stalk w₀)] (hinj : Function.Injective (r.stalkMap w₀).hom) :
    ∃ δ : (Fin d → ℂ) → ℂ, AnalyticAt ℂ δ (r.base w₀ : (openModel Ω hΩ).zeroSet).1 ∧
      (∃ᶠ x in 𝓝 (r.base w₀ : (openModel Ω hΩ).zeroSet).1, δ x ≠ 0) ∧
      ∀ᶠ w in 𝓝 w₀, δ (r.base w : (openModel Ω hΩ).zeroSet).1 ≠ 0 → IsEtaleAt r w := by
  obtain ⟨n, D, ι, a, c, hc, hι, rfl, hK, hcoord⟩ := exists_chart_coord hW w₀
  have hdomF : IsDomain (D.Fiber a) := isDomain_fiber ι a
  have hιinj : Function.Injective ι.base := hι.base_open.injective
  let x₀ : Fin d → ℂ := (r.base (ι.base a) : (openModel Ω hΩ).zeroSet).1
  have hx₀Ω : x₀ ∈ Ω := (r.base (ι.base a) : (openModel Ω hΩ).zeroSet).2.1.2
  have hca (y : D.zeroSet) (i : Fin d) : (r.base (ι.base y) : (openModel Ω hΩ).zeroSet).1 i = c i y.1 := chart_apply hK hc hcoord y i
  let Φ : (Fin n → ℂ) → Fin d → ℂ := fun z i ↦ c i z - x₀ i
  have hΦ : AnalyticAt ℂ Φ a := analyticAt_pi_iff.mpr fun i ↦ (hc i a (D.mem_U a)).sub analyticAt_const
  have hΦy (y : D.zeroSet) : Φ y.1 = (r.base (ι.base y) : (openModel Ω hΩ).zeroSet).1 - x₀ := funext fun i ↦ by
    change c i y.1 - x₀ i = _
    rw [← hca y i]
    rfl
  have h0 : Φ a = 0 := by
    rw [hΦy]
    exact sub_self _
  have hiso : ∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a := by
    have h1 : {y : D.zeroSet | Φ y.1 = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := ι.base) ((hfin (r.base (ι.base a))).subset ?_) hιinj.injOn
      rintro _ ⟨y, hy, rfl⟩
      have h2 : Φ y.1 = 0 := hy
      rw [hΦy, sub_eq_zero] at h2
      exact Subtype.ext h2
    have h2 : ({y : D.zeroSet | Φ y.1 = 0} \ {a})ᶜ ∈ 𝓝 a := (h1.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
    filter_upwards [h2] with y hy hy0
    by_contra hne
    exact hy ⟨hy0, hne⟩
  -- the map to a small ball
  obtain ⟨ρ₀, hρ₀, hρ₀Ω⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀Ω
  obtain ⟨O, hO, haO, hON, han, ρ, hρ, hρρ, hmap, hfinΨ, hfib⟩ := IsolatedPoint.exists_finite_map (a := a) hΦ h0 hiso
    (D.isOpen_U.mem_nhds (D.mem_U a)) hρ₀
  let D₁ := D.restrictU O hO
  let D₂ := openModel (Metric.ball (0 : Fin d → ℂ) ρ) Metric.isOpen_ball
  let Ψ : AnalyticMap D₁ D₂ := IsolatedPoint.ballMap (D := D) hO han hmap
  let a₁ : D₁.zeroSet := ⟨a, mem_zeroSet_restrictU.mpr ⟨a.2, haO⟩⟩
  have hdom₁ : IsDomain (D₁.Fiber a₁) := inferInstanceAs (IsDomain (D.Fiber a))
  obtain ⟨hAd, hAi⟩ := isNormalSpace_openModel (n := d) (B := Metric.ball (0 : Fin d → ℂ) ρ) Metric.isOpen_ball (Ψ.pointMap a₁)
  let j := inclusionMap D O hO
  have hj : LocallyRingedSpace.IsOpenImmersion j.toHom := isOpenImmersion_inclusion D O hO
  have htr : ∀ x ∈ Metric.ball (0 : Fin d → ℂ) ρ, x + x₀ ∈ Ω := fun x hx ↦ hρ₀Ω (by
    rw [mem_ball_iff_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp hx).trans_le hρρ)
  let τ : AnalyticMap D₂ (openModel Ω hΩ) := translate x₀ Metric.isOpen_ball hΩ htr
  have hτ : LocallyRingedSpace.IsOpenImmersion τ.toHom := isOpenImmersion_translate x₀ Metric.isOpen_ball hΩ htr
  -- the two maps agree
  have hcomp : Ψ.toHom ≫ τ.toHom = (j.toHom ≫ ι) ≫ r := by
    have hKj : IsKLinear ((j.toHom ≫ ι) ≫ r) := by
      rw [isKLinear_iff_comp_toSpecField] at hK ⊢
      have h2 := (isKLinear_iff_comp_toSpecField _).mp j.isKLinear_toHom
      simp only [Category.assoc] at hK ⊢
      rw [hK, h2]
    rw [← AnalyticMap.toHom_comp]
    refine eq_of_coordPullback (τ.comp Ψ).isKLinear_toHom hKj fun y i ↦ ?_
    let y' : D.zeroSet := j.pointMap y
    have h1 : coordPullback ((j.toHom ≫ ι) ≫ r) y i = D₁.classOf y (c i) (hc i y (D.mem_U y')) := by
      have h2 : ((j.toHom).c.app _ ((ι ≫ r).c.app (op ⊤) ((openModel Ω hΩ).coord i))).1 ⟨y, trivial⟩ =
          j.fiberMap y (((ι ≫ r).c.app (op ⊤) ((openModel Ω hΩ).coord i)).1 ⟨y', trivial⟩) := rfl
      have h3 : ((ι ≫ r).c.app (op ⊤) ((openModel Ω hΩ).coord i)).1 ⟨y', trivial⟩ = D.classOf y' (c i) (hc i y' (D.mem_U y')) := hcoord y' i
      refine h2.trans ((congrArg (j.fiberMap y) h3).trans ?_)
      exact j.fiberMap_classOf y (c i) _
    have h4 : coordPullback (τ.comp Ψ).toHom y i = D₁.classOf y (fun z ↦ (Φ z + x₀) i)
        (((analyticAt_pi_iff.mp (han y.1 (mem_zeroSet_restrictU.mp y.2).2)) i).add analyticAt_const) :=
      (τ.comp Ψ).fiberMap_classOf y _ _
    rw [h1, h4]
    refine D₁.classOf_congr _ (Eventually.of_forall fun z ↦ ?_)
    change c i z - x₀ i + x₀ i = c i z
    rw [sub_add_cancel]
  -- the map of local rings
  have hΨinj : Function.Injective (Ψ.fiberMap a₁) := by
    have h1 : Function.Injective ((Ψ.toHom ≫ τ.toHom).stalkMap a₁).hom := by
      rw [hcomp]
      have h2 : ((j.toHom ≫ ι) ≫ r).stalkMap a₁ = r.stalkMap ((j.toHom ≫ ι).base a₁) ≫ (j.toHom ≫ ι).stalkMap a₁ := stalkMap_comp _ _ _
      have h3 : IsIso ((j.toHom ≫ ι).stalkMap a₁) := inferInstance
      have h4 : Function.Injective ((j.toHom ≫ ι).stalkMap a₁).hom :=
        (CategoryTheory.asIso ((j.toHom ≫ ι).stalkMap a₁)).commRingCatIsoToRingEquiv.injective
      rw [h2]
      exact h4.comp hinj
    have h2 : (Ψ.toHom ≫ τ.toHom).stalkMap a₁ = τ.toHom.stalkMap (Ψ.toHom.base a₁) ≫ Ψ.toHom.stalkMap a₁ := stalkMap_comp _ _ _
    have h3 : IsIso (τ.toHom.stalkMap (Ψ.toHom.base a₁)) := inferInstance
    have h4 : Function.Surjective (τ.toHom.stalkMap (Ψ.toHom.base a₁)).hom :=
      (CategoryTheory.asIso (τ.toHom.stalkMap (Ψ.toHom.base a₁))).commRingCatIsoToRingEquiv.surjective
    rw [h2] at h1
    have h5 : Function.Injective (Ψ.toHom.stalkMap a₁).hom := by
      have h6 : Function.Injective ((Ψ.toHom.stalkMap a₁).hom ∘ (τ.toHom.stalkMap (Ψ.toHom.base a₁)).hom) := h1
      intro s t hst
      obtain ⟨s', rfl⟩ := h4 s
      obtain ⟨t', rfl⟩ := h4 t
      exact congrArg _ (h6 hst)
    intro s t hst
    obtain ⟨s', rfl⟩ := (D₂.stalkIso (Ψ.pointMap a₁)).surjective s
    obtain ⟨t', rfl⟩ := (D₂.stalkIso (Ψ.pointMap a₁)).surjective t
    have h6 := (Ψ.stalkToFiber_stalkMap a₁ s').trans (hst.trans (Ψ.stalkToFiber_stalkMap a₁ t').symm)
    exact congrArg _ (h5 ((D₁.stalkIso a₁).injective h6))
  -- étale off a hypersurface
  obtain ⟨W', hW', δ₁, hδ₁, het⟩ := FiniteMapSheets.exists_etale_off_hypersurface Ψ hfinΨ (y₀ := a₁) (fun y hy ↦ Subtype.ext (hfib y.1 y.2 (by
    have h1 := congrArg Subtype.val hy
    exact h1.trans h0))) hΨinj 1 one_ne_zero
  let z₀ : D₂.zeroSet := Ψ.pointMap a₁
  have hz₀ : z₀.1 = 0 := h0
  have hδa : AnalyticAt ℂ (sectionFun δ₁) 0 := by
    have h1 := (analyticAt_sectionFun δ₁ z₀ hW').choose
    rwa [hz₀] at h1
  have hδne : ∃ᶠ z in 𝓝 (0 : Fin d → ℂ), sectionFun δ₁ z ≠ 0 := by
    intro h
    refine hδ₁ ((D₂.stalkIso z₀).injective ?_)
    obtain ⟨hf, hf'⟩ := analyticAt_sectionFun δ₁ z₀ hW'
    have h1 : D₂.stalkIso z₀ (D₂.toLocallyRingedSpace.presheaf.germ W' z₀ hW' δ₁) = δ₁.1 ⟨z₀, hW'⟩ := stalkIso_germ W' z₀ hW' δ₁
    refine h1.trans (hf'.trans (Eq.trans ?_ (map_zero _).symm))
    rw [← D₂.classOf_zero z₀]
    refine D₂.classOf_congr hf ?_
    rw [hz₀]
    exact h.mono fun z hz ↦ not_not.mp hz
  refine ⟨fun x ↦ sectionFun δ₁ (x - x₀), ?_, ?_, ?_⟩
  · refine AnalyticAt.comp (g := sectionFun δ₁) (f := fun x : Fin d → ℂ ↦ x - x₀) ?_ (analyticAt_id.sub analyticAt_const)
    rw [sub_self]
    exact hδa
  · have hadd : Tendsto (fun x : Fin d → ℂ ↦ x + x₀) (𝓝 0) (𝓝 x₀) := by
      have h1 : Continuous fun x : Fin d → ℂ ↦ x + x₀ := by fun_prop
      have h2 := h1.tendsto 0
      rwa [zero_add] at h2
    refine hadd.frequently (hδne.mono fun z hz ↦ ?_)
    change sectionFun δ₁ (z + x₀ - x₀) ≠ 0
    rw [add_sub_cancel_right]
    exact hz
  · have hemb : IsOpenEmbedding (j.toHom ≫ ι).base := (inferInstance : LocallyRingedSpace.IsOpenImmersion (j.toHom ≫ ι)).base_open
    have h1 : ∀ᶠ y in 𝓝 a₁, Ψ.pointMap y ∈ W' := Ψ.toHom.base.hom.continuous.continuousAt.eventually (W'.2.mem_nhds hW')
    have h2 : 𝓝 (ι.base a) = map (j.toHom ≫ ι).base (𝓝 a₁) := (hemb.map_nhds_eq a₁).symm
    rw [h2, eventually_map]
    filter_upwards [h1] with y hy hδy
    have h3 : (r.base ((j.toHom ≫ ι).base y) : (openModel Ω hΩ).zeroSet).1 - x₀ = (Ψ.pointMap y).1 := (hΦy (j.pointMap y)).symm
    rw [h3, sectionFun_apply δ₁ (Ψ.pointMap y) hy] at hδy
    have h4 : IsEtaleAt Ψ.toHom y := (het y hy hδy).2
    have h5 : IsEtaleAt ((j.toHom ≫ ι) ≫ r) y := hcomp ▸ h4.comp_isOpenImmersion τ.toHom
    exact IsEtaleAt.of_comp (j.toHom ≫ ι) r y h5

end Local

section BranchLocus

variable {d : ℕ} {Ω : Set (Fin d → ℂ)} {hΩ : IsOpen Ω} {W : LocallyRingedSpace.{0}} (r : W ⟶ (openModel Ω hΩ).toLocallyRingedSpace)

/-- The set of points over which a map is not étale. -/
def branchLocus : Set (Fin d → ℂ) := {x | ∃ w : W, (r.base w : (openModel Ω hΩ).zeroSet).1 = x ∧ ¬ IsEtaleAt r w}

lemma isOpenEmbedding_val_openModel : IsOpenEmbedding (Subtype.val : (openModel Ω hΩ).zeroSet → Fin d → ℂ) := by
  refine ⟨IsEmbedding.subtypeVal, ?_⟩
  have h2 : Set.range (Subtype.val : (openModel Ω hΩ).zeroSet → Fin d → ℂ) = Ω := by
    ext w
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2.1.2, fun hw ↦ ⟨⟨w, ⟨⟨trivial, hw⟩, fun i ↦ i.elim0⟩⟩, rfl⟩⟩
  rw [h2]
  exact hΩ

variable {r}

/-- A property that holds near all points of a fibre holds for all points over a neighbourhood. -/
lemma eventually_forall_fibre (hr : IsFiniteMap r) (x : (openModel Ω hΩ).zeroSet) {P : W → Prop} (h : ∀ w, r.base w = x → ∀ᶠ w' in 𝓝 w, P w') :
    ∀ᶠ y in 𝓝 x.1, ∀ w, (r.base w : (openModel Ω hΩ).zeroSet).1 = y → P w := by
  have h1 : IsClosedMap r.base := hr.1.isClosedMap
  have h2 : ∀ᶠ y in 𝓝 x, ∀ w, r.base w = y → P w := by
    have hO : IsOpen (interior {w | P w}) := isOpen_interior
    have h3 : IsOpen (r.base '' (interior {w | P w})ᶜ)ᶜ := (h1 _ hO.isClosed_compl).isOpen_compl
    have h4 : x ∈ (r.base '' (interior {w | P w})ᶜ)ᶜ := by
      rintro ⟨w, hw, hwx⟩
      exact hw (mem_interior_iff_mem_nhds.mpr (h w hwx))
    filter_upwards [h3.mem_nhds h4] with y hy w hw
    by_contra hP
    exact hy ⟨w, fun h ↦ hP (interior_subset h), hw⟩
  rw [← (isOpenEmbedding_val_openModel (hΩ := hΩ)).map_nhds_eq x, eventually_map]
  filter_upwards [h2] with y hy w hw
  exact hy w (Subtype.ext hw)

/-- The branch locus is closed. -/
lemma eventually_notMem_branchLocus (hr : IsFiniteMap r) {x : Fin d → ℂ} (hx : x ∈ Ω) (hxZ : x ∉ branchLocus r) : ∀ᶠ y in 𝓝 x, y ∉ branchLocus r := by
  let x' : (openModel Ω hΩ).zeroSet := ⟨x, ⟨⟨trivial, hx⟩, fun i ↦ i.elim0⟩⟩
  have h1 := eventually_forall_fibre hr x' (P := IsEtaleAt r) fun w hw ↦ by
    have h2 : IsEtaleAt r w := by
      by_contra hcon
      exact hxZ ⟨w, congrArg Subtype.val hw, hcon⟩
    exact (isOpen_isEtaleAt r).mem_nhds h2
  filter_upwards [h1] with y hy
  rintro ⟨w, hw, hw'⟩
  exact hw' (hy w hw)

/-- The branch locus lies in a hypersurface, near each point. -/
theorem exists_hypersurface_branchLocus (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (hr : IsFiniteMap r) (hn : IsNormalSpace W)
    (hinj : ∀ w, Function.Injective (r.stalkMap w).hom) {x : Fin d → ℂ} (hx : x ∈ Ω) :
    ∃ δ : (Fin d → ℂ) → ℂ, AnalyticAt ℂ δ x ∧ (∃ᶠ y in 𝓝 x, δ y ≠ 0) ∧ ∀ᶠ y in 𝓝 x, y ∈ branchLocus r → δ y = 0 := by
  classical
  let x' : (openModel Ω hΩ).zeroSet := ⟨x, ⟨⟨trivial, hx⟩, fun i ↦ i.elim0⟩⟩
  have hw (w : W) : ∃ δ : (Fin d → ℂ) → ℂ, r.base w = x' → AnalyticAt ℂ δ x ∧ (∃ᶠ y in 𝓝 x, δ y ≠ 0) ∧
      ∀ᶠ w' in 𝓝 w, δ (r.base w' : (openModel Ω hΩ).zeroSet).1 ≠ 0 → IsEtaleAt r w' := by
    by_cases hwx : r.base w = x'
    · have := (hn w).1
      obtain ⟨δ, h1, h2, h3⟩ := exists_etale_near hW hr.2 w (hinj w)
      rw [hwx] at h1 h2
      exact ⟨δ, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h ↦ (hwx h).elim⟩
  choose δ hδ using hw
  let J : Finset W := (hr.2 x').toFinset
  have hJ (w : W) : w ∈ J ↔ r.base w = x' := (hr.2 x').mem_toFinset
  refine ⟨fun y ↦ ∏ w ∈ J, δ w y, Finset.analyticAt_fun_prod _ fun w hw ↦ (hδ w ((hJ w).mp hw)).1, ?_, ?_⟩
  · -- a product of functions that are not identically zero
    have key : ∀ S : Finset W, S ⊆ J → ∃ᶠ y in 𝓝 x, ∏ w ∈ S, δ w y ≠ 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact fun _ ↦ (Eventually.of_forall fun y ↦ by simp).frequently
      | insert w S hwS ih =>
        intro hSJ
        have hSJ' : S ⊆ J := (Finset.subset_insert w S).trans hSJ
        obtain ⟨h1, h2, -⟩ := hδ w ((hJ w).mp (hSJ (Finset.mem_insert_self _ _)))
        have h3 : AnalyticAt ℂ (fun y ↦ ∏ w ∈ S, δ w y) x := Finset.analyticAt_fun_prod _ fun w hw ↦ (hδ w ((hJ w).mp (hSJ' hw))).1
        obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp (h1.eventually_analyticAt.and h3.eventually_analyticAt)
        -- on a small ball both functions are not zero on a dense set
        intro hcon
        have h4 : ∀ᶠ y in 𝓝 x, ∏ w ∈ insert w S, δ w y = 0 := hcon.mono fun y hy ↦ not_not.mp hy
        obtain ⟨R', hR', hRs'⟩ := Metric.mem_nhds_iff.mp (h4.and (Metric.ball_mem_nhds x hR))
        obtain ⟨y, hy, hyR⟩ := (h2.and_eventually (Metric.ball_mem_nhds x hR')).exists
        have hya : AnalyticAt ℂ (δ w) y := (hRs (hRs' hyR).2).1
        have h5 : ∀ᶠ y' in 𝓝 y, ∏ w ∈ S, δ w y' = 0 := by
          filter_upwards [hya.continuousAt.eventually_ne hy, Metric.isOpen_ball.mem_nhds hyR] with y' hy' hyR'
          have h6 := (hRs' hyR').1
          rw [Finset.prod_insert hwS] at h6
          exact (mul_eq_zero.mp h6).resolve_left hy'
        have h6 : AnalyticOnNhd ℂ (fun y ↦ ∏ w ∈ S, δ w y) (Metric.ball x R) := fun y' hy' ↦ (hRs hy').2
        have h7 := h6.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected (hRs' hyR).2 h5
        exact ih hSJ' (by filter_upwards [Metric.ball_mem_nhds x hR] with y' hy' using not_not.mpr (h7 hy'))
    exact key J subset_rfl
  · have h1 := eventually_forall_fibre hr x' (P := fun w ↦ (∏ w' ∈ J, δ w' (r.base w : (openModel Ω hΩ).zeroSet).1) ≠ 0 → IsEtaleAt r w) fun w hw ↦ by
      filter_upwards [(hδ w hw).2.2] with w' hw' hne
      exact hw' (Finset.prod_ne_zero_iff.mp hne w ((hJ w).mpr hw))
    filter_upwards [h1] with y hy
    rintro ⟨w, hw, hw'⟩
    by_contra hne
    refine hw' (hy w hw ?_)
    rw [hw]
    exact hne

end BranchLocus

end SGA.SGA1.ExposeXII
