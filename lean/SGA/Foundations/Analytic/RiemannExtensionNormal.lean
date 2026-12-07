/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticSpacePoints
import SGA.Foundations.Analytic.WeaklyHolomorphicLocalModel

/-!
# Riemann's extension theorem on normal analytic spaces

Let `X` be an analytic space over `ℂ`.

* `germ_eq_zero_of_eventually_not_isUnit`: if the local ring at `y` is reduced, a section of `𝒪_X` whose values near `y` are zero has
  germ zero at `y`.
* `eventually_frequently_isUnit`: if the local ring at `x` is a domain and the germ of `f` at `x` is not zero, the set where the value of
  `f` is not zero is dense near `x`.
* `exists_extension_of_monic`: let `X` be reduced, and let the local ring at `x` be an integrally closed domain. A section of `𝒪_X` on the
  set where the value of `f` is not zero, that satisfies a monic equation with coefficients in `𝒪_X` near `x`, extends to a
  neighbourhood of `x`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter

namespace AnalyticGeometry

open LocalModelData

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} (hX : IsAnalyticSpaceOver ℂ X s)

include hX in
/-- If the local ring at `y` is reduced, a section whose values near `y` are zero has germ zero at `y`. -/
theorem germ_eq_zero_of_eventually_not_isUnit {M : Opens X} (t : X.presheaf.obj (op M)) (y : X) (hy : y ∈ M)
    [IsReduced (X.presheaf.stalk y)]
    (h : ∀ᶠ y' in 𝓝 y, ∀ hy' : y' ∈ M, ¬ IsUnit (X.presheaf.germ M y' hy' t)) : X.presheaf.germ M y hy t = 0 := by
  obtain ⟨n, D, ι, d, c, hc, hιW, hι, rfl, -, hac⟩ := hX.exists_chart_sections hy (κ := Unit) fun _ ↦ t
  have hemb : IsOpenEmbedding ι.base := hι.base_open
  have h₁ : ∀ᶠ z in 𝓝 d, c () (z : D.zeroSet) = 0 := by
    have h₂ : ∀ᶠ z in 𝓝 d, ∀ hz : ι.base z ∈ M, ¬ IsUnit (X.presheaf.germ M (ι.base z) hz t) := by
      rw [← hemb.map_nhds_eq d, eventually_map] at h
      exact h
    filter_upwards [h₂] with z hz
    have h₃ := hz (hιW z)
    rw [isUnit_germ_iff ι z M (hιW z) t, hac () z, evalFiber_classOf, not_not] at h₃
    exact h₃
  have hnil := D.isNilpotent_classOf_of_eventually_eq_zero d (c ()) (hc () d (D.mem_U d)) h₁
  have e : chartStalkEquiv ι d (X.presheaf.germ M (ι.base d) hy t) = D.classOf d (c ()) (hc () d (D.mem_U d)) :=
    (chartStalkEquiv_germ ι d M hy t).trans (hac () d)
  rw [← e] at hnil
  obtain ⟨N, hN⟩ := hnil
  rw [← map_pow] at hN
  have hN' : X.presheaf.germ M (ι.base d) hy t ^ N = 0 :=
    (chartStalkEquiv ι d).injective (hN.trans (map_zero _).symm)
  exact IsNilpotent.eq_zero ⟨N, hN'⟩

include hX in
/-- A section that has germ zero at the points of a dense subset is zero, if the local rings are reduced. -/
theorem germ_eq_zero_of_frequently {M : Opens X} (t : X.presheaf.obj (op M)) (hred : ∀ x : X, IsReduced (X.presheaf.stalk x))
    (h : ∀ y ∈ M, ∃ᶠ y' in 𝓝 y, ∃ hy' : y' ∈ M, X.presheaf.germ M y' hy' t = 0) (y : X) (hy : y ∈ M) :
    X.presheaf.germ M y hy t = 0 := by
  have := hred y
  refine germ_eq_zero_of_eventually_not_isUnit hX t y hy ?_
  filter_upwards [M.isOpen.mem_nhds hy] with y' hy'M hy' hu
  have hb : y' ∈ X.toRingedSpace.basicOpen t := (X.toRingedSpace.mem_basicOpen t y' hy').mpr hu
  obtain ⟨y'', ⟨hy'', h0⟩, hb''⟩ :=
    ((h y' hy').and_eventually ((X.toRingedSpace.basicOpen t).isOpen.mem_nhds hb)).exists
  have hu'' := (X.toRingedSpace.mem_basicOpen t y'' hy'').mp hb''
  change IsUnit (X.presheaf.germ M y'' hy'' t) at hu''
  rw [h0] at hu''
  exact not_isUnit_zero hu''

include hX in
/-- If the local ring at `x` is a domain and the germ of `f` at `x` is not zero, the set where the value of `f` is not zero is dense
near `x`. -/
theorem eventually_frequently_isUnit {N : Opens X} (f : X.presheaf.obj (op N)) (x : X) (hx : x ∈ N)
    [IsDomain (X.presheaf.stalk x)] (hf : X.presheaf.germ N x hx f ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ᶠ y' in 𝓝 y, ∃ hy' : y' ∈ N, IsUnit (X.presheaf.germ N y' hy' f) := by
  obtain ⟨n, D, ι, d, c, hc, hιW, hι, rfl, -, hac⟩ := hX.exists_chart_sections hx (κ := Unit) fun _ ↦ f
  have hdom : IsDomain (D.Fiber d) := isDomain_fiber ι d
  have hemb : IsOpenEmbedding ι.base := hι.base_open
  have e : chartStalkEquiv ι d (X.presheaf.germ N (ι.base d) hx f) = D.classOf d (c ()) (hc () d (D.mem_U d)) :=
    (chartStalkEquiv_germ ι d N hx f).trans (hac () d)
  have hc0 : D.classOf d (c ()) (hc () d (D.mem_U d)) ≠ 0 := fun h ↦
    hf ((chartStalkEquiv ι d).injective ((e.trans h).trans (map_zero _).symm))
  rw [← hemb.map_nhds_eq d, eventually_map]
  filter_upwards [D.eventually_frequently_ne_zero_of_isDomain d (hc () d (D.mem_U d)) hc0] with z hz
  rw [← hemb.map_nhds_eq z, frequently_map]
  refine hz.mono fun w hw ↦ ⟨hιW w, ?_⟩
  rw [isUnit_germ_iff ι w N (hιW w) f, hac () w, evalFiber_classOf]
  exact hw

include hX in
/-- **Riemann's extension theorem**: let `X` be a reduced analytic space over `ℂ`, and `x` a point whose local ring is an integrally
closed domain. Let `f` be a section near `x` whose germ at `x` is not zero, and `σ` a section on an open set `V` that contains the set
where the value of `f` is not zero. Assume that `σ` satisfies a monic equation there, with coefficients in `𝒪_X` near `x`. Then `σ`
extends to a neighbourhood of `x`. -/
theorem exists_extension_of_monic (hred : ∀ x : X, IsReduced (X.presheaf.stalk x)) (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)] {N : Opens X} (hxN : x ∈ N)
    (f : X.presheaf.obj (op N)) (hf : X.presheaf.germ N x hxN f ≠ 0) {V : Opens X}
    (hV : ∀ (y : X) (hy : y ∈ N), IsUnit (X.presheaf.germ N y hy f) → y ∈ V) (σ : X.presheaf.obj (op V))
    {m : ℕ} (c : Fin m → X.presheaf.obj (op N))
    (heq : ∀ (y : X) (hyN : y ∈ N) (hyV : y ∈ V), X.presheaf.germ V y hyV σ ^ m +
      ∑ i, X.presheaf.germ N y hyN (c i) * X.presheaf.germ V y hyV σ ^ (i : ℕ) = 0) :
    ∃ (N' : Opens X) (_ : N' ≤ N) (_ : x ∈ N') (r : X.presheaf.obj (op N')),
      ∀ (y : X) (hy : y ∈ N') (hyV : y ∈ V), X.presheaf.germ N' y hy r = X.presheaf.germ V y hyV σ := by
  classical
  obtain ⟨n, D, ι, d, a, ha, hιN, hι, rfl, -, hac⟩ := hX.exists_chart_sections hxN (κ := Option (Fin m))
    fun o ↦ o.elim f c
  have hemb : IsOpenEmbedding ι.base := hι.base_open
  have hdom : IsDomain (D.Fiber d) := isDomain_fiber ι d
  have hic : IsIntegrallyClosed (D.Fiber d) := IsIntegrallyClosed.of_equiv (chartStalkEquiv ι d)
  -- the function `f` in the chart
  let G : (Fin n → ℂ) → ℂ := a none
  have hG (z : D.zeroSet) : AnalyticAt ℂ G z := ha none z (D.mem_U z)
  have hfG (z : D.zeroSet) : chartStalkEquiv ι z (X.presheaf.germ N (ι.base z) (hιN z) f) = D.classOf z G (hG z) :=
    (chartStalkEquiv_germ ι z N (hιN z) f).trans (hac none z)
  have hG0 : D.classOf d G (hG d) ≠ 0 := fun h ↦
    hf ((chartStalkEquiv ι d).injective (((hfG d).trans h).trans (map_zero _).symm))
  have hGV (z : D.zeroSet) (hz : G z ≠ 0) : ι.base z ∈ V := by
    refine hV _ (hιN z) ?_
    rw [isUnit_germ_iff ι z N (hιN z) f]
    have e : (ι.c.app (op N) f).1 ⟨z, hιN z⟩ = D.classOf z G (hG z) := hac none z
    rw [e, evalFiber_classOf]
    exact hz
  -- the function `σ` in the chart
  let φ : D.zeroSet → ℂ := fun z ↦ if h : ι.base z ∈ V then D.evalFiber z ((ι.c.app (op V) σ).1 ⟨z, h⟩) else 0
  have hφ (z : D.zeroSet) (h : ι.base z ∈ V) :
      φ z = D.evalFiber z (chartStalkEquiv ι z (X.presheaf.germ V (ι.base z) h σ)) := by
    rw [chartStalkEquiv_germ ι z V h σ]
    exact dite_eq_left h
  have hφhol (z : D.zeroSet) (h : ι.base z ∈ V) : D.IsHolomorphicAt φ z := by
    obtain ⟨V', hzV', F, hF, hFV⟩ := exists_classOf_eq (D := D) (ι.c.app (op V) σ) ⟨z, h⟩
    refine ⟨F, (hF z hzV').eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt, ?_⟩
    have hm₁ : ∀ᶠ w in 𝓝 z, w ∈ V' := V'.isOpen.mem_nhds hzV'
    have hm₂ : ∀ᶠ w in 𝓝 z, ι.base w ∈ V := hemb.continuous.continuousAt.eventually (V.isOpen.mem_nhds h)
    filter_upwards [hm₁, hm₂] with w hw₁ hw₂
    have e : φ w = D.evalFiber w ((ι.c.app (op V) σ).1 ⟨w, hw₂⟩) := dite_eq_left hw₂
    rw [e, hFV w hw₂ hw₁, evalFiber_classOf]
  have hmonic : ∀ᶠ z in 𝓝 d, G (z : D.zeroSet) ≠ 0 →
      φ z ^ m + ∑ i : Fin m, a (some i) (z : D.zeroSet) * φ z ^ (i : ℕ) = 0 := by
    refine Eventually.of_forall fun z hz ↦ ?_
    have hzV := hGV z hz
    have e := congrArg (fun t ↦ D.evalFiber z (chartStalkEquiv ι z t)) (heq (ι.base z) (hιN z) hzV)
    simp only [map_add, map_pow, map_sum, map_mul, map_zero] at e
    rw [← hφ z hzV] at e
    refine Eq.trans ?_ e
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have e' : chartStalkEquiv ι z (X.presheaf.germ N (ι.base z) (hιN z) (c i)) =
        D.classOf z (a (some i)) (ha (some i) z (D.mem_U z)) :=
      (chartStalkEquiv_germ ι z N (hιN z) (c i)).trans (hac (some i) z)
    rw [e', evalFiber_classOf]
  obtain ⟨T, hT, hTφ⟩ := D.exists_extension d (hG d) hG0
    (Eventually.of_forall fun z hz ↦ hφhol z (hGV z hz)) (fun i ↦ a (some i))
    (fun i ↦ ha (some i) d (D.mem_U d)) hmonic
  -- the function `T` as a section of `𝒪_X` near `x`
  obtain ⟨N₀, hdN₀, r₀, hr₀⟩ := X.presheaf.exists_germ_eq ((chartStalkEquiv ι d).symm (D.classOf d T hT))
  obtain ⟨V₀, hdV₀, R, hR, hRV⟩ := exists_classOf_eq (D := D) (ι.c.app (op N₀) r₀) ⟨d, hdN₀⟩
  have hRT : D.classOf d (R - T) ((hR d hdV₀).sub hT) = 0 := by
    have e₁ : D.classOf d R (hR d hdV₀) = D.classOf d T hT := by
      rw [← hRV d hdN₀ hdV₀, ← chartStalkEquiv_germ ι d N₀ hdN₀ r₀, hr₀, RingEquiv.apply_symm_apply]
    rw [classOf, germOf_sub (hR d hdV₀) hT, map_sub]
    exact sub_eq_zero.mpr e₁
  -- a neighbourhood of `d` where everything holds
  have hall : ∀ᶠ z in 𝓝 d, (∃ h : ι.base z ∈ N₀, D.evalFiber z ((ι.c.app (op N₀) r₀).1 ⟨z, h⟩) = T z) ∧
      (G (z : D.zeroSet) ≠ 0 → φ z = T z) ∧ (∃ᶠ w in 𝓝 z, G (w : D.zeroSet) ≠ 0) ∧ AnalyticAt ℂ T (z : D.zeroSet) := by
    have hm₁ : ∀ᶠ z in 𝓝 d, z ∈ V₀ := V₀.isOpen.mem_nhds hdV₀
    have hm₂ : ∀ᶠ z in 𝓝 d, ι.base z ∈ N₀ := hemb.continuous.continuousAt.eventually (N₀.isOpen.mem_nhds hdN₀)
    filter_upwards [hm₁, hm₂, D.eventually_eq_zero_of_classOf d _ hRT, hTφ,
      D.eventually_frequently_ne_zero_of_isDomain d (hG d) hG0,
      continuous_subtype_val.continuousAt.eventually hT.eventually_analyticAt] with z hz₁ hz₂ hz₃ hz₄ hz₅ hz₆
    refine ⟨⟨hz₂, ?_⟩, hz₄, hz₅, hz₆⟩
    rw [hRV z hz₂ hz₁, evalFiber_classOf]
    exact sub_eq_zero.mp hz₃
  obtain ⟨S, hS, hSo, hdS⟩ := eventually_nhds_iff.mp hall
  let N' : Opens X := ⟨ι.base '' S, hemb.isOpenMap S hSo⟩
  have hN'N₀ : N' ≤ N₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hS z hz).1.choose
  have hN'N : N' ≤ N := by
    rintro _ ⟨z, -, rfl⟩
    exact hιN z
  -- `φ = T` on `S ∩ V`
  have hφT (z : D.zeroSet) (hz : z ∈ S) (hzV : ι.base z ∈ V) : φ z = T z := by
    obtain ⟨F, hF, hF'⟩ := hφhol z hzV
    have hcont : Tendsto (fun w : D.zeroSet ↦ F w - T w) (𝓝 z) (𝓝 (F z - T z)) :=
      ((hF.self_of_nhds.continuousAt.sub (hS z hz).2.2.2.continuousAt).comp
        continuous_subtype_val.continuousAt).tendsto
    have hfr : ∃ᶠ w in 𝓝 z, F (w : D.zeroSet) - T w = 0 := by
      refine ((hS z hz).2.2.1.and_eventually (hF'.and (hSo.mem_nhds hz))).mono fun w ⟨hw₁, hw₂, hw₃⟩ ↦ ?_
      rw [← hw₂, (hS w hw₃).2.1 hw₁, sub_self]
    have h0 : F z - T z = 0 := isClosed_singleton.mem_of_frequently_of_tendsto (s := {(0 : ℂ)}) hfr hcont
    rw [hF'.self_of_nhds]
    exact sub_eq_zero.mp h0
  refine ⟨N', hN'N, ⟨d, hdS, rfl⟩, X.presheaf.map (homOfLE hN'N₀).op r₀, fun y hy hyV ↦ ?_⟩
  have hyred := hred y
  let M : Opens X := N' ⊓ V
  let t : X.presheaf.obj (op M) := X.presheaf.map (homOfLE (inf_le_left.trans hN'N₀ : M ≤ N₀)).op r₀ -
    X.presheaf.map (homOfLE (inf_le_right : M ≤ V)).op σ
  have hgerm (y' : X) (hy' : y' ∈ M) : X.presheaf.germ M y' hy' t =
      X.presheaf.germ N₀ y' (hN'N₀ hy'.1) r₀ - X.presheaf.germ V y' hy'.2 σ := by
    rw [map_sub, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  have h0 : X.presheaf.germ M y ⟨hy, hyV⟩ t = 0 := by
    refine germ_eq_zero_of_eventually_not_isUnit hX t y ⟨hy, hyV⟩ (Eventually.of_forall fun y' hy' hu ↦ ?_)
    obtain ⟨⟨z, hz, rfl⟩, hzV⟩ := hy'
    have hu₁ := Eq.mp (congrArg IsUnit (hgerm (ι.base z) ⟨⟨z, hz, rfl⟩, hzV⟩)) hu
    have hu₂ := (hu₁.map (chartStalkEquiv ι z)).map (D.evalFiber z)
    obtain ⟨hzN₀, he⟩ := (hS z hz).1
    have e₁ : D.evalFiber z (chartStalkEquiv ι z (X.presheaf.germ N₀ (ι.base z) hzN₀ r₀)) = T z := by
      rw [chartStalkEquiv_germ ι z N₀ hzN₀ r₀]
      exact he
    have e₂ : D.evalFiber z (chartStalkEquiv ι z (X.presheaf.germ V (ι.base z) hzV σ)) = T z :=
      (hφ z hzV).symm.trans (hφT z hz hzV)
    rw [map_sub, map_sub, e₁, e₂, sub_self] at hu₂
    exact not_isUnit_zero hu₂
  have h1 := (hgerm y ⟨hy, hyV⟩).symm.trans h0
  rw [TopCat.Presheaf.germ_res_apply]
  exact sub_eq_zero.mp h1

end AnalyticGeometry
