/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.CoveringNullHomotopic
import SGA.SGA1.ExposeXII.NormalConnectedComplement
import SGA.SGA1.ExposeXII.OpenChart
import SGA.SGA1.ExposeXII.SinCovering

/-!
# SGA 1, XII.5.5: étale coverings and closed subsets of codimension two

Let `X` be a normal analytic space over `ℂ`, regular along a closed analytic subset `Y` of codimension at least two. Then every finite étale
covering of `X ∖ Y` extends to a normal finite covering of `X` (`nonempty_normalExtension_of_codimTwo`).

## Proof

The problem is local. Near a point of `Y` we choose coordinates `(w, z)` in which `Y` lies over the zeros of a function `g(z) ≠ 0`, and such
that `Y` does not meet a slice `w = w₀`. The part `g ≠ 0` of the complement of `Y` can be contracted in the complement: first move `w` to
`w₀`, then move `z` to a fixed point. So the covering is trivial (`exists_homeomorph_prod_of_nullHomotopic`), and a trivial covering extends.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section OpenModel

variable {n : ℕ} {B : Set (Fin n → ℂ)} (hB : IsOpen B)

/-- An open subset of `ℂⁿ` is normal. -/
lemma isNormalSpace_openModel : IsNormalSpace ((AffineSpace.model n).restrictU B hB).toLocallyRingedSpace :=
    fun (z : ((AffineSpace.model n).restrictU B hB).zeroSet) ↦ by
  let D := (AffineSpace.model n).restrictU B hB
  have hideal : D.ideal z (D.mem_U z) = ⊥ := by
    refine Ideal.span_eq_bot.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  let e : (analyticPresheaf ℂ (Fin n → ℂ)).stalk (z : Fin n → ℂ) ≃+* D.Fiber z :=
    ((RingEquiv.quotientBot _).symm.trans (Ideal.quotEquivOfEq hideal.symm))
  have : IsRegularLocalRing (D.Fiber z) := IsRegularLocalRing.of_ringEquiv e
  have : IsDomain (D.Fiber z) := inferInstance
  have : IsIntegrallyClosed (D.Fiber z) := inferInstance
  exact ⟨(D.stalkIso z).toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv (D.stalkIso z).symm⟩

variable {g : (Fin n → ℂ) → ℂ}

/-- The zeros of a holomorphic function that is not zero everywhere on a connected open set have no interior points. -/
lemma dense_ne_zero (hBc : IsPreconnected B) (hg : ∀ z ∈ B, AnalyticAt ℂ g z) (hne : ∃ z ∈ B, g z ≠ 0) {z : Fin n → ℂ}
    (hz : z ∈ B) : ∃ᶠ z' in 𝓝 z, g z' ≠ 0 := by
  intro h
  obtain ⟨z₁, hz₁, h₁⟩ := hne
  have h2 : ∀ᶠ z' in 𝓝 z, g z' = 0 := h.mono fun z' hz' ↦ not_not.mp hz'
  exact h₁ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hg hBc hz h2 hz₁)

include hB in
/-- The zeros of a holomorphic function do not disconnect a connected open set. -/
lemma isPreconnected_ne_zero (hBc : IsConnected B) (hg : ∀ z ∈ B, AnalyticAt ℂ g z) (hne : ∃ z ∈ B, g z ≠ 0) :
    IsPreconnected (B ∩ {z | g z ≠ 0}) := by
  let D := (AffineSpace.model n).restrictU B hB
  have hDB : D.zeroSet = B := by
    ext z
    exact ⟨fun h ↦ (LocalModelData.mem_zeroSet_restrictU.mp h).2,
      fun h ↦ LocalModelData.mem_zeroSet_restrictU.mpr ⟨AffineSpace.mem_zeroSet n z, h⟩⟩
  have hgD : ∀ z ∈ D.U, AnalyticAt ℂ g z := fun z hz ↦ hg z hz.2
  have hconn : ConnectedSpace D.zeroSet := isConnected_iff_connectedSpace.mp (by rw [hDB]; exact hBc)
  let Y : Set D.zeroSet := {p | g p.1 = 0}
  have hY : IsAnalyticSubset (X := D.toLocallyRingedSpace) Y := by
    intro x
    refine ⟨⊤, trivial, 1, fun _ ↦ D.globalSection g hgD, fun y hy ↦ ?_⟩
    have h1 := isUnit_germ_iff (𝟙 D.toLocallyRingedSpace) y ⊤ hy (D.globalSection g hgD)
    have h2 : D.evalFiber y (((𝟙 D.toLocallyRingedSpace : D.toLocallyRingedSpace ⟶ D.toLocallyRingedSpace).c.app (op ⊤)
        (D.globalSection g hgD)).1 ⟨y, hy⟩) = g (y : D.zeroSet).1 :=
      D.evalFiber_classOf y g (hgD _ (D.mem_U y))
    rw [h2] at h1
    constructor
    · intro hyY _ hu
      exact h1.mp hu hyY
    · intro h
      by_contra hcon
      exact h 0 (h1.mpr hcon)
  have hint : interior Y = ∅ := by
    rw [interior_eq_empty_iff_dense_compl]
    intro p
    rw [mem_closure_iff_frequently]
    have hpB : p.1 ∈ B := (LocalModelData.mem_zeroSet_restrictU.mp p.2).2
    have h1 := dense_ne_zero hBc.isPreconnected hg hne hpB
    rw [nhds_subtype_eq_comap, frequently_comap]
    refine (h1.and_eventually (hB.mem_nhds hpB)).mono fun z hz ↦ ?_
    exact ⟨⟨z, by rw [hDB]; exact hz.2⟩, rfl, hz.1⟩
  have hX : IsAnalyticSpaceOver ℂ D.toLocallyRingedSpace D.toSpecField := SinCovering.isAnalyticSpaceOver_localModel D
  have hconn' : ConnectedSpace D.toLocallyRingedSpace.toTopCat := hconn
  have h1 := isConnected_compl_of_isAnalyticSubset (X := D.toLocallyRingedSpace) hX (fun x ↦ (isNormalSpace_openModel hB x).1) hY hint
  have h2 : IsPreconnected ((fun p : D.zeroSet ↦ p.1) '' Yᶜ) := h1.isPreconnected.image _ continuous_subtype_val.continuousOn
  have h3 : (fun p : D.zeroSet ↦ p.1) '' Yᶜ = B ∩ {z | g z ≠ 0} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(LocalModelData.mem_zeroSet_restrictU.mp p.2).2, hp⟩
    · rintro ⟨hz, hgz⟩
      exact ⟨⟨z, by rw [hDB]; exact hz⟩, hgz, rfl⟩
  rwa [h3] at h2

end OpenModel

section Box

variable {m : ℕ}

lemma continuous_cons : Continuous fun q : ℂ × (Fin m → ℂ) ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → ℂ) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simpa using continuous_fst
  · simp only [Fin.cons_succ]
    exact (continuous_apply i).comp continuous_snd

lemma continuous_tail : Continuous fun z : Fin (m + 1) → ℂ ↦ (Fin.tail z : Fin m → ℂ) :=
  continuous_pi fun i ↦ continuous_apply i.succ

/-- The product of an open subset of `ℂ` and an open subset of `ℂᵐ`. -/
def box (A : Set ℂ) (B : Set (Fin m → ℂ)) : Set (Fin (m + 1) → ℂ) := {z | z 0 ∈ A ∧ Fin.tail z ∈ B}

lemma isOpen_box {A : Set ℂ} {B : Set (Fin m → ℂ)} (hA : IsOpen A) (hB : IsOpen B) : IsOpen (box A B) :=
  (hA.preimage (continuous_apply 0)).inter (hB.preimage continuous_tail)

lemma box_eq_image (A : Set ℂ) (B : Set (Fin m → ℂ)) :
    box A B = (fun q : ℂ × (Fin m → ℂ) ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → ℂ)) '' (A ×ˢ B) := by
  ext z
  constructor
  · intro hz
    exact ⟨(z 0, Fin.tail z), hz, Fin.cons_self_tail z⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨by simpa using hq.1, by simpa using hq.2⟩

lemma isPreconnected_box {A : Set ℂ} {B : Set (Fin m → ℂ)} (hA : IsPreconnected A) (hB : IsPreconnected B) :
    IsPreconnected (box A B) := by
  rw [box_eq_image]
  exact (hA.prod hB).image _ continuous_cons.continuousOn

end Box

section Topology

/-- A space with a local homeomorphism to a locally compact space is locally compact. -/
lemma weaklyLocallyCompactSpace_of_isLocalHomeomorph {E U : Type*} [TopologicalSpace E] [TopologicalSpace U] [LocallyCompactSpace U]
    {f : E → U} (hf : IsLocalHomeomorph f) : WeaklyLocallyCompactSpace E := ⟨fun e ↦ by
  obtain ⟨φ, he, rfl⟩ := hf e
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (φ.open_target.mem_nhds (φ.map_source he))
  refine ⟨φ.symm '' K, hKc.image_of_continuousOn (φ.continuousOn_symm.mono hKs), ?_⟩
  have h1 := φ.symm.image_mem_nhds (x := φ e) (φ.map_source he) hK
  rwa [φ.left_inv he] at h1⟩

variable {m : ℕ}

/-- Let `A ⊆ ℂ` and `B ⊆ ℂᵐ` be open and convex, and `T ⊆ A × B` open. Assume that the complement of `T` lies over the zeros of a holomorphic
function `g ≠ 0` on `B`, and that it does not meet a slice `w = w₀`. Then every covering of `T` with finite fibres is trivial. -/
theorem exists_homeomorph_prod_of_box {A : Set ℂ} {B : Set (Fin m → ℂ)} (hA : IsOpen A) (hAc : Convex ℝ A) (hB : IsOpen B)
    (hBc : Convex ℝ B) {g : (Fin m → ℂ) → ℂ} (hg : ∀ z ∈ B, AnalyticAt ℂ g z) (hne : ∃ z ∈ B, g z ≠ 0)
    {T : Set (Fin (m + 1) → ℂ)} (hT : IsOpen T) (hTs : T ⊆ box A B) (hTg : ∀ z ∈ box A B, g (Fin.tail z) ≠ 0 → z ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ A) (hTw : ∀ z ∈ B, (Fin.cons w₀ z : Fin (m + 1) → ℂ) ∈ T) {E : Type*} [TopologicalSpace E] [T2Space E]
    {p : E → T} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    ∃ (F : Set E) (_ : Finite F) (Φ : T × F → E), (letI : TopologicalSpace F := ⊥; IsHomeomorph Φ) ∧ ∀ u i, p (Φ (u, i)) = u := by
  obtain ⟨b, hb, hgb⟩ := hne
  have hAcon : IsConnected A := ⟨⟨w₀, hw₀⟩, hAc.isPreconnected⟩
  have hBcon : IsConnected B := ⟨⟨b, hb⟩, hBc.isPreconnected⟩
  let Ω : Set T := {u | g (Fin.tail u.1) ≠ 0}
  have htailB (u : T) : Fin.tail u.1 ∈ B := (hTs u.2).2
  have hgc : ContinuousOn g B := fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt
  have hΩ : IsOpen Ω := by
    have h1 : Continuous fun u : T ↦ g (Fin.tail u.1) :=
      hgc.comp_continuous (continuous_tail.comp continuous_subtype_val) htailB
    exact isOpen_ne_fun h1 continuous_const
  -- the trace of `Ω` on small boxes is connected
  have htrace {A₁ : Set ℂ} {B₁ : Set (Fin m → ℂ)} (hA₁ : IsPreconnected A₁) (hB₁ : IsOpen B₁) (hB₁c : IsConnected B₁) (hB₁B : B₁ ⊆ B)
      (hsub : box A₁ B₁ ⊆ box A B) : IsPreconnected (Subtype.val ⁻¹' box A₁ B₁ ∩ Ω) := by
    have hne₁ : ∃ z ∈ B₁, g z ≠ 0 := by
      obtain ⟨z₁, hz₁⟩ := hB₁c.nonempty
      have h1 := dense_ne_zero hBcon.isPreconnected hg ⟨b, hb, hgb⟩ (hB₁B hz₁)
      obtain ⟨z, hz, hzB⟩ := (h1.and_eventually (hB₁.mem_nhds hz₁)).exists
      exact ⟨z, hzB, hz⟩
    have h2 := isPreconnected_box hA₁ (isPreconnected_ne_zero hB₁ hB₁c (fun z hz ↦ hg z (hB₁B hz)) hne₁)
    have h3 : (Subtype.val : T → Fin (m + 1) → ℂ) '' (Subtype.val ⁻¹' box A₁ B₁ ∩ Ω) = box A₁ (B₁ ∩ {z | g z ≠ 0}) := by
      ext z
      constructor
      · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
        exact ⟨hu.1, hu.2, hu'⟩
      · rintro ⟨hz0, hzB, hzg⟩
        have hzbox : z ∈ box A₁ B₁ := ⟨hz0, hzB⟩
        exact ⟨⟨z, hTg z (hsub hzbox) hzg⟩, ⟨hzbox, hzg⟩, rfl⟩
    rw [← h3] at h2
    exact (IsInducing.subtypeVal.isPreconnected_image).mp h2
  have hd : Dense Ω := by
    intro u
    rw [mem_closure_iff_frequently]
    have h1 := dense_ne_zero hBcon.isPreconnected hg ⟨b, hb, hgb⟩ (htailB u)
    have h2 : Tendsto (fun z : Fin m → ℂ ↦ (Fin.cons (u.1 0) z : Fin (m + 1) → ℂ)) (𝓝 (Fin.tail u.1)) (𝓝 u.1) := by
      have h3 : Continuous fun z : Fin m → ℂ ↦ (Fin.cons (u.1 0) z : Fin (m + 1) → ℂ) :=
        continuous_cons.comp (continuous_const.prodMk continuous_id)
      have h4 := h3.tendsto (Fin.tail u.1)
      rwa [Fin.cons_self_tail] at h4
    rw [nhds_subtype_eq_comap, frequently_comap]
    have h5 := h1.and_eventually (h2.eventually (hT.mem_nhds u.2))
    refine h2.frequently (h5.mono fun z hz ↦ ⟨⟨Fin.cons (u.1 0) z, hz.2⟩, rfl, ?_⟩)
    change g (Fin.tail (Fin.cons (u.1 0) z : Fin (m + 1) → ℂ)) ≠ 0
    rw [Fin.tail_cons]
    exact hz.1
  have hTcon : IsPreconnected T := by
    have h1 : IsPreconnected (Subtype.val ⁻¹' box A B ∩ Ω) := htrace hAcon.isPreconnected hB hBcon subset_rfl subset_rfl
    have h2 : (Subtype.val ⁻¹' box A B : Set T) = Set.univ := Set.eq_univ_of_forall fun u ↦ hTs u.2
    rw [h2, Set.univ_inter] at h1
    have h3 : IsPreconnected (Set.univ : Set T) := h1.subset_closure (Set.subset_univ _) fun u _ ↦ hd u
    have h4 := h3.image _ continuous_subtype_val.continuousOn
    rwa [Set.image_univ, Subtype.range_coe] at h4
  -- the base point
  have hqT : (Fin.cons w₀ b : Fin (m + 1) → ℂ) ∈ T := hTw b hb
  let q : T := ⟨Fin.cons w₀ b, hqT⟩
  have hqΩ : q ∈ Ω := by
    change g (Fin.tail (Fin.cons w₀ b : Fin (m + 1) → ℂ)) ≠ 0
    rwa [Fin.tail_cons]
  have hpath : IsPathConnected T := (hT.isConnected_iff_isPathConnected).mp ⟨⟨_, hqT⟩, hTcon⟩
  have hTpath : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp hpath
  have hTlc : LocallyCompactSpace T := hT.locallyCompactSpace
  have := weaklyLocallyCompactSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  -- small neighbourhoods
  have htr : ∀ u ∉ Ω, RiemannExtension.HasPreconnectedTraces Ω u := by
    intro u _ W hW
    obtain ⟨W', hW', hWW'⟩ := mem_nhds_subtype T u W |>.mp hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hW' ((isOpen_box hA hB).mem_nhds (hTs u.2)))
    have hboxball : box (Metric.ball (u.1 0) ε) (Metric.ball (Fin.tail u.1) ε) ⊆ Metric.ball u.1 ε := by
      intro z hz
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      have h1 := hz.1
      have h2 := hz.2
      rw [Metric.mem_ball] at h1 h2
      rw [dist_pi_lt_iff hε] at h2
      exact Fin.cases h1 h2
    refine ⟨Subtype.val ⁻¹' box (Metric.ball (u.1 0) ε) (Metric.ball (Fin.tail u.1) ε),
      (isOpen_box Metric.isOpen_ball Metric.isOpen_ball).preimage continuous_subtype_val,
      ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, fun x hx ↦ hWW' (hεW (hboxball hx)).1, ?_⟩
    have hsub : box (Metric.ball (u.1 0) ε) (Metric.ball (Fin.tail u.1) ε) ⊆ box A B := fun z hz ↦ (hεW (hboxball hz)).2
    refine htrace (convex_ball _ _).isPreconnected Metric.isOpen_ball
      ⟨⟨_, Metric.mem_ball_self hε⟩, (convex_ball _ _).isPreconnected⟩ (fun z hz ↦ ?_) hsub
    have h1 : (Fin.cons (u.1 0) z : Fin (m + 1) → ℂ) ∈ box A B := hsub ⟨by simpa using hε, by simpa using hz⟩
    simpa using h1.2
  -- the contraction
  let a : unitInterval → ℝ := fun t ↦ max 0 (2 * (t : ℝ) - 1)
  let a' : unitInterval → ℝ := fun t ↦ min 1 (2 * (t : ℝ))
  have ha (t) : 0 ≤ a t ∧ a t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (by have := t.2.2; linarith)⟩
  have ha' (t) : 0 ≤ a' t ∧ a' t ≤ 1 := ⟨le_min zero_le_one (by have := t.2.1; linarith), min_le_left _ _⟩
  let h (t : unitInterval) (z : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ :=
    Fin.cons (w₀ + (a t : ℂ) * (z 0 - w₀)) (b + (a' t) • (Fin.tail z - b))
  have hmemA (t) {z} (hz : z ∈ box A B) : w₀ + (a t : ℂ) * (z 0 - w₀) ∈ A := by
    have h1 := hAc.add_smul_sub_mem hw₀ hz.1 ⟨(ha t).1, (ha t).2⟩
    rwa [Complex.real_smul] at h1
  have hmemB (t) {z} (hz : z ∈ box A B) : b + (a' t) • (Fin.tail z - b) ∈ B :=
    hBc.add_smul_sub_mem hb hz.2 ⟨(ha' t).1, (ha' t).2⟩
  have hmemT (t : unitInterval) (u : Ω) : h t u.1.1 ∈ T := by
    rcases le_total (2 * (t : ℝ)) 1 with ht | ht
    · have h1 : a t = 0 := max_eq_left (by linarith)
      have h2 : h t u.1.1 = Fin.cons w₀ (b + (a' t) • (Fin.tail u.1.1 - b)) := by
        simp only [h, h1, Complex.ofReal_zero, zero_mul, add_zero]
      rw [h2]
      exact hTw _ (hmemB t (hTs u.1.2))
    · have h1 : a' t = 1 := min_eq_left ht
      have h2 : Fin.tail (h t u.1.1) = Fin.tail u.1.1 := by
        simp only [h, h1, one_smul, Fin.tail_cons, add_sub_cancel]
      refine hTg _ ⟨?_, ?_⟩ ?_
      · have h3 : h t u.1.1 0 = w₀ + (a t : ℂ) * (u.1.1 0 - w₀) := rfl
        rw [h3]
        exact hmemA t (hTs u.1.2)
      · rw [h2]
        exact htailB u.1
      · rw [h2]
        exact u.2
  have hcont : Continuous fun x : unitInterval × Ω ↦ h x.1 x.2.1.1 := by
    have hz : Continuous fun x : unitInterval × Ω ↦ (x.2.1.1 : Fin (m + 1) → ℂ) := by fun_prop
    have hac : Continuous fun x : unitInterval × Ω ↦ (a x.1 : ℂ) := by
      refine Complex.continuous_ofReal.comp ?_
      exact continuous_const.max (by fun_prop)
    have hac' : Continuous fun x : unitInterval × Ω ↦ a' x.1 := continuous_const.min (by fun_prop)
    refine continuous_cons.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_const.add (hac.mul (((continuous_apply 0).comp hz).sub continuous_const))
    · exact continuous_const.add (hac'.smul ((continuous_tail.comp hz).sub continuous_const))
  let H : C(unitInterval × Ω, T) := ⟨fun x ↦ ⟨h x.1 x.2.1.1, hmemT x.1 x.2⟩, hcont.subtype_mk _⟩
  refine exists_homeomorph_prod_of_nullHomotopic hp hfin hΩ hd htr q hqΩ H (fun z ↦ Subtype.ext ?_) (fun z ↦ Subtype.ext ?_)
    fun t ↦ Subtype.ext ?_
  · have h1 : a 0 = 0 := by simp [a]
    have h2 : a' 0 = 0 := by simp [a']
    change h 0 z.1.1 = Fin.cons w₀ b
    simp only [h, h1, h2, Complex.ofReal_zero, zero_mul, add_zero, zero_smul]
  · have h1 : a 1 = 1 := by simp [a]; norm_num
    have h2 : a' 1 = 1 := by simp [a']
    change h 1 z.1.1 = z.1.1
    simp only [h, h1, h2, Complex.ofReal_one, one_mul, one_smul, add_sub_cancel]
    exact Fin.cons_self_tail _
  · change h t (Fin.cons w₀ b) = Fin.cons w₀ b
    simp only [h, Fin.cons_zero, sub_self, mul_zero, add_zero, Fin.tail_cons, smul_zero]

end Topology

section Main

/-- A chart of `X` at `y` in which `Y` has codimension at least two: near `y`, the space `X` is an open subset of `ℂ × ℂᵐ` with coordinates
`(w, z)`; the subset `Y` lies over the zeros of a holomorphic function `g(z)` that is not zero everywhere; and `Y` does not contain the line
`z = z(y)` near `y`. (After a linear change of coordinates, every closed analytic subset of codimension at least two has such charts. This
is not proved here.) -/
structure CodimTwoChart {X : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (Y : Set X) (y : X) where
  m : ℕ
  V : Set (Fin (m + 1) → ℂ)
  isOpen_V : IsOpen V
  κ : ((AffineSpace.model (m + 1)).restrictU V isOpen_V).toLocallyRingedSpace ⟶ X
  isOpenImmersion : LocallyRingedSpace.IsOpenImmersion κ
  comp : κ ≫ s = ((AffineSpace.model (m + 1)).restrictU V isOpen_V).toSpecField
  c : Fin (m + 1) → ℂ
  mem_V : c ∈ V
  base_c : κ.base (openPoint c mem_V) = y
  g : (Fin m → ℂ) → ℂ
  analyticAt : AnalyticAt ℂ g (Fin.tail c)
  frequently_ne : ∃ᶠ z in 𝓝 (Fin.tail c), g z ≠ 0
  mem_imp : ∀ᶠ z in 𝓝 c, ∀ hz : z ∈ V, κ.base (openPoint z hz) ∈ Y → g (Fin.tail z) = 0
  frequently_notMem : ∃ᶠ w in 𝓝 (c 0), ∀ hz : (Fin.cons w (Fin.tail c) : Fin (m + 1) → ℂ) ∈ V, κ.base (openPoint _ hz) ∉ Y

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y : Set X}

/-- A trivial covering of the complement of `Y` extends. -/
lemma nonempty_normalExtension_of_homeomorph {X₁ U'₁ : LocallyRingedSpace.{0}} [T2Space X₁.toPresheafedSpace]
    {s₁ : X₁ ⟶ specField ℂ} (hX₁ : IsAnalyticSpaceOver ℂ X₁ s₁) (hn : IsNormalSpace X₁) {Y₁ : Set X₁} (hY₁ : IsClosed Y₁)
    (r₁ : U'₁ ⟶ X₁) (hl : IsLocalIsomorphism r₁) {F : Type} [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (Φ : {x : X₁ // x ∉ Y₁} × F → U'₁) (hΦ : IsHomeomorph Φ) (hΦr : ∀ x i, r₁.base (Φ (x, i)) = x.1) :
    Nonempty (NormalExtension s₁ r₁ hY₁) := by
  let p : C(X₁.toTopCat × F, X₁.toTopCat) := ⟨Prod.fst, continuous_fst⟩
  have hpfin : ∀ x, (p ⁻¹' {x}).Finite := fun x ↦ by
    have h1 : (p ⁻¹' {x}) = (fun i : F ↦ ((x, i) : X₁.toTopCat × F)) '' Set.univ := by
      ext ⟨x', i⟩
      constructor
      · rintro (rfl : x' = x)
        exact ⟨i, trivial, rfl⟩
      · rintro ⟨i', -, h⟩
        exact (congrArg Prod.fst h).symm
    rw [h1]
    exact Set.finite_univ.image _
  have hploc : IsLocalHomeomorph p := by
    refine IsLocalHomeomorph.mk _ fun x ↦ ?_
    have h2 : IsOpenEmbedding fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F) := by
      refine ⟨.of_comp (by fun_prop) continuous_fst .id, ?_⟩
      have h3 : Set.range (fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F)) = Prod.snd ⁻¹' {x.2} := by
        ext ⟨u, e⟩
        simp [eq_comm]
      rw [h3]
      exact (isOpen_discrete _).preimage continuous_snd
    have h4 : IsLocalHomeomorphOn p ((fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F)) '' Set.univ) :=
      IsLocalHomeomorphOn.of_comp_right (f := fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F))
        (Homeomorph.refl X₁.toTopCat).isLocalHomeomorph.isLocalHomeomorphOn h2.isLocalHomeomorph.isLocalHomeomorphOn
    obtain ⟨φ, hφ, hφ'⟩ := h4 x ⟨x.1, Set.mem_univ _, rfl⟩
    exact ⟨φ, hφ, fun y _ ↦ congrFun hφ' y⟩
  have hpclosed : IsClosedMap p := by
    have : CompactSpace F := Finite.compactSpace
    exact isClosedMap_fst_of_compactSpace
  let Z := ofLocalHomeomorph p
  let pZ : Z ⟶ X₁ := toBaseOfLocalHomeomorph p
  have hpZl : IsLocalIsomorphism pZ := isLocalIsomorphism_toBaseOfLocalHomeomorph hploc
  have hpZf : IsFiniteMap pZ := isFiniteMap_of_isClosedMap pZ hpclosed hpfin
  have hX2 : T2Space X₁.toTopCat := ‹T2Space X₁.toPresheafedSpace›
  -- the part over the complement
  let P := Z.restrict (partOver pZ hY₁).isOpenEmbedding
  let w : P → X₁.toTopCat × F := fun z ↦ (partOverι pZ hY₁).base z
  have hwc : Continuous w := (partOverι pZ hY₁).base.hom.continuous
  let Ψ : P → U'₁ := fun z ↦ Φ (⟨(w z).1, z.2⟩, (w z).2)
  have hΨr (z : P) : r₁.base (Ψ z) = (partOverι pZ hY₁ ≫ pZ).base z := hΦr _ _
  have hΨc : Continuous Ψ := by
    refine hΦ.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_fst.comp hwc).subtype_mk _
    · exact continuous_snd.comp hwc
  have hPl : IsLocalIsomorphism (partOverι pZ hY₁ ≫ pZ) := (isLocalIsomorphism_of_isOpenImmersion _).comp hpZl
  have hΨl : IsLocalHomeomorph Ψ := by
    refine IsLocalHomeomorph.of_comp (g := r₁.base) ?_ (LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hl) hΨc
    have h1 : ⇑r₁.base ∘ Ψ = ⇑(partOverι pZ hY₁ ≫ pZ).base := funext hΨr
    rw [h1]
    exact LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hPl
  have hΨinj : Function.Injective Ψ := by
    intro z z' h
    have h1 := hΦ.injective h
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h2) h3)
  have hΨsurj : Function.Surjective Ψ := by
    intro x
    obtain ⟨⟨u, i⟩, rfl⟩ := hΦ.surjective x
    exact ⟨⟨(u.1, i), u.2⟩, rfl⟩
  have hΨ : IsHomeomorph Ψ := ⟨hΨc, hΨl.isOpenMap, hΨinj, hΨsurj⟩
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hl
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hPl
  obtain ⟨e, he⟩ := exists_iso_of_homeomorph (partOverι pZ hY₁ ≫ pZ) r₁ (hΨ.homeomorph Ψ) hΨr
  exact ⟨
    { X' := Z
      p := pZ
      t2 := inferInstanceAs (T2Space (X₁.toTopCat × F))
      isAnalytic := hX₁.of_isLocalIsomorphism hpZl
      isNormal := hn.of_isLocalIsomorphism hpZl
      isFiniteCovering := ⟨hpZf, fun _ _ hY ↦ interior_preimage_of_isLocalIsomorphism hpZl hY⟩
      e := e
      e_comp := he }⟩

/-- XII.5.5: the local extension in a chart in which `Y` has codimension at least two. -/
theorem exists_local_extension_of_codimTwoChart (hY : IsClosed Y) {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY).isOpenEmbedding) (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) {y : X}
    (K : CodimTwoChart s Y y) :
    ∃ (X₁ U'₁ : LocallyRingedSpace.{0}) (ω : X₁ ⟶ X) (u : U'₁ ⟶ U') (r₁ : U'₁ ⟶ X₁) (hY₁ : IsClosed (ω.base ⁻¹' Y)),
      LocallyRingedSpace.IsOpenImmersion ω ∧ LocallyRingedSpace.IsOpenImmersion u ∧ y ∈ Set.range ω.base ∧
        r₁ ≫ ω = u ≫ r₀ ≫ partOverι (𝟙 X) hY ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY).base ⁻¹' Set.range ω.base ∧
        Nonempty (NormalExtension (ω ≫ s) r₁ hY₁) := by
  obtain ⟨m, V, hV, κ, hκ, hκs, c, hcV, hcy, g, hg, hgne, himp, hfreq⟩ := K
  -- the box
  obtain ⟨R, hR, hRV⟩ := Metric.nhds_basis_ball.mem_iff.mp (Filter.inter_mem (hV.mem_nhds hcV) himp)
  have htail : Tendsto (fun z : Fin (m + 1) → ℂ ↦ (Fin.tail z : Fin m → ℂ)) (𝓝 c) (𝓝 (Fin.tail c)) := continuous_tail.tendsto c
  obtain ⟨R', hR', hRg⟩ := Metric.nhds_basis_ball.mem_iff.mp hg.eventually_analyticAt
  obtain ⟨w₀, hw₀, hw₀R⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds (c 0) hR)).exists
  have hconsball {w : ℂ} {z : Fin m → ℂ} (hw : w ∈ Metric.ball (c 0) R) (hz : z ∈ Metric.ball (Fin.tail c) R) :
      (Fin.cons w z : Fin (m + 1) → ℂ) ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_pi_lt_iff hR] at hz ⊢
    exact Fin.cases (by simpa using hw) (fun i ↦ by rw [Fin.cons_succ]; exact hz i)
  -- the slice `w = w₀` does not meet `Y`, after shrinking
  have hslice : ∀ᶠ z in 𝓝 (Fin.tail c), ∀ hz : (Fin.cons w₀ z : Fin (m + 1) → ℂ) ∈ V, κ.base (openPoint _ hz) ∉ Y := by
    have hcV' : (Fin.cons w₀ (Fin.tail c) : Fin (m + 1) → ℂ) ∈ V := (hRV (hconsball hw₀R (Metric.mem_ball_self hR))).1
    have h1 : IsOpen (κ.base ⁻¹' Yᶜ) := hY.isOpen_compl.preimage κ.base.hom.continuous
    obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp h1
    have h2 : (Fin.cons w₀ (Fin.tail c) : Fin (m + 1) → ℂ) ∈ O := by
      have h3 : openPoint (hV := hV) _ hcV' ∈ κ.base ⁻¹' Yᶜ := hw₀ hcV'
      rw [← he] at h3
      exact h3
    have h4 : Tendsto (fun z : Fin m → ℂ ↦ (Fin.cons w₀ z : Fin (m + 1) → ℂ)) (𝓝 (Fin.tail c)) (𝓝 (Fin.cons w₀ (Fin.tail c))) :=
      (continuous_cons.comp (continuous_const.prodMk continuous_id)).tendsto _
    filter_upwards [h4.eventually (hO.mem_nhds h2)] with z hz hzV
    have h5 : openPoint (hV := hV) _ hzV ∈ κ.base ⁻¹' Yᶜ := by
      rw [← he]
      exact hz
    exact h5
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem hslice (Filter.inter_mem (Metric.ball_mem_nhds (Fin.tail c) hR) (Metric.ball_mem_nhds (Fin.tail c) hR')))
  let A : Set ℂ := Metric.ball (c 0) R
  let B : Set (Fin m → ℂ) := Metric.ball (Fin.tail c) δ
  have hboxball : box A B ⊆ Metric.ball c R := fun z hz ↦ by
    have h1 := hconsball hz.1 (hδs hz.2).2.1
    rwa [Fin.cons_self_tail] at h1
  have hboxV : box A B ⊆ V := fun z hz ↦ (hRV (hboxball hz)).1
  have hbox : IsOpen (box A B) := isOpen_box Metric.isOpen_ball Metric.isOpen_ball
  have hcbox : c ∈ box A B := ⟨Metric.mem_ball_self hR, Metric.mem_ball_self hδ⟩
  let K₀ : OpenChart s y := ⟨m + 1, V, hV, κ, hκ, hκs, c, hcV, hcy⟩
  obtain ⟨ω, hω, hωs, hωb⟩ := K₀.exists_shrink hbox hboxV
  let X₁ := ((AffineSpace.model (m + 1)).restrictU (box A B) hbox).toLocallyRingedSpace
  have hY₁ : IsClosed (ω.base ⁻¹' Y) := hY.preimage ω.base.hom.continuous
  have hωX₁ (x : X₁) : (x : ((AffineSpace.model (m + 1)).restrictU (box A B) hbox).zeroSet).1 ∈ box A B :=
    (LocalModelData.mem_zeroSet_restrictU.mp x.2).2
  have hωx (x : X₁) : ω.base x = κ.base (openPoint (hV := hV) _ (hboxV (hωX₁ x))) := hωb _ (hωX₁ x)
  have hX₁T2 : T2Space X₁.toPresheafedSpace :=
    inferInstanceAs (T2Space ((AffineSpace.model (m + 1)).restrictU (box A B) hbox).zeroSet)
  -- the covering over the box
  let ω₀ := partOverι (𝟙 X) hY
  let WU : Opens U' := ⟨(r₀ ≫ ω₀).base ⁻¹' Set.range ω.base, hω.base_open.isOpen_range.preimage (r₀ ≫ ω₀).base.hom.continuous⟩
  let U'₁ := U'.restrict WU.isOpenEmbedding
  let u : U'₁ ⟶ U' := U'.ofRestrict WU.isOpenEmbedding
  have hu : Set.range u.base = (r₀ ≫ ω₀).base ⁻¹' Set.range ω.base := TopologicalSpace.Opens.set_range_inclusion' WU
  have hr₁r : Set.range (u ≫ r₀ ≫ ω₀).base ⊆ Set.range ω.base := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let r₁ := LocallyRingedSpace.IsOpenImmersion.lift ω (u ≫ r₀ ≫ ω₀) hr₁r
  have hr₁ : r₁ ≫ ω = u ≫ r₀ ≫ ω₀ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₁l : IsLocalIsomorphism r₁ := by
    refine isLocalIsomorphism_of_comp r₁ ω ?_
    rw [hr₁]
    exact (isLocalIsomorphism_of_isOpenImmersion u).comp (hl.comp (isLocalIsomorphism_of_isOpenImmersion ω₀))
  have hr₁Y (t : U'₁) : ω.base (r₁.base t) ∉ Y := by
    have h1 : ω.base (r₁.base t) = ω₀.base (r₀.base (u.base t)) := base_congr hr₁ t
    rw [h1]
    exact (r₀.base (u.base t)).2
  have hU'₁T2 : T2Space U'₁.toTopCat := t2Space_restrict WU
  -- the base of the covering, in coordinates
  let T : Set (Fin (m + 1) → ℂ) := {z | ∃ hz : z ∈ box A B, ω.base (openPoint z hz) ∉ Y}
  let θ : {x : X₁ // ω.base x ∉ Y} ≃ₜ T :=
    { toFun := fun x ↦ ⟨(x.1 : ((AffineSpace.model (m + 1)).restrictU (box A B) hbox).zeroSet).1, hωX₁ x.1, x.2⟩
      invFun := fun z ↦ ⟨openPoint z.1 z.2.choose, z.2.choose_spec⟩
      left_inv := fun x ↦ rfl
      right_inv := fun z ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hTo : IsOpen T := by
    have h1 : IsOpen (ω.base ⁻¹' Yᶜ) := hY.isOpen_compl.preimage ω.base.hom.continuous
    obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp h1
    have h2 : T = box A B ∩ O := by
      ext z
      constructor
      · rintro ⟨hz, hzY⟩
        have h3 : openPoint (hV := hbox) z hz ∈ ω.base ⁻¹' Yᶜ := hzY
        rw [← he] at h3
        exact ⟨hz, h3⟩
      · rintro ⟨hz, hzO⟩
        refine ⟨hz, ?_⟩
        have h3 : openPoint (hV := hbox) z hz ∈ ω.base ⁻¹' Yᶜ := by
          rw [← he]
          exact hzO
        exact h3
    rw [h2]
    exact hbox.inter hO
  -- the covering map
  let X₁Y := X₁.restrict (partOver (𝟙 X₁) hY₁).isOpenEmbedding
  let ω₁ := partOverι (𝟙 X₁) hY₁
  have hω₁ : Set.range ω₁.base = (ω.base ⁻¹' Y)ᶜ := range_partOverι hY₁ (𝟙 X₁)
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY (𝟙 X)
  have hmr : Set.range (ω₁ ≫ ω).base ⊆ Set.range ω₀.base := by
    rw [hω₀]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let μ := LocallyRingedSpace.IsOpenImmersion.lift ω₀ (ω₁ ≫ ω) hmr
  have hμ : μ ≫ ω₀ = ω₁ ≫ ω := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hμo : LocallyRingedSpace.IsOpenImmersion μ := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hr₂r : Set.range r₁.base ⊆ Set.range ω₁.base := by
    rw [hω₁]
    rintro _ ⟨t, rfl⟩
    exact hr₁Y t
  let r₂ := LocallyRingedSpace.IsOpenImmersion.lift ω₁ r₁ hr₂r
  have hr₂ : r₂ ≫ ω₁ = r₁ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₂μ : r₂ ≫ μ = u ≫ r₀ := by
    rw [← cancel_mono ω₀, Category.assoc, hμ, ← Category.assoc, hr₂, hr₁, Category.assoc]
  have hur : Set.range u.base = r₀.base ⁻¹' Set.range μ.base := by
    rw [hu]
    ext z
    constructor
    · rintro ⟨x, hx⟩
      have h1 : ω.base x ∉ Y := by
        have h2 : ω.base x = ω₀.base (r₀.base z) := hx
        rw [h2]
        exact (r₀.base z).2
      refine ⟨⟨x, h1⟩, ?_⟩
      have h3 : ω₀.base (μ.base ⟨x, h1⟩) = ω₀.base (r₀.base z) := (base_congr hμ _).trans hx
      exact Subtype.ext h3
    · rintro ⟨x, hx⟩
      refine ⟨ω₁.base x, ?_⟩
      have h1 : ω.base (ω₁.base x) = ω₀.base (μ.base x) := (base_congr hμ x).symm
      change ω.base (ω₁.base x) = ω₀.base (r₀.base z)
      rw [h1, hx]
  have hr₂f : IsFiniteMap r₂ := isFiniteMap_of_cartesian hr₀ μ u r₂ hr₂μ hur
  have hr₂l : IsLocalIsomorphism r₂ := isLocalIsomorphism_of_comp r₂ ω₁ (by rw [hr₂]; exact hr₁l)
  have hU'₁T2' : T2Space U'₁.toPresheafedSpace := hU'₁T2
  have hcov : IsCoveringMap r₂.base := isCoveringMap_of_isFiniteMap hr₂f hr₂l
  let θ' : X₁Y.toTopCat ≃ₜ T := θ
  have hcov' : IsCoveringMap (θ' ∘ r₂.base) := hcov.homeomorph_comp θ'
  have hfin' : ∀ x, ((θ' ∘ r₂.base) ⁻¹' {x}).Finite := fun x ↦ by
    refine (hr₂f.2 (θ'.symm x)).subset ?_
    intro t ht
    have h1 : θ' (r₂.base t) = x := ht
    change r₂.base t = θ'.symm x
    rw [← h1, Homeomorph.symm_apply_apply]
  obtain ⟨F, hF, Φ, hΦ, hΦp⟩ := exists_homeomorph_prod_of_box (A := A) (B := B) (g := g) (T := T) Metric.isOpen_ball
    (convex_ball _ _) Metric.isOpen_ball (convex_ball _ _) (fun z hz ↦ hRg (hδs hz).2.2)
    (by
      obtain ⟨z, hz, hzB⟩ := (hgne.and_eventually (Metric.ball_mem_nhds (Fin.tail c) hδ)).exists
      exact ⟨z, hzB, hz⟩) hTo (fun z hz ↦ hz.1)
    (fun z hz hgz ↦ ⟨hz, fun hzY ↦ hgz ((hRV (hboxball hz)).2 (hboxV hz) ((hωb z hz) ▸ hzY))⟩) (w₀ := w₀) hw₀R
    (fun z hz ↦ by
      have h1 : (Fin.cons w₀ z : Fin (m + 1) → ℂ) ∈ box A B :=
        ⟨by rw [Fin.cons_zero]; exact hw₀R, by rw [Fin.tail_cons]; exact hz⟩
      exact ⟨h1, fun hzY ↦ (hδs hz).1 (hboxV h1) ((hωb _ h1) ▸ hzY)⟩) hcov' hfin'
  let _ : TopologicalSpace F := ⊥
  have hFd : DiscreteTopology F := ⟨rfl⟩
  let Φ' : {x : X₁ // ω.base x ∉ Y} × F → U'₁ := fun x ↦ Φ (θ x.1, x.2)
  have hΦ' : IsHomeomorph Φ' := hΦ.comp (θ.prodCongr (Homeomorph.refl F)).isHomeomorph
  have hΦ'r (x i) : r₁.base (Φ' (x, i)) = x.1 := by
    have h1 : θ' (r₂.base (Φ' (x, i))) = θ x := hΦp (θ x) i
    have h2 : r₂.base (Φ' (x, i)) = θ'.symm (θ x) := by rw [← h1, Homeomorph.symm_apply_apply]
    have h3 : r₁.base (Φ' (x, i)) = ω₁.base (r₂.base (Φ' (x, i))) := (base_congr hr₂ _).symm
    rw [h3, h2]
    rfl
  have hX₁ : IsAnalyticSpaceOver ℂ X₁ (ω ≫ s) := by
    rw [hωs]
    exact SinCovering.isAnalyticSpaceOver_localModel _
  refine ⟨X₁, U'₁, ω, u, r₁, hY₁, hω, inferInstance, ⟨openPoint c hcbox, (hωb c hcbox).trans hcy⟩, hr₁, hu, ?_⟩
  exact nonempty_normalExtension_of_homeomorph hX₁ (isNormalSpace_openModel hbox) hY₁ r₁ hr₁l Φ' hΦ' hΦ'r

/-- **XII.5.5, codimension two, for étale coverings of spaces that are regular along `Y`.** Let `X` be a normal Hausdorff analytic space
over `ℂ` and `Y` a closed analytic subset with dense complement. Assume that every point of `Y` has a chart in which `X` is an open subset
of `ℂⁿ` and `Y` has codimension at least two. Then every finite étale covering of `X ∖ Y` extends to a normal finite covering of `X`.

Differences from SGA: `X` is regular along `Y`, and the covering is étale over all of `X ∖ Y`. SGA allows any normal finite covering. -/
theorem nonempty_normalExtension_of_codimTwo [T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s)
    (hn : IsNormalSpace X) (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ) (hK : ∀ y ∈ Y, Nonempty (CodimTwoChart s Y y))
    {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding) (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) :
    Nonempty (NormalExtension s (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) := by
  have hrl : IsLocalIsomorphism (r₀ ≫ partOverι (𝟙 X) hY.isClosed) := hl.comp (isLocalIsomorphism_of_isOpenImmersion _)
  refine nonempty_normalExtension_of_local hX hY hdense r₀ (hX.of_isLocalIsomorphism hrl) (hn.of_isLocalIsomorphism hrl)
    ⟨hr₀, fun Y₁ _ hY₁ ↦ interior_preimage_of_isLocalIsomorphism hl hY₁⟩ fun y hy ↦ ?_
  obtain ⟨K⟩ := hK y hy
  exact exists_local_extension_of_codimTwoChart hY.isClosed r₀ hr₀ hl K

end Main

end SGA.SGA1.ExposeXII
