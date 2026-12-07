/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pi
import SGA.Foundations.Analytic.Syzygy
import SGA.Foundations.Analytic.LocalModelCoordinates
import SGA.Foundations.CommAlg.Normal
import SGA.SGA1.ExposeXII.GrauertRemmert

/-!
# SGA 1, XII.5.5: the covering `T² = sin(1/z)` of the punctured disc

Let `X` be the unit disc with coordinate `z`, and let `U` be the disc without the origin. Let `U'` be the set of pairs `(z, T)` with
`z ∈ U` and `T² = sin(1/z)`. This file proves that `U'` is a normal analytic space and that the projection `U' ⟶ U` is open.

The next file, `SinCoveringNoExtension`, proves that `U'` does not extend to a finite covering of `X`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

namespace SinCovering

/-- The unit disc. -/
def disc : LocalModelData ℂ (Fin 1 → ℂ) where
  U := {z | ‖z 0‖ < 1}
  isOpen_U := isOpen_lt (continuous_apply 0).norm continuous_const
  k := 0
  f i := i.elim0
  analyticAt_f i := i.elim0

/-- The points where the coordinate is not zero. -/
def nonzero : Set (Fin 1 → ℂ) := {z | z 0 ≠ 0}

lemma isOpen_nonzero : IsOpen nonzero :=
  isOpen_ne_fun (continuous_apply 0) continuous_const

/-- The disc without the origin. -/
def puncturedDisc : LocalModelData ℂ (Fin 1 → ℂ) := disc.restrictU nonzero isOpen_nonzero

/-- The coefficients of the equation `T² - sin(1/z)`. -/
def coeff : Fin 2 → (Fin 1 → ℂ) → ℂ := ![fun z ↦ -Complex.sin (z 0)⁻¹, fun _ ↦ 0]

lemma analyticAt_coeff (k : Fin 2) (z : Fin 1 → ℂ) (hz : z ∈ puncturedDisc.U) : AnalyticAt ℂ (coeff k) z := by
  fin_cases k
  · have h : AnalyticAt ℂ (fun w : Fin 1 → ℂ ↦ w 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z
    exact (Complex.analyticAt_sin.comp (h.inv hz.2)).neg
  · exact analyticAt_const

/-- The space `T² = sin(1/z)` over the punctured disc. -/
def cover : LocalModelData ℂ (Option (Fin 1) → ℂ) := puncturedDisc.weierstrassModel coeff analyticAt_coeff

/-- The projection `(z, T) ↦ z` to the punctured disc. -/
def proj : LocalModelData.AnalyticMap cover puncturedDisc := puncturedDisc.weierstrassProjection coeff analyticAt_coeff

lemma weierstrassFun_coeff (x : Option (Fin 1) → ℂ) :
    weierstrassFun coeff x = x none ^ 2 - Complex.sin (x (some 0))⁻¹ := by
  simp [weierstrassFun, coeff, Fin.sum_univ_two, baseCoordinates, sub_eq_add_neg]

lemma mem_disc {z : Fin 1 → ℂ} : z ∈ disc.zeroSet ↔ ‖z 0‖ < 1 :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ i.elim0⟩⟩

lemma mem_puncturedDisc {z : Fin 1 → ℂ} : z ∈ puncturedDisc.zeroSet ↔ ‖z 0‖ < 1 ∧ z 0 ≠ 0 :=
  LocalModelData.mem_zeroSet_restrictU.trans (and_congr_left fun _ ↦ mem_disc)

lemma mem_cover {x : Option (Fin 1) → ℂ} :
    x ∈ cover.zeroSet ↔ (‖x (some 0)‖ < 1 ∧ x (some 0) ≠ 0) ∧ x none ^ 2 = Complex.sin (x (some 0))⁻¹ := by
  refine LocalModelData.mem_weierstrassModel_zeroSet.trans ?_
  rw [weierstrassFun_coeff, sub_eq_zero]
  exact and_congr_left fun _ ↦ mem_puncturedDisc

/-- The point `(z, T)` of the covering. -/
def point (z T : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (hT : T ^ 2 = Complex.sin z⁻¹) : cover.zeroSet :=
  ⟨fun o ↦ o.elim T fun _ ↦ z, mem_cover.mpr ⟨⟨hz, hz0⟩, hT⟩⟩

/-! ### Normality -/

/-- If the germ of `f` at `x` is in the square of the maximal ideal, then the derivative of `f` at `x` is zero. -/
lemma fderiv_eq_zero_of_mem_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f : E → ℂ} (hf : AnalyticAt ℂ f x)
    (h : germOf f hf ∈ IsLocalRing.maximalIdeal ((analyticPresheaf ℂ E).stalk x) ^ 2) : fderiv ℂ f x = 0 := by
  have key : ∀ a ∈ IsLocalRing.maximalIdeal ((analyticPresheaf ℂ E).stalk x) ^ 2,
      ∃ (g : E → ℂ) (hg : AnalyticAt ℂ g x), germOf g hg = a ∧ fderiv ℂ g x = 0 := by
    intro a ha
    rw [pow_two] at ha
    refine Submodule.mul_induction_on ha (fun p hp q hq ↦ ?_) fun p q hp hq ↦ ?_
    · obtain ⟨F, hF, rfl⟩ := exists_germOf_eq p
      obtain ⟨G, hG, rfl⟩ := exists_germOf_eq q
      have hF0 : F x = 0 := by simpa using (mem_maximalIdeal_stalk_iff _).mp hp
      have hG0 : G x = 0 := by simpa using (mem_maximalIdeal_stalk_iff _).mp hq
      refine ⟨F * G, hF.mul hG, germOf_mul hF hG, ?_⟩
      rw [fderiv_mul hF.differentiableAt hG.differentiableAt, hF0, hG0, zero_smul, zero_smul, add_zero]
    · obtain ⟨F, hF, rfl, hF'⟩ := hp
      obtain ⟨G, hG, rfl, hG'⟩ := hq
      refine ⟨F + G, hF.add hG, germOf_add hF hG, ?_⟩
      rw [fderiv_add hF.differentiableAt hG.differentiableAt, hF', hG', add_zero]
  obtain ⟨g, hg, e, h0⟩ := key _ h
  rw [← h0]
  exact ((germOf_eq_germOf_iff hg hf).mp e).symm.fderiv_eq

/-- The two partial derivatives of `T² - sin(1/z)` have no common zero on the covering. -/
lemma fderiv_ne_zero (y : cover.zeroSet) (h : AnalyticAt ℂ (weierstrassFun coeff) (y : Option (Fin 1) → ℂ)) :
    fderiv ℂ (weierstrassFun coeff) (y : Option (Fin 1) → ℂ) ≠ 0 := by
  intro h0
  obtain ⟨⟨-, hz⟩, hT⟩ := mem_cover.mp y.2
  set x : Option (Fin 1) → ℂ := y.1 with hx
  -- the derivative along each coordinate is zero
  have hpartial (o : Option (Fin 1)) : HasDerivAt (fun t ↦ weierstrassFun coeff (Function.update x o t)) 0 (x o) := by
    have h₁ : HasFDerivAt (weierstrassFun coeff) (0 : (Option (Fin 1) → ℂ) →L[ℂ] ℂ) (Function.update x o (x o)) := by
      rw [Function.update_eq_self, ← h0]
      exact h.differentiableAt.hasFDerivAt
    have h₂ := h₁.comp_hasDerivAt (x o) (hasDerivAt_update x o (x o))
    exact h₂
  -- `T = 0`
  have hT0 : x none = 0 := by
    have h₁ : HasDerivAt (fun t : ℂ ↦ t ^ 2 - Complex.sin (x (some 0))⁻¹) (2 * x none) (x none) := by
      simpa using (hasDerivAt_pow 2 (x none)).sub_const (Complex.sin (x (some 0))⁻¹)
    have h₂ := hpartial none
    simp only [weierstrassFun_coeff, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne] at h₂
    simpa using h₁.unique h₂
  -- `cos(1/z) = 0`
  have hcos : Complex.cos (x (some 0))⁻¹ = 0 := by
    have h₁ : HasDerivAt (fun t : ℂ ↦ x none ^ 2 - Complex.sin t⁻¹)
        (-(Complex.cos (x (some 0))⁻¹ * -(x (some 0) ^ 2)⁻¹)) (x (some 0)) :=
      ((Complex.hasDerivAt_sin _).comp _ (hasDerivAt_inv hz)).const_sub _
    have h₂ := hpartial (some 0)
    simp only [weierstrassFun_coeff, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne] at h₂
    simpa [hz] using h₁.unique h₂
  have hsin : Complex.sin (x (some 0))⁻¹ = 0 := by rw [← hT, hT0, zero_pow two_ne_zero]
  have := Complex.sin_sq_add_cos_sq (x (some 0))⁻¹
  rw [hsin, hcos] at this
  simp at this

lemma isRegularLocalRing_fiber (y : cover.zeroSet) : IsRegularLocalRing (cover.Fiber y) := by
  have han : AnalyticAt ℂ (weierstrassFun coeff) (y : Option (Fin 1) → ℂ) :=
    cover.analyticAt_f ⟨0, Nat.succ_pos _⟩ y (cover.mem_U y)
  have hideal : cover.ideal y (cover.mem_U y) = Ideal.span {germOf (weierstrassFun coeff) han} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact Ideal.subset_span rfl
      | succ i => exact Fin.elim0 (α := False) i |>.elim
    · rintro _ rfl
      exact Ideal.subset_span ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
  have hmem : germOf (weierstrassFun coeff) han ∈
      IsLocalRing.maximalIdeal ((analyticPresheaf ℂ (Option (Fin 1) → ℂ)).stalk (y : Option (Fin 1) → ℂ)) := by
    rw [mem_maximalIdeal_stalk_iff, evalStalk_germOf]
    exact cover.f_eq_zero y ⟨0, Nat.succ_pos _⟩
  have hreg := (IsRegularLocalRing.quotient_span_singleton hmem
    fun h ↦ fderiv_ne_zero y han (fderiv_eq_zero_of_mem_sq han h)).2.1
  rw [← hideal] at hreg
  exact hreg

/-- The covering is normal. -/
lemma isNormalSpace_cover : IsNormalSpace cover.toLocallyRingedSpace := fun (y : cover.zeroSet) ↦ by
  have := isRegularLocalRing_fiber y
  have : IsDomain (cover.Fiber y) := inferInstance
  have : IsIntegrallyClosed (cover.Fiber y) := inferInstance
  exact ⟨(cover.stalkIso y).toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv (cover.stalkIso y).symm⟩

/-- The disc is normal. -/
lemma isNormalSpace_disc : IsNormalSpace disc.toLocallyRingedSpace := fun (z : disc.zeroSet) ↦ by
  have hideal : disc.ideal z (disc.mem_U z) = ⊥ := by
    refine Ideal.span_eq_bot.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  let e : (analyticPresheaf ℂ (Fin 1 → ℂ)).stalk (z : Fin 1 → ℂ) ≃+* disc.Fiber z :=
    ((RingEquiv.quotientBot _).symm.trans (Ideal.quotEquivOfEq hideal.symm))
  have : IsRegularLocalRing (disc.Fiber z) := IsRegularLocalRing.of_ringEquiv e
  have : IsDomain (disc.Fiber z) := inferInstance
  have : IsIntegrallyClosed (disc.Fiber z) := inferInstance
  exact ⟨(disc.stalkIso z).toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv (disc.stalkIso z).symm⟩

/-! ### The covering is an analytic space -/

lemma isAnalyticSpaceOver_localModel {σ : Type} [Fintype σ] (D : LocalModelData ℂ (σ → ℂ)) :
    IsAnalyticSpaceOver ℂ D.toLocallyRingedSpace D.toSpecField := by
  refine isAnalyticSpaceOver_of_forall_exists_isOpenImmersion fun x ↦ ?_
  let e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, D.reindex e, (D.reindexMap e).toHom, ?_, ?_, ?_⟩
  · have : (D.reindexMap e).toHom = (D.reindexIso e).hom := rfl
    rw [this]
    infer_instance
  · exact ⟨(D.reindexIso e).inv.base x, LocallyRingedSpace.iso_inv_base_hom_base_apply (D.reindexIso e) x⟩
  · exact (LocalModelData.isKLinear_iff_comp_toSpecField _).mp (D.reindexMap e).isKLinear_toHom

instance : T2Space cover.toLocallyRingedSpace.toPresheafedSpace :=
  inferInstanceAs (T2Space cover.zeroSet)

instance : T2Space disc.toLocallyRingedSpace.toPresheafedSpace :=
  inferInstanceAs (T2Space disc.zeroSet)

/-! ### The projection is open -/

/-- The projection to the punctured disc is open: if `T₀² = sin(1/z₀)` and `z` is near `z₀`, then `sin(1/z)` has a square root near
`T₀`. -/
lemma isOpenMap_proj : IsOpenMap proj.pointMap := by
  rw [isOpenMap_iff_nhds_le]
  intro y N hN
  rw [mem_map] at hN
  obtain ⟨⟨hz1, hz0⟩, hT⟩ := mem_cover.mp y.2
  -- a box in `N`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hcont : ContinuousAt (fun w : puncturedDisc.zeroSet ↦ Complex.sin ((w : Fin 1 → ℂ) 0)⁻¹) (proj.pointMap y) := by
    refine Complex.continuous_sin.continuousAt.comp (ContinuousAt.inv₀ ?_ hz0)
    exact ((continuous_apply 0).comp continuous_subtype_val).continuousAt
  have h₁ : ∀ᶠ w : puncturedDisc.zeroSet in 𝓝 (proj.pointMap y), dist (Complex.sin ((w : Fin 1 → ℂ) 0)⁻¹)
      (Complex.sin ((proj.pointMap y : Fin 1 → ℂ) 0)⁻¹) < ε ^ 2 := hcont.eventually (Metric.ball_mem_nhds _ (pow_pos hε 2))
  have h₂ : ∀ᶠ w : puncturedDisc.zeroSet in 𝓝 (proj.pointMap y), dist w (proj.pointMap y) < ε := Metric.ball_mem_nhds _ hε
  filter_upwards [h₁, h₂] with w hw₁ hw₂
  obtain ⟨hw1, hw0⟩ := mem_puncturedDisc.mp w.2
  obtain ⟨T, hTw⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.sin ((w : Fin 1 → ℂ) 0)⁻¹) (n := 2) two_pos
  -- one of the roots `T`, `-T` is near `T₀`
  set T₀ : ℂ := (y : Option (Fin 1) → ℂ) none with hT₀
  have hprod : ‖T - T₀‖ * ‖-T - T₀‖ < ε * ε := by
    rw [← norm_mul]
    have e : (T - T₀) * (-T - T₀) = -(Complex.sin ((w : Fin 1 → ℂ) 0)⁻¹ - Complex.sin ((proj.pointMap y : Fin 1 → ℂ) 0)⁻¹) := by
      have hT' : T₀ ^ 2 = Complex.sin ((proj.pointMap y : Fin 1 → ℂ) 0)⁻¹ := hT
      rw [← hTw, ← hT']
      ring
    rw [e, norm_neg, ← dist_eq_norm, ← pow_two]
    exact hw₁
  obtain ⟨T', hT'w, hT'⟩ : ∃ T' : ℂ, T' ^ 2 = Complex.sin ((w : Fin 1 → ℂ) 0)⁻¹ ∧ ‖T' - T₀‖ < ε := by
    by_cases h : ‖T - T₀‖ < ε
    · exact ⟨T, hTw, h⟩
    · refine ⟨-T, by rw [neg_sq, hTw], ?_⟩
      by_contra h'
      exact hprod.not_ge (mul_le_mul (not_lt.mp h) (not_lt.mp h') hε.le (norm_nonneg _))
  let y' : cover.zeroSet := point _ T' hw1 hw0 hT'w
  have hy' : y' ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
    rintro (_ | i)
    · rw [dist_eq_norm]
      exact hT'
    · have : i = 0 := Subsingleton.elim _ _
      subst this
      exact ((dist_pi_lt_iff hε).mp (Subtype.dist_eq w _ ▸ hw₂)) 0
  have hpy' : proj.pointMap y' = w := by
    refine Subtype.ext (funext fun i ↦ ?_)
    have : i = 0 := Subsingleton.elim _ _
    subst this
    rfl
  rw [← hpy']
  exact hball hy'

end SinCovering

end SGA.SGA1.ExposeXII
