/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GrauertRemmertComparison
import SGA.SGA1.ExposeXII.LocalParametrizationProof

/-!
# XII.5.4: the theorem of Grauert and Remmert

* `grauertRemmertHypersurfaceStatement`: a finite étale covering of the complement of a hypersurface in an open subset of `ℂᵈ` extends to a normal
  finite covering of the open subset.
* `grauertRemmertStatement`: **XII.5.4**, the theorem of Grauert and Remmert.
* `grauertRemmert_existsUnique`: existence and uniqueness in one statement.

SGA uses resolution of singularities. This proof does not. The steps are these.

1. Near a point of the hypersurface, choose coordinates `(z, w)` in which the hypersurface lies in the zeros of a squarefree monic polynomial in `w`
   (`HypersurfaceCoordinates.exists_coordinates`).
2. There the covering is, off a larger hypersurface, the set of roots of a monic polynomial with holomorphic coefficients
   (`SheetSeparation.exists_polynomial_of_covering`).
3. The normalization of the zeros of this polynomial is the extension (`nonempty_normalExtension_of_polynomial`).
4. Local extensions glue (`nonempty_normalExtension_of_local`).
5. The general case follows by local parametrization (`grauertRemmertStatement_of_hypersurface`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

open SquarefreeFamily SheetSeparation FiniteModel

/-- A covering with finite fibres over a connected space: all fibres have the same number of points. -/
lemma exists_card_fiber {B U : Type*} [TopologicalSpace B] [TopologicalSpace U] [PreconnectedSpace B] {p : U → B} (hp : IsCoveringMap p)
    (hfin : ∀ b, (p ⁻¹' {b}).Finite) : ∃ m : ℕ, ∀ b, Nonempty (Fin m ≃ p ⁻¹' {b}) := by
  have hloc : IsLocallyConstant fun b ↦ Nat.card (p ⁻¹' {b}) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun b ↦ hp.eventually_card_fiber_eq b
  by_cases hB : Nonempty B
  · obtain ⟨b₀⟩ := hB
    refine ⟨Nat.card (p ⁻¹' {b₀}), fun b ↦ ?_⟩
    have hf : Finite (p ⁻¹' {b}) := hfin b
    exact ⟨(Finite.equivFinOfCardEq (hloc.apply_eq_of_preconnectedSpace b b₀)).symm⟩
  · exact ⟨0, fun b ↦ (hB ⟨b⟩).elim⟩

section Box

variable {d e n : ℕ} (v₀ : Fin d → ℂ) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ)

/-- The affine change of coordinates. -/
def chg : (Fin d → ℂ) ≃ₜ (Fin e → ℂ) × ℂ := (Homeomorph.subRight v₀).trans A.toHomeomorph

lemma chg_apply (v : Fin d → ℂ) : chg v₀ A v = A (v - v₀) := rfl

lemma chg_self : chg v₀ A v₀ = 0 := by rw [chg_apply, sub_self, map_zero]

lemma differentiable_chg : Differentiable ℂ (chg v₀ A) :=
  (A : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ).differentiable.comp (differentiable_id.sub_const v₀)

lemma convex_chg {S : Set ((Fin e → ℂ) × ℂ)} (hS : Convex ℝ S) : Convex ℝ (chg v₀ A ⁻¹' S) := by
  intro x hx y hy s t hs ht hst
  have h1 : chg v₀ A (s • x + t • y) = s • chg v₀ A x + t • chg v₀ A y := by
    have h2 : s • x + t • y - v₀ = s • (x - v₀) + t • (y - v₀) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    rw [chg_apply, h2, map_add, chg_apply, chg_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (A : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ).map_smul_of_tower s _
    · exact (A : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ).map_smul_of_tower t _
  change chg v₀ A (s • x + t • y) ∈ S
  rw [h1]
  exact hS hx hy hs ht hst

/-- A box in `ℂᵉ × ℂ`. -/
def prodBox (ρ ε : ℝ) : Set ((Fin e → ℂ) × ℂ) := Metric.ball 0 ρ ×ˢ Metric.ball 0 ε

lemma isOpen_prodBox (ρ ε : ℝ) : IsOpen (prodBox (e := e) ρ ε) := Metric.isOpen_ball.prod Metric.isOpen_ball

lemma convex_prodBox (ρ ε : ℝ) : Convex ℝ (prodBox (e := e) ρ ε) := (convex_ball _ _).prod (convex_ball _ _)

lemma zero_mem_prodBox {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) : (0 : (Fin e → ℂ) × ℂ) ∈ prodBox ρ ε :=
  ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hε⟩

variable {v₀ A} {c : (Fin e → ℂ) → Fin n → ℂ} {ρ ε : ℝ}

/-- A function on `ℂᵉ × ℂ` that is differentiable on an open set is analytic in the old coordinates. -/
lemma analyticAt_comp_chg {S : Set ((Fin e → ℂ) × ℂ)} (hS : IsOpen S) {f : (Fin e → ℂ) × ℂ → ℂ} (hf : DifferentiableOn ℂ f S)
    {v : Fin d → ℂ} (hv : chg v₀ A v ∈ S) : AnalyticAt ℂ (fun v ↦ f (chg v₀ A v)) v :=
  analyticAt_of_differentiableOn (hS.preimage (chg v₀ A).continuous)
    (hf.comp (differentiable_chg v₀ A).differentiableOn fun _ h ↦ h) hv

lemma differentiableOn_eval (hcd : DifferentiableOn ℂ c (Metric.ball 0 ρ)) :
    DifferentiableOn ℂ (fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) (prodBox ρ ε) := by
  have h1 : (fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) = fun x ↦ x.2 ^ n + ∑ k, c x.1 k * x.2 ^ (k : ℕ) := by
    funext x
    rw [poly, eval_add, eval_pow, eval_X, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [h1]
  have h2 : DifferentiableOn ℂ (fun x : (Fin e → ℂ) × ℂ ↦ c x.1) (prodBox ρ ε) :=
    hcd.comp differentiable_fst.differentiableOn fun x hx ↦ hx.1
  refine (differentiable_snd.pow n).differentiableOn.add (DifferentiableOn.fun_sum fun k _ ↦ ?_)
  exact (differentiableOn_pi.mp h2 k).mul (differentiable_snd.pow _).differentiableOn

/-- The complement of the zeros of the polynomial in a box is connected. -/
lemma preconnectedSpace_complement (hρ : 0 < ρ) (hε : 0 < ε) (hcd : DifferentiableOn ℂ c (Metric.ball 0 ρ))
    (hroots : ∀ z ∈ Metric.ball 0 ρ, ∀ w, (poly (c z)).IsRoot w → ‖w‖ < ε / 2) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ) :
    PreconnectedSpace (Complement (Metric.ball 0 ρ) c ε) := by
  let B : Set (Fin d → ℂ) := chg 0 A ⁻¹' prodBox ρ ε
  let g : (Fin d → ℂ) → ℂ := fun v ↦ (poly (c (chg 0 A v).1)).eval (chg 0 A v).2
  have hB : IsOpen B := (isOpen_prodBox ρ ε).preimage (chg 0 A).continuous
  have h0B : (0 : Fin d → ℂ) ∈ B := by
    change chg 0 A 0 ∈ prodBox ρ ε
    rw [chg_self]
    exact zero_mem_prodBox hρ hε
  have hBc : IsConnected B := ⟨⟨0, h0B⟩, (convex_chg 0 A (convex_prodBox ρ ε)).isPreconnected⟩
  have hg : ∀ z ∈ B, AnalyticAt ℂ g z := fun z hz ↦ analyticAt_comp_chg (isOpen_prodBox ρ ε) (differentiableOn_eval hcd) hz
  have hne : ∃ z ∈ B, g z ≠ 0 := by
    have hw : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨(chg 0 A).symm (0, ((ε / 2 : ℝ) : ℂ)), ?_, ?_⟩
    · change chg 0 A _ ∈ prodBox ρ ε
      rw [Homeomorph.apply_symm_apply]
      refine ⟨Metric.mem_ball_self hρ, ?_⟩
      rw [mem_ball_zero_iff, hw]
      linarith
    · change (poly (c (chg 0 A _).1)).eval (chg 0 A _).2 ≠ 0
      rw [Homeomorph.apply_symm_apply]
      intro h
      have h1 := hroots 0 (Metric.mem_ball_self hρ) _ h
      rw [hw] at h1
      exact lt_irrefl _ h1
  have hpre := isPreconnected_ne_zero hB hBc hg hne
  have himg := hpre.image _ (chg 0 A).continuous.continuousOn
  have heq : chg 0 A '' (B ∩ {z | g z ≠ 0}) =
      {v : (Fin e → ℂ) × ℂ | v.1 ∈ Metric.ball 0 ρ ∧ ‖v.2‖ < ε ∧ (poly (c v.1)).eval v.2 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨v, ⟨hv, hgv⟩, rfl⟩
      exact ⟨hv.1, mem_ball_zero_iff.mp hv.2, hgv⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(chg 0 A).symm x, ⟨?_, ?_⟩, Homeomorph.apply_symm_apply _ _⟩
      · change chg 0 A _ ∈ prodBox ρ ε
        rw [Homeomorph.apply_symm_apply]
        exact ⟨h1, mem_ball_zero_iff.mpr h2⟩
      · change (poly (c (chg 0 A _).1)).eval (chg 0 A _).2 ≠ 0
        rw [Homeomorph.apply_symm_apply]
        exact h3
  rw [heq] at himg
  exact isPreconnected_iff_preconnectedSpace.mp himg

variable {B U : Type} [TopologicalSpace B] [TopologicalSpace U] {j : B → Fin d → ℂ} {r : U → B}

/-- Step 2: in good coordinates, a finite covering is the set of roots of a polynomial, off a hypersurface. -/
theorem exists_polynomial_near (hj : IsOpenEmbedding j) (hr : IsCoveringMap r) (hfin : ∀ b, (r ⁻¹' {b}).Finite) (hρ : 0 < ρ) (hε : 0 < ε)
    (hcd : DifferentiableOn ℂ c (Metric.ball 0 ρ)) (hroots : ∀ z ∈ Metric.ball 0 ρ, ∀ w, (poly (c z)).IsRoot w → ‖w‖ < ε / 2)
    (hsep : ∃ z₀ ∈ Metric.ball 0 ρ, (poly (c z₀)).Separable)
    (hsub : ∀ v, chg v₀ A v ∈ prodBox ρ ε → (poly (c (chg v₀ A v).1)).eval (chg v₀ A v).2 ≠ 0 → v ∈ Set.range j) :
    ∃ (m : ℕ) (δ : (Fin d → ℂ) → ℂ) (a : (Fin d → ℂ) → Fin m → ℂ) (Θ : U → ℂ),
      (∀ v, chg v₀ A v ∈ prodBox ρ (ε / 2) → AnalyticAt ℂ δ v) ∧ (∀ k, ∀ v, chg v₀ A v ∈ prodBox ρ (ε / 2) → AnalyticAt ℂ (fun v ↦ a v k) v) ∧
      (∃ v, chg v₀ A v ∈ prodBox ρ (ε / 2) ∧ δ v ≠ 0) ∧ (∀ v, chg v₀ A v ∈ prodBox ρ (ε / 2) → δ v ≠ 0 → (poly (a v)).Separable) ∧
      (∀ u, chg v₀ A (j (r u)) ∈ prodBox ρ (ε / 2) → δ (j (r u)) ≠ 0 → ContinuousAt Θ u) ∧
      (∀ u, chg v₀ A (j (r u)) ∈ prodBox ρ (ε / 2) → δ (j (r u)) ≠ 0 → (poly (a (j (r u)))).IsRoot (Θ u)) ∧
      (∀ u u', chg v₀ A (j (r u)) ∈ prodBox ρ (ε / 2) → δ (j (r u)) ≠ 0 → r u = r u' → Θ u = Θ u' → u = u') ∧
      ∀ v, chg v₀ A v ∈ prodBox ρ (ε / 2) → δ v ≠ 0 → ∀ T, (poly (a v)).IsRoot T → ∃ u, j (r u) = v ∧ Θ u = T := by
  classical
  let Δ : Set (Fin e → ℂ) := Metric.ball 0 ρ
  -- the part of the base in the box, off the zeros of the polynomial
  let S : Set B := {b | chg v₀ A (j b) ∈ prodBox ρ ε ∧ (poly (c (chg v₀ A (j b)).1)).eval (chg v₀ A (j b)).2 ≠ 0}
  have hjc : Continuous fun b ↦ chg v₀ A (j b) := (chg v₀ A).continuous.comp hj.continuous
  have hevc : ContinuousOn (fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) (prodBox ρ ε) := (differentiableOn_eval hcd).continuousOn
  have hSo : IsOpen S := by
    have h1 : IsOpen (prodBox ρ ε ∩ (fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) ⁻¹' {0}ᶜ) :=
      hevc.isOpen_inter_preimage (isOpen_prodBox ρ ε) isOpen_compl_singleton
    exact h1.preimage hjc
  let h : S → Complement Δ c ε := fun b ↦ ⟨chg v₀ A (j b.1), b.2.1.1, mem_ball_zero_iff.mp b.2.1.2, b.2.2⟩
  have hhc : Continuous h := (hjc.comp continuous_subtype_val).subtype_mk _
  have hhb : Function.Bijective h := by
    constructor
    · intro b b' hbb
      exact Subtype.ext (hj.injective ((chg v₀ A).injective (congrArg Subtype.val hbb)))
    · rintro ⟨x, hx1, hx2, hx3⟩
      have hx : chg v₀ A ((chg v₀ A).symm x) = x := Homeomorph.apply_symm_apply _ _
      have hxb : x ∈ prodBox ρ ε := ⟨hx1, mem_ball_zero_iff.mpr hx2⟩
      obtain ⟨b, hb⟩ := hsub ((chg v₀ A).symm x) (by rw [hx]; exact hxb) (by rw [hx]; exact hx3)
      have hbx : chg v₀ A (j b) = x := by rw [hb, hx]
      refine ⟨⟨b, ?_⟩, Subtype.ext hbx⟩
      refine ⟨?_, ?_⟩
      · rw [hbx]
        exact hxb
      · rw [hbx]
        exact hx3
  have hho : IsOpenMap h := by
    have h1 : IsOpenMap fun b : S ↦ chg v₀ A (j b.1) := (chg v₀ A).isOpenMap.comp (hj.isOpenMap.comp hSo.isOpenMap_subtype_val)
    exact IsOpenMap.subtype_mk h1 _
  let H : S ≃ₜ Complement Δ c ε := (Equiv.ofBijective h hhb).toHomeomorphOfContinuousOpen hhc hho
  let p₀ : r ⁻¹' S → S := S.restrictPreimage r
  have hp₀ : IsCoveringMap p₀ := hr.restrictPreimage S
  let p : r ⁻¹' S → Complement Δ c ε := fun u ↦ H (p₀ u)
  have hp : IsCoveringMap p := hp₀.homeomorph_comp H
  have hpfin (y) : (p ⁻¹' {y}).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ((hfin (H.symm y).1).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨u, hu, rfl⟩
    have h1 : H (p₀ u) = y := hu
    have h2 : p₀ u = H.symm y := by rw [← h1, Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val h2
  have hconn : PreconnectedSpace (Complement Δ c ε) := preconnectedSpace_complement hρ hε hcd hroots A
  obtain ⟨m, hm⟩ := exists_card_fiber hp hpfin
  obtain ⟨z₀, hz₀, hz₀s⟩ := hsep
  obtain ⟨δ, a, Θ, hδ, ha, ⟨x₁, hx₁, hx₁δ⟩, hδs, hΘc, hΘr, hΘi, hΘs⟩ :=
    exists_polynomial_of_covering (Δ := Δ) Metric.isOpen_ball (convex_ball _ _) hcd hε hroots hz₀ hz₀s hp hm
  have hbox (x : (Fin e → ℂ) × ℂ) : x ∈ prodBox ρ (ε / 2) ↔ x ∈ halfBox Δ ε :=
    ⟨fun hx ↦ ⟨hx.1, mem_ball_zero_iff.mp hx.2⟩, fun hx ↦ ⟨hx.1, mem_ball_zero_iff.mpr hx.2⟩⟩
  have hboxeq : prodBox ρ (ε / 2) = halfBox Δ ε := Set.ext hbox
  have hbig {x : (Fin e → ℂ) × ℂ} (hx : x ∈ prodBox ρ (ε / 2)) : x ∈ prodBox ρ ε :=
    ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
  have hmemS (b : B) (hb : chg v₀ A (j b) ∈ prodBox ρ (ε / 2)) (hbδ : δ (chg v₀ A (j b)) ≠ 0) : b ∈ S :=
    ⟨hbig hb, (hδs _ ((hbox _).mp hb) hbδ).1⟩
  let Θ' : U → ℂ := fun u ↦ if hu : r u ∈ S then Θ ⟨u, hu⟩ else 0
  have hΘ' (u : U) (hu : r u ∈ S) : Θ' u = Θ ⟨u, hu⟩ := dite_eq_left hu
  have hUo : IsOpen (r ⁻¹' S) := hSo.preimage hr.continuous
  refine ⟨m, fun v ↦ δ (chg v₀ A v), fun v ↦ a (chg v₀ A v), Θ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv ↦ analyticAt_comp_chg (isOpen_prodBox _ _) (hboxeq ▸ hδ) hv
  · exact fun k v hv ↦ analyticAt_comp_chg (isOpen_prodBox _ _) (f := fun x ↦ a x k) (hboxeq ▸ ha k) hv
  · refine ⟨(chg v₀ A).symm x₁, ?_, ?_⟩
    · rw [Homeomorph.apply_symm_apply]
      exact (hbox _).mpr hx₁
    · change δ (chg v₀ A ((chg v₀ A).symm x₁)) ≠ 0
      rw [Homeomorph.apply_symm_apply]
      exact hx₁δ
  · exact fun v hv hvδ ↦ (hδs _ ((hbox _).mp hv) hvδ).2
  · intro u hu huδ
    have huS := hmemS (r u) hu huδ
    have h1 : ContinuousAt Θ ⟨u, huS⟩ := hΘc ⟨u, huS⟩ ((hbox _).mp hu) huδ
    have h2 : Θ = Θ' ∘ (Subtype.val : r ⁻¹' S → U) := funext fun x ↦ (hΘ' x.1 x.2).symm
    rw [h2] at h1
    exact hUo.isOpenEmbedding_subtypeVal.continuousAt_iff.mp h1
  · intro u hu huδ
    have huS := hmemS (r u) hu huδ
    rw [hΘ' u huS]
    exact hΘr ⟨u, huS⟩ ((hbox _).mp hu) huδ
  · intro u u' hu huδ huu hΘu
    have huS := hmemS (r u) hu huδ
    have huS' : r u' ∈ S := huu ▸ huS
    rw [hΘ' u huS, hΘ' u' huS'] at hΘu
    exact congrArg Subtype.val (hΘi ⟨u, huS⟩ ⟨u', huS'⟩ ((hbox _).mp hu) huδ (congrArg H (Subtype.ext huu)) hΘu)
  · intro v hv hvδ T hT
    obtain ⟨u, hu, huT⟩ := hΘs _ ((hbox _).mp hv) hvδ T hT
    refine ⟨u.1, (chg v₀ A).injective hu, ?_⟩
    rw [hΘ' u.1 u.2]
    exact huT

end Box

/-- A finite étale covering of the complement of `Y`, restricted to an open part of the base. -/
lemma exists_part_over {X X₀ U' : LocallyRingedSpace.{0}} {Y : Set X} [T2Space U'.toPresheafedSpace] (hY : IsClosed Y)
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY).isOpenEmbedding) (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) (ω : X₀ ⟶ X)
    [hω : LocallyRingedSpace.IsOpenImmersion ω] (hY₁ : IsClosed (ω.base ⁻¹' Y)) :
    ∃ (U'₁ : LocallyRingedSpace.{0}) (u : U'₁ ⟶ U') (r₁ : U'₁ ⟶ X₀.restrict (partOver (𝟙 X₀) hY₁).isOpenEmbedding),
      T2Space U'₁.toPresheafedSpace ∧ LocallyRingedSpace.IsOpenImmersion u ∧ IsFiniteMap r₁ ∧ IsLocalIsomorphism r₁ ∧
        (r₁ ≫ partOverι (𝟙 X₀) hY₁) ≫ ω = u ≫ r₀ ≫ partOverι (𝟙 X) hY ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY).base ⁻¹' Set.range ω.base := by
  let ω₀ := partOverι (𝟙 X) hY
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY (𝟙 X)
  let WU : Opens U' := ⟨(r₀ ≫ ω₀).base ⁻¹' Set.range ω.base, hω.base_open.isOpen_range.preimage (r₀ ≫ ω₀).base.hom.continuous⟩
  let U'₁ := U'.restrict WU.isOpenEmbedding
  let u : U'₁ ⟶ U' := U'.ofRestrict WU.isOpenEmbedding
  have hu : Set.range u.base = (r₀ ≫ ω₀).base ⁻¹' Set.range ω.base := TopologicalSpace.Opens.set_range_inclusion' WU
  have hU'₁2 : T2Space U'₁.toPresheafedSpace := t2Space_restrict WU
  let ω₁ := partOverι (𝟙 X₀) hY₁
  have hmr : Set.range (ω₁ ≫ ω).base ⊆ Set.range ω₀.base := by
    rw [hω₀]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let μ := LocallyRingedSpace.IsOpenImmersion.lift ω₀ (ω₁ ≫ ω) hmr
  have hμ : μ ≫ ω₀ = ω₁ ≫ ω := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hμo : LocallyRingedSpace.IsOpenImmersion μ := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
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
  have hr₁r : Set.range (u ≫ r₀).base ⊆ Set.range μ.base := by
    rintro _ ⟨t, rfl⟩
    have h1 : u.base t ∈ Set.range u.base := ⟨t, rfl⟩
    rw [hur] at h1
    exact h1
  let r₁ := LocallyRingedSpace.IsOpenImmersion.lift μ (u ≫ r₀) hr₁r
  have hr₁ : r₁ ≫ μ = u ≫ r₀ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  refine ⟨U'₁, u, r₁, hU'₁2, inferInstance, isFiniteMap_of_cartesian hr₀ μ u r₁ hr₁ hur, ?_, ?_, hu⟩
  · refine isLocalIsomorphism_of_comp r₁ μ ?_
    rw [hr₁]
    exact (isLocalIsomorphism_of_isOpenImmersion u).comp hl
  · rw [Category.assoc, ← hμ, ← Category.assoc, hr₁, Category.assoc]

/-- The inclusion of the complement of a closed subset of an open subset of `ℂᵈ` in `ℂᵈ`. -/
lemma isOpenEmbedding_part {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V) {Y : Set (openModel V hV).toLocallyRingedSpace} (hY : IsClosed Y) :
    IsOpenEmbedding (fun b : (openModel V hV).toLocallyRingedSpace.restrict (partOver (𝟙 _) hY).isOpenEmbedding ↦
      ((partOverι (𝟙 _) hY).base b).1) ∧
    ∀ x : (openModel V hV).zeroSet, x ∉ Y → x.1 ∈ Set.range fun b : (openModel V hV).toLocallyRingedSpace.restrict
      (partOver (𝟙 _) hY).isOpenEmbedding ↦ ((partOverι (𝟙 _) hY).base b).1 := by
  have hval : IsOpenEmbedding (Subtype.val : (openModel V hV).zeroSet → Fin d → ℂ) := by
    refine ⟨IsEmbedding.subtypeVal, ?_⟩
    have h2 : Set.range (Subtype.val : (openModel V hV).zeroSet → Fin d → ℂ) = V := by
      ext w
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2.1.2, fun hw ↦ ⟨⟨w, ⟨⟨trivial, hw⟩, fun i ↦ i.elim0⟩⟩, rfl⟩⟩
    rw [h2]
    exact hV
  refine ⟨hval.comp (inferInstance : LocallyRingedSpace.IsOpenImmersion
    (partOverι (𝟙 (openModel V hV).toLocallyRingedSpace) hY)).base_open, fun x hx ↦ ?_⟩
  have h1 : x ∈ Set.range (partOverι (𝟙 (openModel V hV).toLocallyRingedSpace) hY).base := by
    rw [range_partOverι hY (𝟙 _)]
    exact hx
  obtain ⟨b, hb⟩ := h1
  exact ⟨b, congrArg Subtype.val hb⟩

/-- **XII.5.4 for hypersurfaces in open subsets of `ℂᵈ`**: every finite étale covering of the complement extends to a normal finite covering. -/
theorem grauertRemmertHypersurfaceStatement : GrauertRemmertHypersurfaceStatement := by
  intro d V hV δ hδ hint U' r₀ hU'2 hr₀ hl
  let D := openModel V hV
  let X := D.toLocallyRingedSpace
  have hX : IsAnalyticSpaceOver ℂ X D.toSpecField := SinCovering.isAnalyticSpaceOver_localModel D
  have hXn : IsNormalSpace X := isNormalSpace_openModel hV
  have hX2 : T2Space X.toPresheafedSpace := inferInstanceAs (T2Space D.zeroSet)
  let Y : Set X := zeros hV δ
  have hY : IsAnalyticSubset Y := isAnalyticSubset_zeros hV hδ
  let ω₀ := partOverι (𝟙 X) hY.isClosed
  have hrl : IsLocalIsomorphism (r₀ ≫ ω₀) := hl.comp (isLocalIsomorphism_of_isOpenImmersion _)
  refine nonempty_normalExtension_of_local hX hY (interior_eq_empty_iff_dense_compl.mp hint) r₀ (hX.of_isLocalIsomorphism hrl)
    (hXn.of_isLocalIsomorphism hrl) ⟨hr₀, fun _ _ h ↦ interior_preimage_of_isLocalIsomorphism hl h⟩ fun y hy ↦ ?_
  -- coordinates
  let y' : D.zeroSet := y
  let v₀ : Fin d → ℂ := y'.1
  have hv₀V : v₀ ∈ V := y'.2.1.2
  have hne : ∃ᶠ v in 𝓝 v₀, δ v ≠ 0 := by
    intro h
    have h1 : ∀ᶠ v in 𝓝 v₀, δ v = 0 := h.mono fun v hv ↦ not_not.mp hv
    have h2 : ∀ᶠ x : D.zeroSet in 𝓝 y', δ x.1 = 0 := (continuous_subtype_val.tendsto y').eventually h1
    have h3 : y ∈ interior Y := mem_interior_iff_mem_nhds.mpr h2
    have h4 : interior Y = ∅ := hint
    rw [h4] at h3
    exact h3
  obtain ⟨e, n, A, c, ρ, ε, hρ, hε, hcd, hroots, hsep, hbox⟩ := HypersurfaceCoordinates.exists_coordinates hV hδ hv₀V hy hne
  have hbox' (v) (hv : chg v₀ A v ∈ prodBox ρ ε) : v ∈ V ∧ (δ v = 0 → (poly (c (chg v₀ A v).1)).eval (chg v₀ A v).2 = 0) :=
    hbox v hv.1 (mem_ball_zero_iff.mp hv.2)
  have hbig {x : (Fin e → ℂ) × ℂ} (hx : x ∈ prodBox ρ (ε / 2)) : x ∈ prodBox ρ ε :=
    ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
  -- the polynomial
  obtain ⟨hjo, hjr⟩ := isOpenEmbedding_part hV hY.isClosed
  have hsub (v) (hv : chg v₀ A v ∈ prodBox ρ ε) (hv0 : (poly (c (chg v₀ A v).1)).eval (chg v₀ A v).2 ≠ 0) :
      v ∈ Set.range fun b : X.restrict (partOver (𝟙 _) hY.isClosed).isOpenEmbedding ↦ (ω₀.base b).1 :=
    hjr ⟨v, ⟨⟨trivial, (hbox' v hv).1⟩, fun i ↦ i.elim0⟩⟩ fun h ↦ hv0 ((hbox' v hv).2 h)
  obtain ⟨m, δ₂, a, Θ, hδ₂, ha, ⟨v₁, hv₁, hv₁δ⟩, hδ₂s, hΘc, hΘr, hΘi, hΘs⟩ :=
    exists_polynomial_near hjo (isCoveringMap_of_isFiniteMap hr₀ hl) hr₀.2 hρ hε hcd hroots hsep hsub
  -- the normalization
  let V₁ : Set (Fin d → ℂ) := chg v₀ A ⁻¹' prodBox ρ (ε / 2)
  have hV₁o : IsOpen V₁ := (isOpen_prodBox _ _).preimage (chg v₀ A).continuous
  have hv₀V₁ : v₀ ∈ V₁ := by
    change chg v₀ A v₀ ∈ prodBox ρ (ε / 2)
    rw [chg_self]
    exact zero_mem_prodBox hρ (by positivity)
  have hV₁c : IsPreconnected V₁ := (convex_chg v₀ A (convex_prodBox _ _)).isPreconnected
  have hfreq : ∃ᶠ v in 𝓝 v₀, δ₂ v ≠ 0 := dense_ne_zero (B := V₁) (g := δ₂) hV₁c hδ₂ ⟨v₁, hv₁, hv₁δ⟩ hv₀V₁
  obtain ⟨R, hR, hRV, ⟨N⟩⟩ := FiniteModel.exists_normalization hV₁o hv₀V₁ ha
    ((hfreq.and_eventually (hV₁o.mem_nhds hv₀V₁)).mono fun v hv ↦ hδ₂s v hv.2 hv.1)
  have hRV' : Metric.ball v₀ R ⊆ V := fun v hv ↦ (hbox' v (hbig (hRV hv))).1
  -- the smaller ball
  let D₁ := openModel (Metric.ball v₀ R) Metric.isOpen_ball
  let Ω : AnalyticMap D₁ D := inclusionLE (AffineSpace.model d) hV Metric.isOpen_ball hRV'
  let ω : D₁.toLocallyRingedSpace ⟶ X := Ω.toHom
  have hω : LocallyRingedSpace.IsOpenImmersion ω := isOpenImmersion_inclusionLE (AffineSpace.model d) hV Metric.isOpen_ball hRV'
  have hωs : ω ≫ D.toSpecField = D₁.toSpecField := (isKLinear_iff_comp_toSpecField _).mp Ω.isKLinear_toHom
  have hωv (x : D₁.zeroSet) : (ω.base x : D.zeroSet).1 = x.1 := rfl
  have hY₁ : IsAnalyticSubset (ω.base ⁻¹' Y) := isAnalyticSubset_preimage ω hY
  obtain ⟨U'₁, u, r₁, hU'₁2, huo, hr₁f, hr₁l, hr₁, hur⟩ := exists_part_over hY.isClosed r₀ hr₀ hl ω hY₁.isClosed
  refine ⟨D₁.toLocallyRingedSpace, U'₁, ω, u, r₁ ≫ partOverι (𝟙 _) hY₁.isClosed, hY₁.isClosed, hω, huo, ?_, hr₁, hur, ?_⟩
  · exact ⟨(⟨v₀, ⟨⟨trivial, Metric.mem_ball_self hR⟩, fun i ↦ i.elim0⟩⟩ : D₁.zeroSet), rfl⟩
  rw [hωs]
  have hr₁v (t : U'₁) : ((r₁ ≫ partOverι (𝟙 _) hY₁.isClosed).base t : D₁.zeroSet).1 = (ω₀.base (r₀.base (u.base t)) : D.zeroSet).1 :=
    congrArg (Subtype.val : D.zeroSet → Fin d → ℂ) (base_congr hr₁ t)
  have hmem (t : U'₁) : chg v₀ A (ω₀.base (r₀.base (u.base t)) : D.zeroSet).1 ∈ prodBox ρ (ε / 2) := by
    rw [← hr₁v]
    exact hRV ((r₁ ≫ partOverι (𝟙 _) hY₁.isClosed).base t : D₁.zeroSet).2.1.2
  have hui : Function.Injective u.base := huo.base_open.injective
  refine nonempty_normalExtension_of_polynomial N (fun k v hv ↦ ha k v (hRV hv)) (δ₁ := δ) (δ₂ := δ₂) (fun v hv ↦ hδ v (hRV' hv))
    (fun v hv ↦ hδ₂ v (hRV hv)) ?_ ?_ hY₁ (fun x hx ↦ hx) r₁ hr₁f hr₁l (fun t ↦ Θ (u.base t)) ?_ ?_ ?_ ?_
  · obtain ⟨v, hv, hvB⟩ := (hne.and_eventually (Metric.ball_mem_nhds v₀ hR)).exists
    exact ⟨v, hvB, hv⟩
  · obtain ⟨v, hv, hvB⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds v₀ hR)).exists
    exact ⟨v, hvB, hv⟩
  · intro t ht
    rw [hr₁v] at ht
    exact ContinuousAt.comp (g := Θ) (f := u.base) (hΘc (u.base t) (hmem t) ht) u.base.hom.continuous.continuousAt
  · intro t ht
    rw [hr₁v] at ht ⊢
    exact hΘr (u.base t) (hmem t) ht
  · intro t t' ht htt hΘt
    have h1 : r₀.base (u.base t) = r₀.base (u.base t') := by
      refine hjo.injective ?_
      change (ω₀.base (r₀.base (u.base t)) : D.zeroSet).1 = (ω₀.base (r₀.base (u.base t')) : D.zeroSet).1
      rw [← hr₁v, ← hr₁v, htt]
    rw [hr₁v] at ht
    exact hui (hΘi (u.base t) (u.base t') (hmem t) ht h1 hΘt)
  · intro x hx hxδ τ hτ
    obtain ⟨z, hz, hzτ⟩ := hΘs x.1 (hRV x.2.1.2) hxδ τ hτ
    have hz1 : (r₀ ≫ ω₀).base z = ω.base x := Subtype.ext hz
    have hz2 : z ∈ Set.range u.base := by
      rw [hur]
      exact ⟨x, hz1.symm⟩
    obtain ⟨t, rfl⟩ := hz2
    exact ⟨t, Subtype.ext ((hr₁v t).trans hz), hzτ⟩

/-- **XII.5.4 (the theorem of Grauert and Remmert)**. See `GrauertRemmertStatement` for what is stated. SGA uses resolution of singularities; this
proof uses local parametrizations and normalization. -/
theorem grauertRemmertStatement : GrauertRemmertStatement :=
  grauertRemmertStatement_of_hypersurface grauertRemmertHypersurfaceStatement

/-- XII.5.4 for étale coverings. If `Y` has codimension at least two, this is also the étale case of XII.5.5, at all points of `Y`. -/
theorem grauertRemmertEtaleStatement : GrauertRemmertEtaleStatement :=
  grauertRemmertEtaleStatement_of_parametrization localParametrizationStatement grauertRemmertHypersurfaceStatement

/-- **XII.5.4, existence and uniqueness together.** The extension exists. Between any two extensions there is exactly one isomorphism over `X`
that is compatible with the isomorphisms over the complement of `Y`.

Here analytic spaces are Hausdorff, "étale" means local isomorphism, and "finite covering" is `IsFiniteCovering`. -/
theorem grauertRemmert_existsUnique {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} (hX : IsAnalyticSpaceOver ℂ X s)
    (hX2 : T2Space X.toPresheafedSpace) (hn : IsNormalSpace X) {Y : Set X} (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ)
    (r : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding) (hU'2 : T2Space U'.toPresheafedSpace)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r ≫ partOverι (𝟙 X) hY.isClosed) ≫ s)) (hU'n : IsNormalSpace U') (hr : IsFiniteCovering r)
    {S : Set X} (hS : IsAnalyticSubset S) (hSint : interior S = ∅)
    (het : ∀ u : U', (r ≫ partOverι (𝟙 X) hY.isClosed).base u ∉ S → ∃ (W : Opens U') (_ : u ∈ W),
      LocallyRingedSpace.IsOpenImmersion (U'.ofRestrict W.isOpenEmbedding ≫ r)) :
    Nonempty (NormalExtension s (r ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) ∧
      ∀ E E' : NormalExtension s (r ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed, ∃! φ : E.X' ≅ E'.X',
        φ.hom ≫ E'.p = E.p ∧ partOverι E.p hY.isClosed ≫ φ.hom = E.e.hom ≫ E'.e.inv ≫ partOverι E'.p hY.isClosed :=
  ⟨grauertRemmertStatement X s hX hX2 hn Y hY hdense U' r hU'2 hU' hU'n hr S hS hSint het,
    fun E E' ↦ NormalExtension.existsUnique_iso hX hY hdense E E'⟩

end SGA.SGA1.ExposeXII
