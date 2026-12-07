/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.HypersurfaceDirection

/-!
# Rigid sets have local equations

Let `Z` be a closed subset of an open set `Ω ⊆ ℂᵈ` that is rigid in all coordinates and lies in a hypersurface near each point (`RigidSet`). The branch
locus of a finite covering is such a set (`rigidSet_branchLocus`).

* `RigidSet.hasLocalEquation`: near each point, `Z` is the set of zeros of one holomorphic function.
* `RigidSet.hasLocalPolynomial`: suppose that a vertical disc is not contained in `Z`, and that `Z` stays away from the boundary of the disc. Then over
  nearby points the part of `Z` in the disc lies in the set of roots of a monic polynomial.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

open SquarefreeFamily RootSets

variable {d : ℕ}

/-- A closed subset of `Ω` that is rigid, and that lies in a hypersurface near each point. -/
structure RigidSet (Z Ω : Set (Fin d → ℂ)) : Prop where
  isOpen : IsOpen Ω
  closed : ∀ x ∈ Ω, x ∉ Z → ∀ᶠ y in 𝓝 x, y ∉ Z
  hypersurface : ∀ x ∈ Ω, ∃ δ : (Fin d → ℂ) → ℂ, AnalyticAt ℂ δ x ∧ (∃ᶠ y in 𝓝 x, δ y ≠ 0) ∧ ∀ᶠ y in 𝓝 x, y ∈ Z → δ y = 0
  rigid : ∀ {e : ℕ} (v₀ : Fin d → ℂ) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ), RigidIn ((chg v₀ A).symm ⁻¹' Z) ((chg v₀ A).symm ⁻¹' Ω)

/-- The branch locus of a finite covering. -/
theorem rigidSet_branchLocus {Ω : Set (Fin d → ℂ)} {hΩ : IsOpen Ω} {W : LocallyRingedSpace.{0}} [T2Space W.toPresheafedSpace]
    {r : W ⟶ (openModel Ω hΩ).toLocallyRingedSpace} (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (hr : IsFiniteMap r)
    (hn : IsNormalSpace W) (hinj : ∀ w, Function.Injective (r.stalkMap w).hom) : RigidSet (branchLocus r) Ω where
  isOpen := hΩ
  closed _ hx hxZ := eventually_notMem_branchLocus hr hx hxZ
  hypersurface _ hx := exists_hypersurface_branchLocus hW hr hn hinj hx
  rigid v₀ A := rigidIn_branchLocus v₀ A hW hr hn hinj

section Polynomials

variable {e : ℕ}

lemma poly_coeff_eq {n : ℕ} {P : ℂ[X]} (hP : P.Monic) (hn : P.natDegree = n) : poly (fun k : Fin n ↦ P.coeff k) = P := by
  ext k
  rw [coeff_poly]
  split_ifs with h1 h2
  · rfl
  · rw [h2, ← hn]
    exact hP.coeff_natDegree.symm
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The coefficients of a product of polynomials with holomorphic coefficients are holomorphic. -/
lemma analyticAt_coeff_prod {ι : Type*} (J : Finset ι) {R : ι → (Fin e → ℂ) → ℂ[X]} {z₁ : Fin e → ℂ}
    (hR : ∀ i ∈ J, ∀ k, AnalyticAt ℂ (fun z ↦ (R i z).coeff k) z₁) (k : ℕ) : AnalyticAt ℂ (fun z ↦ (∏ i ∈ J, R i z).coeff k) z₁ := by
  classical
  induction J using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | insert i J hi ih =>
    simp only [Finset.prod_insert hi, coeff_mul]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ (hR i (Finset.mem_insert_self _ _) _).mul
      (ih (fun j hj ↦ hR j (Finset.mem_insert_of_mem hj)) _)

/-- A product of holomorphic functions that are not identically zero near a point is not identically zero near the point. -/
lemma frequently_prod_ne_zero {ι : Type*} (J : Finset ι) {D : ι → (Fin e → ℂ) → ℂ} {z₁ : Fin e → ℂ} (hD : ∀ i ∈ J, AnalyticAt ℂ (D i) z₁)
    (hne : ∀ i ∈ J, ∃ᶠ z in 𝓝 z₁, D i z ≠ 0) : ∃ᶠ z in 𝓝 z₁, ∀ i ∈ J, D i z ≠ 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact (Eventually.of_forall fun y ↦ by simp).frequently
  | insert i J hi ih =>
    have h1 := hD i (Finset.mem_insert_self _ _)
    have h2 := ih (fun j hj ↦ hD j (Finset.mem_insert_of_mem hj)) fun j hj ↦ hne j (Finset.mem_insert_of_mem hj)
    have hall : ∀ᶠ z in 𝓝 z₁, AnalyticAt ℂ (D i) z ∧ ∀ j ∈ J, AnalyticAt ℂ (D j) z := by
      refine h1.eventually_analyticAt.and ?_
      rw [Filter.eventually_all_finset]
      exact fun j hj ↦ (hD j (Finset.mem_insert_of_mem hj)).eventually_analyticAt
    obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp hall
    -- the first function is not zero on a dense subset of the ball
    have hdense : ∀ z ∈ Metric.ball z₁ R, ∃ᶠ z' in 𝓝 z, D i z' ≠ 0 := by
      obtain ⟨b, hb, hbR⟩ := ((hne i (Finset.mem_insert_self _ _)).and_eventually (Metric.ball_mem_nhds z₁ hR)).exists
      exact fun z hz ↦ dense_ne_zero (B := Metric.ball z₁ R) (convex_ball _ _).isPreconnected (fun z hz ↦ (hRs hz).1) ⟨b, hbR, hb⟩ hz
    intro hcon
    obtain ⟨z, ⟨hz, hzR⟩, hzc⟩ := ((h2.and_eventually (Metric.ball_mem_nhds z₁ hR)).and_eventually hcon.eventually_nhds).exists
    have h3 : ∀ᶠ z' in 𝓝 z, ∀ j ∈ J, D j z' ≠ 0 := by
      rw [Filter.eventually_all_finset]
      exact fun j hj ↦ ((hRs hzR).2 j hj).continuousAt.eventually_ne (hz j hj)
    obtain ⟨z', ⟨h4, h5⟩, h6⟩ := (((hdense z hzR).and_eventually h3).and_eventually hzc).exists
    exact h6 fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact h4
      · exact h5 j hj'

/-- A polynomial `P(X - w)`, where `P` has holomorphic coefficients. -/
lemma analyticAt_coeff_comp {n : ℕ} {c : (Fin e → ℂ) → Fin n → ℂ} {z₁ : Fin e → ℂ} (hc : AnalyticAt ℂ c z₁) (w : ℂ) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ ((poly (c z)).comp (Polynomial.X - C w)).coeff k) z₁ := by
  have h1 (z : Fin e → ℂ) : ((poly (c z)).comp (Polynomial.X - C w)).coeff k =
      ((Polynomial.X - C w) ^ n : ℂ[X]).coeff k + ∑ i : Fin n, c z i * ((Polynomial.X - C w) ^ (i : ℕ) : ℂ[X]).coeff k := by
    rw [poly, add_comp, pow_comp, X_comp, coeff_add]
    congr 1
    rw [Polynomial.comp, eval₂_finsetSum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, coeff_C_mul]
  simp only [h1]
  exact analyticAt_const.add (Finset.univ.analyticAt_fun_sum fun i _ ↦ ((analyticAt_pi_iff.mp hc) i).mul analyticAt_const)

/-- A vector of functions that is differentiable on an open set is analytic there. -/
lemma analyticAt_of_differentiableOn_pi {n : ℕ} {c : (Fin e → ℂ) → Fin n → ℂ} {U : Set (Fin e → ℂ)} (hU : IsOpen U)
    (hc : DifferentiableOn ℂ c U) {z : Fin e → ℂ} (hz : z ∈ U) : AnalyticAt ℂ c z :=
  analyticAt_pi_iff.mpr fun k ↦ analyticAt_of_differentiableOn hU (differentiableOn_pi.mp hc k) hz

/-- A polynomial at a point of a fibre. -/
structure LocalFactor (S : Set ((Fin e → ℂ) × ℂ)) (z₁ : Fin e → ℂ) (w₁ : ℂ) (η : ℝ) where
  R : (Fin e → ℂ) → ℂ[X]
  m : ℕ
  ε : ℝ
  D : (Fin e → ℂ) → ℂ
  pos : 0 < ε
  le : ε ≤ η
  monic : ∀ z, (R z).Monic
  natDegree : ∀ z, (R z).natDegree = m
  coeff : ∀ k, AnalyticAt ℂ (fun z ↦ (R z).coeff k) z₁
  analyticAt : AnalyticAt ℂ D z₁
  frequently : ∃ᶠ z in 𝓝 z₁, D z ≠ 0
  separable : ∀ z, D z ≠ 0 → (R z).Separable
  roots : ∀ᶠ z in 𝓝 z₁, ∀ x, (R z).IsRoot x → ‖x - w₁‖ < ε / 2
  mem : ∀ᶠ z in 𝓝 z₁, ∀ x, ‖x - w₁‖ < ε → (z, x) ∈ S → (R z).IsRoot x

end Polynomials

namespace RigidSet

variable {Z Ω : Set (Fin d → ℂ)} (H : RigidSet Z Ω)

include H

/-- **A rigid set has local equations.** -/
theorem hasLocalEquation {p : Fin d → ℂ} (hp : p ∈ Ω) : HasLocalEquation Z p := by
  by_cases hpZ : p ∈ Z
  swap
  · refine ⟨fun _ ↦ 1, analyticAt_const, ?_⟩
    filter_upwards [H.closed p hp hpZ] with x hx
    exact ⟨fun h ↦ (hx h).elim, fun h ↦ (one_ne_zero h).elim⟩
  obtain ⟨δ, hδ, hne, hZδ⟩ := H.hypersurface p hp
  have h0 : δ p = 0 := hZδ.self_of_nhds hpZ
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp ((hδ.eventually_analyticAt.and hZδ).and (H.isOpen.mem_nhds hp))
  obtain ⟨e, n, A, c, ρ, ε, hρ, hε, hcd, hroots, ⟨z₀, hz₀, hz₀s⟩, hbox⟩ :=
    HypersurfaceCoordinates.exists_coordinates hVo (fun v hv ↦ (hV hv).1.1) hpV h0 hne
  have hca (z) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) : AnalyticAt ℂ c z := analyticAt_of_differentiableOn_pi Metric.isOpen_ball hcd hz
  have hsymm (x : (Fin e → ℂ) × ℂ) : A ((chg p A).symm x - p) = x := (chg p A).apply_symm_apply x
  have hmem (z) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) (w) (hw : ‖w‖ < ε) : (chg p A).symm (z, w) ∈ V ∧
      (δ ((chg p A).symm (z, w)) = 0 → (poly (c z)).eval w = 0) := by
    have h1 := hbox ((chg p A).symm (z, w)) (by rw [hsymm]; exact hz) (by rw [hsymm]; exact hw)
    rw [hsymm] at h1
    exact h1
  have hdisc (z) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) : ∃ᶠ z' in 𝓝 z, (poly (c z')).Separable := by
    have h1 (z) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) : AnalyticAt ℂ (fun z ↦ MvPolynomial.eval (c z) (disc n)) z :=
      AnalyticAt.comp (g := fun c : Fin n → ℂ ↦ MvPolynomial.eval c (disc n)) ((AnalyticOnNhd.eval_mvPolynomial (disc n)) _ (Set.mem_univ _)) (hca z hz)
    have h2 := dense_ne_zero (B := Metric.ball (0 : Fin e → ℂ) ρ) (convex_ball _ _).isPreconnected h1
      ⟨z₀, hz₀, (eval_disc_ne_zero_iff _).mpr hz₀s⟩ hz
    exact h2.mono fun z' hz' ↦ (eval_disc_ne_zero_iff _).mp hz'
  obtain ⟨n', c', hc', hc'S, -⟩ := exists_polynomial_of_rigid (H.rigid p A)
    (fun x hx hxS ↦ (chg p A).symm.continuous.continuousAt.eventually (H.closed _ hx hxS))
    Metric.isOpen_ball (convex_ball (0 : Fin e → ℂ) ρ).isPreconnected (r := ε / 2) (ε := ε) (by linarith)
    (fun z hz w hw ↦ (hV (hmem z hz w hw).1).2)
    (fun z hz w hw hwS ↦ (hroots z hz w ((hmem z hz w hw).2 ((hV (hmem z hz w hw).1).1.2 hwS))).le)
    (fun z hz ↦ ⟨n, c, hca z hz, hdisc z hz, by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with z' hz' w hw hwS
      exact (hmem z' hz' w hw).2 ((hV (hmem z' hz' w hw).1).1.2 hwS)⟩)
  have hp0 : chg p A p ∈ prodBox (e := e) ρ ε := by
    rw [chg_self]
    exact zero_mem_prodBox hρ hε
  refine ⟨fun v ↦ (poly (c' (chg p A v).1)).eval (chg p A v).2, analyticAt_comp_chg (isOpen_prodBox ρ ε) (differentiableOn_eval hc') hp0, ?_⟩
  filter_upwards [((isOpen_prodBox ρ ε).preimage (chg p A).continuous).mem_nhds hp0] with v hv
  have h1 := hc'S (chg p A v).1 hv.1 (chg p A v).2
  have hw : ‖(chg p A v).2‖ < ε := mem_ball_zero_iff.mp hv.2
  have h2 : (chg p A).symm ((chg p A v).1, (chg p A v).2) = v := (chg p A).symm_apply_apply v
  rw [Set.mem_preimage, h2] at h1
  exact ⟨fun h ↦ h1.mpr ⟨hw, h⟩, fun h ↦ (h1.mp h).2⟩

variable {e : ℕ} (v₀ : Fin d → ℂ) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ)

/-- The factor at a point of a fibre. -/
lemma nonempty_localFactor {z₁ : Fin e → ℂ} {w₁ : ℂ} (hO : (chg v₀ A).symm (z₁, w₁) ∈ Ω) (hS : (chg v₀ A).symm (z₁, w₁) ∈ Z)
    (hiso : ∀ᶠ s in 𝓝[≠] w₁, (chg v₀ A).symm (z₁, s) ∉ Z) {η : ℝ} (hη : 0 < η) :
    Nonempty (LocalFactor ((chg v₀ A).symm ⁻¹' Z) z₁ w₁ η) := by
  let p := (chg v₀ A).symm (z₁, w₁)
  obtain ⟨F, hF, hFZ⟩ := H.hasLocalEquation hO
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (hF.eventually_analyticAt.and hFZ)
  have hA (z : Fin e → ℂ) (x : ℂ) : A ((chg v₀ A).symm (z, x) - p) = (z - z₁, x - w₁) := by
    have h1 : A ((chg v₀ A).symm (z, x) - v₀) = (z, x) := (chg v₀ A).apply_symm_apply (z, x)
    have h2 : A (p - v₀) = (z₁, w₁) := (chg v₀ A).apply_symm_apply (z₁, w₁)
    have h3 : (chg v₀ A).symm (z, x) - p = ((chg v₀ A).symm (z, x) - v₀) - (p - v₀) := by abel
    rw [h3, map_sub, h1, h2]
    rfl
  have hline (s : ℂ) : p + A.symm (0, s) = (chg v₀ A).symm (z₁, w₁ + s) := by
    have h1 : A.symm (0, s) = (chg v₀ A).symm (z₁, w₁ + s) - p := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hA, sub_self, add_sub_cancel_left]
    rw [h1, add_sub_cancel]
  have hnot : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F (p + A.symm (0, s)) ≠ 0 := by
    have hcont : Continuous fun s : ℂ ↦ p + A.symm (0, s) := by fun_prop
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p + A.symm (0, s) ∈ V := by
      refine nhdsWithin_le_nhds (hcont.continuousAt.eventually ?_)
      have h2 : p + A.symm (0, 0) = p := by
        change p + A.symm 0 = p
        rw [map_zero, add_zero]
      change ∀ᶠ y in 𝓝 (p + A.symm (0, 0)), y ∈ V
      rw [h2]
      exact hVo.mem_nhds hpV
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (chg v₀ A).symm (z₁, w₁ + s) ∉ Z := by
      have h3 : Tendsto (fun s : ℂ ↦ w₁ + s) (𝓝[≠] 0) (𝓝[≠] w₁) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h4 : Continuous fun s : ℂ ↦ w₁ + s := by fun_prop
          have h5 := h4.tendsto 0
          rw [add_zero] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs h
          exact hs (by simpa using h)
      exact h3.eventually hiso
    filter_upwards [h1, h2] with s hs hs' h0
    rw [← hline] at hs'
    exact hs' ((hV hs).2.mpr h0)
  obtain ⟨n, c, ρ, ε, hρ, hε, hεη, hcd, hroots, ⟨z₀, hz₀, hz₀s⟩, hbox⟩ := HypersurfaceCoordinates.exists_polynomial_of_direction A hVo
    (fun v hv ↦ (hV hv).1) hpV (hFZ.self_of_nhds.mp hS) hnot hη
  have hca (z) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) : AnalyticAt ℂ c z := analyticAt_of_differentiableOn_pi Metric.isOpen_ball hcd hz
  have hdisc (z) (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) : AnalyticAt ℂ (fun z ↦ MvPolynomial.eval (c z) (disc n)) z :=
    AnalyticAt.comp (g := fun c : Fin n → ℂ ↦ MvPolynomial.eval c (disc n)) ((AnalyticOnNhd.eval_mvPolynomial (disc n)) _ (Set.mem_univ _)) (hca z hz)
  have hsub : Continuous fun z : Fin e → ℂ ↦ z - z₁ := by fun_prop
  have h0ρ : z₁ - z₁ ∈ Metric.ball (0 : Fin e → ℂ) ρ := by
    rw [sub_self]
    exact Metric.mem_ball_self hρ
  have hnear : ∀ᶠ z in 𝓝 z₁, z - z₁ ∈ Metric.ball (0 : Fin e → ℂ) ρ := hsub.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0ρ)
  have hcomp {f : (Fin e → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun z ↦ f (z - z₁)) z₁ := by
    refine AnalyticAt.comp (g := f) (f := fun z : Fin e → ℂ ↦ z - z₁) ?_ (analyticAt_id.sub analyticAt_const)
    rw [sub_self]
    exact hf
  have hc₁ : AnalyticAt ℂ (fun z ↦ c (z - z₁)) z₁ :=
    analyticAt_pi_iff.mpr fun k ↦ hcomp ((analyticAt_pi_iff.mp (hca 0 (Metric.mem_ball_self hρ))) k)
  have hroot (z : Fin e → ℂ) (x : ℂ) : ((poly (c (z - z₁))).comp (Polynomial.X - C w₁)).IsRoot x ↔ (poly (c (z - z₁))).IsRoot (x - w₁) := by
    rw [IsRoot.def, IsRoot.def, eval_comp, eval_sub, eval_X, eval_C]
  exact ⟨
    { R := fun z ↦ (poly (c (z - z₁))).comp (Polynomial.X - C w₁)
      m := n
      ε := ε
      D := fun z ↦ MvPolynomial.eval (c (z - z₁)) (disc n)
      pos := hε
      le := hεη
      monic := fun z ↦ (monic_poly _).comp (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
      natDegree := fun z ↦ by rw [natDegree_comp, natDegree_X_sub_C, mul_one, natDegree_poly]
      coeff := fun k ↦ analyticAt_coeff_comp hc₁ w₁ k
      analyticAt := hcomp (hdisc 0 (Metric.mem_ball_self hρ))
      frequently := by
        have h1 := dense_ne_zero (B := Metric.ball (0 : Fin e → ℂ) ρ) (convex_ball _ _).isPreconnected hdisc
          ⟨z₀, hz₀, (eval_disc_ne_zero_iff _).mpr hz₀s⟩ (Metric.mem_ball_self hρ)
        have h2 : Tendsto (fun z : Fin e → ℂ ↦ z + z₁) (𝓝 0) (𝓝 z₁) := by
          have h3 : Continuous fun z : Fin e → ℂ ↦ z + z₁ := by fun_prop
          have h4 := h3.tendsto 0
          rwa [zero_add] at h4
        refine h2.frequently (h1.mono fun z hz ↦ ?_)
        rw [add_sub_cancel_right]
        exact hz
      separable := fun z hz ↦ by
        have h1 : (poly (c (z - z₁))).Separable := (eval_disc_ne_zero_iff _).mp hz
        obtain ⟨a, b, hab⟩ := h1
        refine ⟨a.comp (Polynomial.X - C w₁), b.comp (Polynomial.X - C w₁), ?_⟩
        have h2 := congrArg (fun q : ℂ[X] ↦ q.comp (Polynomial.X - C w₁)) hab
        simp only [add_comp, mul_comp, one_comp] at h2
        rw [derivative_comp, derivative_X_sub_C, one_mul]
        exact h2
      roots := by
        filter_upwards [hnear] with z hz x hx
        exact hroots _ hz _ ((hroot z x).mp hx)
      mem := by
        filter_upwards [hnear] with z hz x hx hxS
        rw [hroot]
        have h1 := hbox ((chg v₀ A).symm (z, x)) (by rw [hA]; exact hz) (by rw [hA]; exact hx)
        rw [hA] at h1
        exact h1.2 ((hV h1.1).2.mp hxS) }⟩

/-- **A rigid set in a vertical disc**: over nearby points it lies in the roots of a monic polynomial. -/
theorem hasLocalPolynomial {z₁ : Fin e → ℂ} {ε r : ℝ} (hrε : r < ε) (hO : ∀ᶠ z in 𝓝 z₁, ∀ w, ‖w‖ < ε → (chg v₀ A).symm (z, w) ∈ Ω)
    (hr : ∀ᶠ z in 𝓝 z₁, ∀ w, ‖w‖ < ε → (chg v₀ A).symm (z, w) ∈ Z → ‖w‖ ≤ r) {w₁ : ℂ} (hw₁ : ‖w₁‖ < ε)
    (hw₁Z : (chg v₀ A).symm (z₁, w₁) ∉ Z) : HasLocalPolynomial ((chg v₀ A).symm ⁻¹' Z) ε z₁ := by
  classical
  let l : ℂ → Fin d → ℂ := fun w ↦ (chg v₀ A).symm (z₁, w)
  have hlc : Continuous l := (chg v₀ A).symm.continuous.comp (by fun_prop)
  have hl (t : ℂ) : AnalyticAt ℂ l t := by
    have h1 : l = fun w ↦ A.symm (z₁, w) + v₀ := by
      funext w
      refine (chg v₀ A).symm_apply_eq.mpr ?_
      rw [chg_apply, add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1]
    exact (((A.symm : (Fin e → ℂ) × ℂ →L[ℂ] (Fin d → ℂ)).analyticAt _).comp (analyticAt_const.prod analyticAt_id)).add analyticAt_const
  have hO₁ := hO.self_of_nhds
  have hiso := isolated_on_line (Z := Z) (U := Metric.ball (0 : ℂ) ε) (convex_ball _ _).isPreconnected (l := l) (fun t _ ↦ hl t)
    (fun t ht ↦ H.hasLocalEquation (hO₁ t (mem_ball_zero_iff.mp ht))) (mem_ball_zero_iff.mpr hw₁) hw₁Z
  have hcb {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) r) : ‖w‖ < ε := (mem_closedBall_zero_iff.mp hw).trans_lt hrε
  have hfin : (Metric.closedBall (0 : ℂ) r ∩ {w | l w ∈ Z}).Finite :=
    finite_of_isolated (isCompact_closedBall _ _) fun t ht ↦ hiso t (mem_ball_zero_iff.mpr (hcb ht))
  let J : Finset ℂ := hfin.toFinset
  have hJ (w : ℂ) : w ∈ J ↔ w ∈ Metric.closedBall (0 : ℂ) r ∧ l w ∈ Z := hfin.mem_toFinset
  -- the points of the fibre are far from each other
  obtain ⟨η, hηJ, hη⟩ : ∃ η : ℝ, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → η < dist i j) ∧ 0 < η := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i ∈ J, ∀ j ∈ J, i ≠ j → η < dist i j := by
      rw [Filter.eventually_all_finset]
      intro i _
      rw [Filter.eventually_all_finset]
      intro j _
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ (h hij).elim
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (dist_pos.mpr hij))] with η hη _ using hη
    exact (h1.and eventually_mem_nhdsWithin).exists
  have hfac (w : ℂ) : Nonempty (w ∈ J → LocalFactor ((chg v₀ A).symm ⁻¹' Z) z₁ w η) := by
    by_cases hw : w ∈ J
    · obtain ⟨hwr, hwZ⟩ := (hJ w).mp hw
      obtain ⟨f⟩ := H.nonempty_localFactor v₀ A (hO₁ w (hcb hwr)) hwZ (hiso w (mem_ball_zero_iff.mpr (hcb hwr))) hη
      exact ⟨fun _ ↦ f⟩
    · exact ⟨fun h ↦ (hw h).elim⟩
  let f (w : J) : LocalFactor ((chg v₀ A).symm ⁻¹' Z) z₁ w.1 η := (hfac w.1).some w.2
  let R : (Fin e → ℂ) → ℂ[X] := fun z ↦ ∏ w : J, (f w).R z
  let n : ℕ := ∑ w : J, (f w).m
  have hRm (z) : (R z).Monic := monic_prod_of_monic _ _ fun w _ ↦ (f w).monic z
  have hRn (z) : (R z).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun w _ ↦ (f w).monic z]
    exact Finset.sum_congr rfl fun w _ ↦ (f w).natDegree z
  have hpoly (z) : poly (fun k : Fin n ↦ (R z).coeff k) = R z := poly_coeff_eq (hRm z) (hRn z)
  refine ⟨n, fun z k ↦ (R z).coeff k, analyticAt_pi_iff.mpr fun k ↦ ?_, ?_, ?_⟩
  · exact analyticAt_coeff_prod Finset.univ (R := fun w z ↦ (f w).R z) (fun w _ k ↦ (f w).coeff k) k
  · -- squarefree for many `z`
    have h1 := frequently_prod_ne_zero (Finset.univ : Finset J) (D := fun w ↦ (f w).D) (fun w _ ↦ (f w).analyticAt) fun w _ ↦ (f w).frequently
    have h2 : ∀ᶠ z in 𝓝 z₁, ∀ w : J, ∀ x, ((f w).R z).IsRoot x → ‖x - w.1‖ < (f w).ε / 2 := eventually_all.mpr fun w ↦ (f w).roots
    refine (h1.and_eventually h2).mono fun z hz ↦ ?_
    rw [hpoly]
    refine separable_prod' (fun w _ w' _ hww ↦ ?_) fun w _ ↦ (f w).separable z (hz.1 w (Finset.mem_univ _))
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro x
    by_contra! hcon
    simp only [coe_aeval_eq_eval] at hcon
    have h3 := hz.2 w x hcon.1
    have h4 := hz.2 w' x hcon.2
    have h5 : η < dist w.1 w'.1 := hηJ w.1 w.2 w'.1 w'.2 fun h ↦ hww (Subtype.ext h)
    have h6 : dist w.1 w'.1 ≤ ‖x - w.1‖ + ‖x - w'.1‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x w.1]
      exact dist_triangle _ _ _
    have h7 := (f w).le
    have h8 := (f w').le
    linarith
  · -- the points of `Z`
    let K : Set ℂ := Metric.closedBall 0 r \ ⋃ w : J, Metric.ball w.1 (f w).ε
    have hK : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
    have h1 : ∀ᶠ z in 𝓝 z₁, ∀ w ∈ K, (chg v₀ A).symm (z, w) ∉ Z := by
      refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
      have h2 : (chg v₀ A).symm (z₁, w) ∉ Z := fun h ↦
        hw.2 (Set.mem_iUnion.mpr ⟨⟨w, (hJ w).mpr ⟨hw.1, h⟩⟩, Metric.mem_ball_self (f _).pos⟩)
      exact (chg v₀ A).symm.continuous.continuousAt.eventually (H.closed _ (hO₁ w (hcb hw.1)) h2)
    have h2 : ∀ᶠ z in 𝓝 z₁, ∀ w : J, ∀ x, ‖x - w.1‖ < (f w).ε → (z, x) ∈ (chg v₀ A).symm ⁻¹' Z → ((f w).R z).IsRoot x :=
      eventually_all.mpr fun w ↦ (f w).mem
    filter_upwards [h1, h2, hr] with z hz1 hz2 hzr x hx hxS
    rw [hpoly, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    have hxK : x ∉ K := fun h ↦ hz1 x h hxS
    have hxr : x ∈ Metric.closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr (hzr x hx hxS)
    have hxU : x ∈ ⋃ w : J, Metric.ball w.1 (f w).ε := by
      by_contra hcon
      exact hxK ⟨hxr, hcon⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hxU
    exact ⟨w, Finset.mem_univ _, hz2 w x (mem_ball_iff_norm.mp hw) hxS⟩

end RigidSet

end SGA.SGA1.ExposeXII
