/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.SheetPolynomial
import SGA.SGA1.ExposeXII.SheetSeparation

/-!
# A covering of the complement of a Weierstrass hypersurface is given by a polynomial off a larger hypersurface

Let `h_z` be a monic polynomial of degree `n` whose coefficients are holomorphic functions of `z` in a convex open set `Δ`. Assume that all roots
of `h_z` have absolute value less than `ε / 2`, and that some `h_z` is squarefree. Let `p : U → {(z, w) | |w| < ε, h_z(w) ≠ 0}` be a covering
with `m` sheets. Then there is a holomorphic function `δ ≠ 0` on the set `|w| < ε / 2`, and a monic polynomial of degree `m` whose coefficients are
holomorphic there, such that off the zeros of `δ` the covering `U` is the set of roots of this polynomial (`exists_polynomial_of_covering`).
-/

noncomputable section

open Topology Polynomial Set Filter

namespace SGA.SGA1.ExposeXII.SheetSeparation

open SquarefreeFamily

variable {n m : ℕ}

/-- A polynomial and its derivative have no common root where this element is not zero. -/
lemma exists_bezout (R₁ : (MvPolynomial (Fin n) ℂ)[X][X]) (e₀ : (Fin n → ℂ) × ℂ) (hs : (R₁.map (ev e₀)).Separable)
    (hd : (R₁.map (ev e₀)).natDegree = R₁.natDegree) :
    ∃ (D₁ : (MvPolynomial (Fin n) ℂ)[X]) (P Q : (MvPolynomial (Fin n) ℂ)[X][X]), ev e₀ D₁ ≠ 0 ∧ R₁ * P + derivative R₁ * Q = C D₁ := by
  by_cases h0 : R₁.natDegree = 0
  · refine ⟨R₁.coeff 0, 1, 0, fun h ↦ ?_, ?_⟩
    · rw [natDegree_eq_zero] at h0
      obtain ⟨r, rfl⟩ := h0
      rw [coeff_C_zero] at h
      rw [map_C, h, C_0] at hs
      exact hs.ne_zero rfl
    · rw [mul_one, mul_zero, add_zero]
      exact eq_C_of_natDegree_eq_zero h0
  · obtain ⟨P, Q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := R₁.natDegree) (n := (derivative R₁).natDegree) R₁ (derivative R₁)
      le_rfl le_rfl (Or.inl h0)
    refine ⟨_, P, Q, ?_, h⟩
    have h1 : (derivative (R₁.map (ev e₀))).natDegree = (derivative R₁).natDegree := by
      rw [natDegree_derivative, natDegree_derivative, hd]
    rw [← resultant_map_map, ← derivative_map]
    have h2 : (R₁.map (ev e₀)).resultant (derivative (R₁.map (ev e₀))) ≠ 0 := by
      rw [Ne, resultant_eq_zero_iff, not_and, not_not]
      exact fun _ ↦ hs
    rwa [hd, h1] at h2

/-- A map of the plane to a disc that does not move the points of the disc of half the radius. -/
def squeeze (ε : ℝ) (w : ℂ) : ℂ := ((min 1 (ε / (‖w‖ + ε / 2)) : ℝ) : ℂ) * w

lemma continuous_squeeze {ε : ℝ} (hε : 0 < ε) : Continuous (squeeze ε) := by
  unfold squeeze
  have h (w : ℂ) : ‖w‖ + ε / 2 ≠ 0 := by positivity
  fun_prop (disch := exact h _)

lemma squeeze_of_le {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ ε / 2) : squeeze ε w = w := by
  have h : 1 ≤ ε / (‖w‖ + ε / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [squeeze, min_eq_left h, Complex.ofReal_one, one_mul]

lemma norm_squeeze {ε : ℝ} (hε : 0 < ε) (w : ℂ) : ‖squeeze ε w‖ = min 1 (ε / (‖w‖ + ε / 2)) * ‖w‖ := by
  rw [squeeze, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
  positivity

lemma norm_squeeze_lt {ε : ℝ} (hε : 0 < ε) (w : ℂ) : ‖squeeze ε w‖ < ε := by
  rw [norm_squeeze hε]
  have h1 : min 1 (ε / (‖w‖ + ε / 2)) * ‖w‖ ≤ ε / (‖w‖ + ε / 2) * ‖w‖ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

lemma le_norm_squeeze {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε / 2 ≤ ‖w‖) : ε / 2 ≤ ‖squeeze ε w‖ := by
  have h : ε / (‖w‖ + ε / 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [norm_squeeze hε, min_eq_right h, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Δ : Set E} {c : E → Fin n → ℂ} {ε : ℝ}

variable (Δ c ε) in
/-- The complement of a Weierstrass hypersurface in a product of `Δ` with a disc. -/
abbrev Complement : Type := {v : E × ℂ // v.1 ∈ Δ ∧ ‖v.2‖ < ε ∧ (poly (c v.1)).eval v.2 ≠ 0}

variable (Δ ε) in
/-- The product of `Δ` with the disc of half the radius. -/
abbrev halfBox : Set (E × ℂ) := {v | v.1 ∈ Δ ∧ ‖v.2‖ < ε / 2}

lemma differentiableAt_comp_ev (a : (MvPolynomial (Fin n) ℂ)[X]) {v : E × ℂ} (hc : DifferentiableAt ℂ c v.1) :
    DifferentiableAt ℂ (fun v : E × ℂ ↦ ev (c v.1, v.2) a) v := by
  have h1 : DifferentiableAt ℂ (fun v : E × ℂ ↦ (c v.1, v.2)) v :=
    (hc.comp v differentiableAt_fst).prodMk differentiableAt_snd
  exact ((differentiable_ev a) _).comp v h1

/-- **A covering of the complement of a Weierstrass hypersurface is the set of roots of a polynomial, off a larger hypersurface.** -/
theorem exists_polynomial_of_covering (hΔ : IsOpen Δ) (hconv : Convex ℝ Δ) (hcd : DifferentiableOn ℂ c Δ) (hε : 0 < ε)
    (hroots : ∀ z ∈ Δ, ∀ w, (poly (c z)).IsRoot w → ‖w‖ < ε / 2) {z₀ : E} (hz₀ : z₀ ∈ Δ) (hsep : (poly (c z₀)).Separable)
    {U : Type} [TopologicalSpace U] {p : U → Complement Δ c ε} (hp : IsCoveringMap p) (hm : ∀ y, Nonempty (Fin m ≃ p ⁻¹' {y})) :
    ∃ (δ : E × ℂ → ℂ) (a : E × ℂ → Fin m → ℂ) (Θ : U → ℂ), DifferentiableOn ℂ δ (halfBox Δ ε) ∧
      (∀ k, DifferentiableOn ℂ (fun v ↦ a v k) (halfBox Δ ε)) ∧ (∃ v ∈ halfBox Δ ε, δ v ≠ 0) ∧
      (∀ v ∈ halfBox Δ ε, δ v ≠ 0 → (poly (c v.1)).eval v.2 ≠ 0 ∧ (poly (a v)).Separable) ∧
      (∀ u, (p u).1 ∈ halfBox Δ ε → δ (p u).1 ≠ 0 → ContinuousAt Θ u) ∧
      (∀ u, (p u).1 ∈ halfBox Δ ε → δ (p u).1 ≠ 0 → (poly (a (p u).1)).IsRoot (Θ u)) ∧
      (∀ u u', (p u).1 ∈ halfBox Δ ε → δ (p u).1 ≠ 0 → p u = p u' → Θ u = Θ u' → u = u') ∧
      ∀ v ∈ halfBox Δ ε, δ v ≠ 0 → ∀ T, (poly (a v)).IsRoot T → ∃ u, (p u).1 = v ∧ Θ u = T := by
  classical
  -- extend the covering to all `w`
  let φ : Δ → Fin n → ℂ := fun z ↦ c z
  have hφ : Continuous φ := continuousOn_iff_continuous_domRestrict.mp hcd.continuousOn
  have : Nonempty Δ := ⟨⟨z₀, hz₀⟩⟩
  have : ContractibleSpace Δ := hconv.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace E := inferInstance
  have : LocallyPathConnectedSpace Δ := hΔ.locallyPathConnectedSpace
  let κ : Space φ → Complement Δ c ε := fun y ↦ ⟨(y.1.1, squeeze ε y.1.2), y.1.1.2, norm_squeeze_lt hε _, fun h ↦ by
    have h1 : ‖squeeze ε y.1.2‖ < ε / 2 := hroots y.1.1 y.1.1.2 _ h
    have h2 : ‖y.1.2‖ ≤ ε / 2 := by
      by_contra hcon
      exact absurd (le_norm_squeeze hε (not_le.mp hcon).le) (not_le.mpr h1)
    have h3 : (poly (c y.1.1)).eval (squeeze ε y.1.2) = 0 := h
    rw [squeeze_of_le hε h2] at h3
    exact y.2 h3⟩
  have hκ : Continuous κ := by
    have h1 := continuous_squeeze hε
    fun_prop
  let U'' := κ.Pullback p
  let p'' : U'' → Space φ := Function.Pullback.fst
  have hp'' : IsCoveringMap p'' := hp.pullbackFst hκ
  have hm'' (y : Space φ) : Nonempty (Fin m ≃ p'' ⁻¹' {y}) := by
    obtain ⟨e⟩ := hm (κ y)
    exact ⟨e.trans (Function.Pullback.fstPreimageEquiv p κ y).symm⟩
  -- a point over which the sheets are separated
  obtain ⟨w₀, hw₀, hw₀'⟩ : ∃ w₀ : ℂ, ‖w₀‖ < ε / 2 ∧ (poly (c z₀)).eval w₀ ≠ 0 := by
    have hfin : {x : ℂ | (poly (c z₀)).IsRoot x}.Finite := finite_setOfPred_isRoot (monic_poly _).ne_zero
    have h1 : Dense ({x : ℂ | (poly (c z₀)).IsRoot x}ᶜ) := hfin.countable.dense_compl ℂ
    obtain ⟨w, hw1, hw2⟩ := h1.inter_open_nonempty (Metric.ball 0 (ε / 2)) Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by positivity)⟩
    exact ⟨w, by simpa using hw1, hw2⟩
  let y₀ : Space φ := ⟨(⟨z₀, hz₀⟩, w₀), hw₀'⟩
  obtain ⟨R₀, R₁, g, K, θ'', hR₀, hR₁, hR₁d, hinj, hloc⟩ := exists_sheetSeparation hm'' hp'' hφ y₀ hsep
  obtain ⟨D₁, P, Q, hD₁, hPQ⟩ := exists_bezout R₁ _ hR₁ hR₁d
  let D : E × ℂ → ℂ := fun v ↦ ev (c v.1, v.2) (eqn n * D₁)
  have hbox : IsOpen (halfBox Δ ε) :=
    (hΔ.preimage continuous_fst).inter (isOpen_lt (continuous_snd.norm) continuous_const)
  have hcdat (v : E × ℂ) (hv : v ∈ halfBox Δ ε) : DifferentiableAt ℂ c v.1 := hcd.differentiableAt (hΔ.mem_nhds hv.1)
  have hD : DifferentiableOn ℂ D (halfBox Δ ε) := fun v hv ↦ (differentiableAt_comp_ev _ (hcdat v hv)).differentiableWithinAt
  have hDne (v : E × ℂ) (hv : D v ≠ 0) : (poly (c v.1)).Separable ∧ (poly (c v.1)).eval v.2 ≠ 0 ∧ ev (c v.1, v.2) D₁ ≠ 0 := by
    have h1 : D v = MvPolynomial.eval (c v.1) (disc n) * (poly (c v.1)).eval v.2 * ev (c v.1, v.2) D₁ := by
      change ev (c v.1, v.2) (eqn n * D₁) = _
      rw [map_mul, ev_eqn]
    rw [h1] at hv
    exact ⟨(eval_disc_ne_zero_iff _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hv)), right_ne_zero_of_mul (left_ne_zero_of_mul hv),
      right_ne_zero_of_mul hv⟩
  -- the function on `U`
  let Uh : Set U := {u | ‖(p u).1.2‖ < ε / 2}
  have hUh : IsOpen Uh := isOpen_lt ((continuous_snd.comp (continuous_subtype_val.comp hp.continuous)).norm) continuous_const
  let j : Uh → U'' := fun u ↦ ⟨(⟨(⟨(p u).1.1, (p u).2.1⟩, (p u).1.2), (p u).2.2.2⟩, u), by
    refine Subtype.ext (Prod.ext rfl ?_)
    exact squeeze_of_le hε (le_of_lt u.2)⟩
  have hj : Continuous j := by
    have h1 := hp.continuous
    fun_prop
  let θ : U → ℂ := fun u ↦ if h : u ∈ Uh then θ'' (j ⟨u, h⟩) else 0
  have hθ (u : U) (h : u ∈ Uh) : θ u = θ'' (j ⟨u, h⟩) := dite_eq_left h
  -- the local form of `θ`
  have hlocal (u₁ : U) (h₁ : u₁ ∈ Uh) (hs : (poly (c (p u₁).1.1)).Separable) : ∃ A ∈ 𝓝 u₁, ∃ (k : ℕ) (τ : Fin k → U → ℂ) (ι : Fin k → ℕ),
      k ≤ K ∧ (∀ i, ι i ≤ m) ∧ (∀ i, ContinuousAt (τ i) u₁) ∧ ∀ a ∈ A,
        (∀ i, R₀.eval₂ (ev (c (p a).1.1, (p a).1.2)) (τ i a) = 0) ∧
        (∀ i, R₁.eval₂ (ev (c (p a).1.1, (p a).1.2)) (τ i a) = 0) ∧ θ a = ∑ i, (ι i : ℂ) * g.eval (τ i a) := by
    obtain ⟨A, hA, k, τ, ι, hk, hι, hτ, hA'⟩ := hloc (j ⟨u₁, h₁⟩) hs
    have h1 : j ⁻¹' A ∈ 𝓝 (⟨u₁, h₁⟩ : Uh) := hj.continuousAt.preimage_mem_nhds hA
    have h2 : ((↑) '' (j ⁻¹' A) : Set U) ∈ 𝓝 u₁ := hUh.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr h1
    have hmem (a : U) (ha : a ∈ ((↑) '' (j ⁻¹' A) : Set U)) : ∃ h : a ∈ Uh, j ⟨a, h⟩ ∈ A := by
      obtain ⟨b, hb, rfl⟩ := ha
      exact ⟨b.2, hb⟩
    let τ' (i : Fin k) (a : U) : ℂ := if h : ∃ h : a ∈ Uh, j ⟨a, h⟩ ∈ A then τ i ⟨j ⟨a, h.choose⟩, h.choose_spec⟩ else 0
    have hτ' (i : Fin k) (a : U) (h : a ∈ Uh) (h' : j ⟨a, h⟩ ∈ A) : τ' i a = τ i ⟨j ⟨a, h⟩, h'⟩ := dite_eq_left ⟨h, h'⟩
    refine ⟨_, h2, k, τ', ι, hk, hι, fun i ↦ ?_, fun a ha ↦ ?_⟩
    · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt h2
      have h3 : ((↑) '' (j ⁻¹' A) : Set U).domRestrict (τ' i) =
          fun a : ((↑) '' (j ⁻¹' A) : Set U) ↦ τ i ⟨j ⟨a, (hmem a a.2).choose⟩, (hmem a a.2).choose_spec⟩ := by
        funext a
        exact hτ' i a _ _
      rw [h3]
      have h4 : Continuous fun a : ((↑) '' (j ⁻¹' A) : Set U) ↦ (⟨a, (hmem a a.2).choose⟩ : Uh) := by fun_prop
      exact (hτ i).comp ((hj.comp h4).subtype_mk _)
    · obtain ⟨h, h'⟩ := hmem a ha
      obtain ⟨e1, e2, e3⟩ := hA' ⟨j ⟨a, h⟩, h'⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [hτ' i a h h']
        exact e1 i
      · rw [hτ' i a h h']
        exact e2 i
      · rw [hθ a h]
        simp only [hτ' _ a h h']
        exact e3
  have hsimple (e : (Fin n → ℂ) × ℂ) (he : ev e D₁ ≠ 0) (t : ℂ) (ht : R₁.eval₂ (ev e) t = 0) : (derivative R₁).eval₂ (ev e) t ≠ 0 := by
    intro h
    have h1 := congrArg (eval₂ (ev e) t) hPQ
    rw [eval₂_add, eval₂_mul, eval₂_mul, ht, h, zero_mul, zero_mul, add_zero, eval₂_C] at h1
    exact he h1.symm
  -- the characteristic polynomial
  have hVs : IsOpen {v : E × ℂ | v.1 ∈ Δ ∧ ‖v.2‖ < ε ∧ (poly (c v.1)).eval v.2 ≠ 0} := by
    have h1 : IsOpen {v : E × ℂ | v.1 ∈ Δ ∧ ‖v.2‖ < ε} :=
      (hΔ.preimage continuous_fst).inter (isOpen_lt (continuous_snd.norm) continuous_const)
    have h2 : ContinuousOn (fun v : E × ℂ ↦ (poly (c v.1)).eval v.2) {v : E × ℂ | v.1 ∈ Δ ∧ ‖v.2‖ < ε} := by
      have h3 (v : E × ℂ) : (poly (c v.1)).eval v.2 = ev (c v.1, v.2) (upoly n) := by rw [ev_apply, map_upoly]
      simp only [h3]
      intro v hv
      exact (differentiableAt_comp_ev _ (hcd.differentiableAt (hΔ.mem_nhds hv.1))).continuousAt.continuousWithinAt
    have h3 := h2.isOpen_inter_preimage h1 (isOpen_ne (x := (0 : ℂ)))
    convert h3 using 1
    ext v
    simp [and_assoc]
  have hcov : IsCoveringMapOn (fun u ↦ (p u).1) {v | v ∈ halfBox Δ ε ∧ D v ≠ 0} := by
    refine (IsCoveringMapOn.of_isCoveringMap_subtype hVs (fun u ↦ (p u).2) hp).mono fun v hv ↦ ?_
    exact ⟨hv.1.1, hv.1.2.trans (by linarith), (hDne v hv.2).2.1⟩
  have hmV (v : E × ℂ) (hv : v ∈ halfBox Δ ε) (hDv : D v ≠ 0) : Nonempty (Fin m ≃ (fun u ↦ (p u).1) ⁻¹' {v}) := by
    obtain ⟨e⟩ := hm ⟨v, hv.1, hv.2.trans (by linarith), (hDne v hDv).2.1⟩
    exact ⟨e.trans (Equiv.subtypeEquivRight fun u ↦ Subtype.ext_iff)⟩
  have hθd : ∀ u : U, (p u).1 ∈ halfBox Δ ε → D (p u).1 ≠ 0 → ∀ ξ : E × ℂ → U, ContinuousAt ξ (p u).1 → ξ (p u).1 = u →
      (∀ᶠ v in 𝓝 (p u).1, (p (ξ v)).1 = v) → DifferentiableAt ℂ (fun v ↦ θ (ξ v)) (p u).1 := by
    intro u hu hDu ξ hξ hξu hξp
    have hξp' : ∀ᶠ v in 𝓝 (p u).1, (p (ξ v)).1 = v := hξp
    obtain ⟨A, hA, k, τ, ι, -, -, hτ, hA'⟩ := hlocal u hu.2 (hDne _ hDu).1
    have hξA : ∀ᶠ v in 𝓝 (p u).1, ξ v ∈ A := hξ.eventually (by
      change A ∈ 𝓝 (ξ (p u).1)
      rw [show ξ (p u).1 = u from hξu]
      exact hA)
    have hτξ (i : Fin k) : DifferentiableAt ℂ (fun v ↦ τ i (ξ v)) (p u).1 := by
      have hroot (v : E × ℂ) (h1 : ξ v ∈ A) (h2 : (p (ξ v)).1 = v) : R₁.eval₂ (ev (c v.1, v.2)) (τ i (ξ v)) = 0 := by
        have h3 := (hA' _ h1).2.1 i
        rwa [h2] at h3
      have hu1 : ξ (p u).1 = u := hξu
      refine differentiableAt_of_simpleRoot (n := R₁.natDegree + 1) (a := fun i v ↦ ev (c v.1, v.2) (R₁.coeff i))
        (fun i ↦ differentiableAt_comp_ev _ (hcdat _ hu)) ?_ ?_ ?_
      · have h1 : ContinuousAt (τ i) (ξ (p u).1) := by
          rw [hu1]
          exact hτ i
        exact h1.comp hξ
      · filter_upwards [hξA, hξp'] with v h1 h2
        have h3 := hroot v h1 h2
        rwa [eval₂_eq_sum_range] at h3
      · have h1 := hsimple (c (p u).1.1, (p u).1.2) (hDne _ hDu).2.2 (τ i u) (by
          have h3 := hroot (p u).1 (by rw [hu1]; exact mem_of_mem_nhds hA) (by rw [hu1])
          rwa [hu1] at h3)
        rw [← eval_map, ← derivative_map, derivative_eval, sum_over_range' _ (by simp) (R₁.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)] at h1
        rw [hu1]
        refine fun h ↦ h1 (Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) h)
        rw [coeff_map, mul_assoc]
    have h1 : DifferentiableAt ℂ (fun v ↦ ∑ i, (ι i : ℂ) * g.eval (τ i (ξ v))) (p u).1 := by
      refine DifferentiableAt.fun_sum fun i _ ↦ ?_
      exact (differentiableAt_const _).mul ((g.differentiable _).comp _ (hτξ i))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hξA] with v hv using (hA' _ hv).2.2
  have hθb : ∀ v ∈ halfBox Δ ε, D v = 0 → ∃ B : ℝ, ∀ᶠ w in 𝓝 v, D w ≠ 0 → ∀ u, (p u).1 = w → ‖θ u‖ ≤ B := by
    intro v hv hDv
    let T : E × ℂ → ℝ := fun w ↦ 1 + ∑ i ∈ Finset.range R₀.natDegree, ‖ev (c w.1, w.2) (R₀.coeff i)‖
    have hT : ContinuousAt T v := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ ↦ ?_)
      exact (differentiableAt_comp_ev _ (hcdat v hv)).continuousAt.norm
    obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) (T v + 1)).exists_bound_of_continuousOn (f := fun t ↦ g.eval t) g.continuous.continuousOn
    refine ⟨K * (m * |G|), ?_⟩
    filter_upwards [hT.eventually_lt (continuousAt_const (y := T v + 1)) (by linarith), hbox.mem_nhds hv] with w hwT hwV hDw u hu
    have hu' : (p u).1 = w := hu
    subst hu'
    obtain ⟨A, hA, k, τ, ι, hk, hι, -, hA'⟩ := hlocal u hwV.2 (hDne _ hDw).1
    obtain ⟨e1, -, e3⟩ := hA' u (mem_of_mem_nhds hA)
    have hτb (i : Fin k) : ‖g.eval (τ i u)‖ ≤ |G| := by
      refine (hG _ ?_).trans (le_abs_self _)
      rw [mem_closedBall_zero_iff]
      have h1 := norm_le_of_isRoot_of_monic (hR₀.map (ev (c (p u).1.1, (p u).1.2))) (t := τ i u) (by
        rw [IsRoot.def, eval_map]
        exact e1 i)
      rw [hR₀.natDegree_map] at h1
      simp only [coeff_map] at h1
      exact h1.trans hwT.le
    rw [e3]
    calc ‖∑ i, (ι i : ℂ) * g.eval (τ i u)‖ ≤ ∑ i : Fin k, ‖(ι i : ℂ) * g.eval (τ i u)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (m : ℝ) * |G| := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (Nat.cast_le.mpr (hι i)) (hτb i) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = k * (m * |G|) := by simp
      _ ≤ K * (m * |G|) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
  obtain ⟨a, had, ha⟩ := exists_sheetPolynomial hbox hD hcov hmV θ hθd hθb
  let δ : E × ℂ → ℂ := fun v ↦ D v * MvPolynomial.eval (a v) (disc m)
  have hδne (v : E × ℂ) (h : δ v ≠ 0) : D v ≠ 0 ∧ (poly (a v)).Separable :=
    ⟨left_ne_zero_of_mul h, (eval_disc_ne_zero_iff _).mp (right_ne_zero_of_mul h)⟩
  have heval (v : E × ℂ) (hv : v ∈ halfBox Δ ε) : DifferentiableAt ℂ (fun v ↦ MvPolynomial.eval (a v) (disc m)) v := by
    have h1 : DifferentiableAt ℂ a v := differentiableAt_pi.mpr fun k ↦ (had k).differentiableAt (hbox.mem_nhds hv)
    have h2 (q : MvPolynomial (Fin m) ℂ) : Differentiable ℂ fun b : Fin m → ℂ ↦ MvPolynomial.eval b q := by
      have h3 := differentiable_ev (n := m) (C q)
      have h4 : Differentiable ℂ fun b : Fin m → ℂ ↦ (b, (0 : ℂ)) := differentiable_id.prodMk (differentiable_const _)
      have h5 := h3.comp h4
      have h6 : (fun b : Fin m → ℂ ↦ MvPolynomial.eval b q) = (fun e ↦ ev e (C q)) ∘ fun b : Fin m → ℂ ↦ (b, (0 : ℂ)) := by
        funext b
        simp [ev_apply]
      rw [h6]
      exact h5
    exact (h2 _ _).comp v h1
  have hΘ (u : U) (hu : (p u).1 ∈ halfBox Δ ε) (hDu : D (p u).1 ≠ 0) (T : ℂ) :
      (poly (a (p u).1)).IsRoot T ↔ ∃ u', p u' = p u ∧ D (p u).1 ^ 2 * θ u' = T := by
    obtain ⟨e⟩ := hmV _ hu hDu
    rw [ha _ hu hDu e, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, Subtype.ext (e i).2, hi.symm⟩
    · rintro ⟨u', hu', rfl⟩
      refine ⟨e.symm ⟨u', congrArg Subtype.val hu'⟩, ?_⟩
      rw [e.apply_symm_apply]
  refine ⟨δ, a, fun u ↦ D (p u).1 ^ 2 * θ u, fun v hv ↦ ?_, had, ⟨(z₀, w₀), ⟨hz₀, hw₀⟩, ?_⟩, fun v hv hδ ↦ ?_, fun u hu hδ ↦ ?_,
    fun u hu hδ ↦ ?_, fun u u' hu hδ hpu hT ↦ ?_, fun v hv hδ T hT ↦ ?_⟩
  · exact ((hD.differentiableAt (hbox.mem_nhds hv)).mul (heval v hv)).differentiableWithinAt
  · -- the point over which the sheets are separated
    have hD₀ : D (z₀, w₀) ≠ 0 := by
      change ev (c z₀, w₀) (eqn n * D₁) ≠ 0
      rw [map_mul, ev_eqn]
      exact mul_ne_zero (mul_ne_zero ((eval_disc_ne_zero_iff _).mpr hsep) hw₀') hD₁
    refine mul_ne_zero hD₀ ((eval_disc_ne_zero_iff _).mpr ?_)
    obtain ⟨e⟩ := hmV (z₀, w₀) ⟨hz₀, hw₀⟩ hD₀
    rw [ha _ ⟨hz₀, hw₀⟩ hD₀ e]
    refine separable_prod_X_sub_C_iff.mpr fun i i' h ↦ e.injective (Subtype.ext ?_)
    have h1 : θ (e i) = θ (e i') := mul_left_cancel₀ (pow_ne_zero 2 hD₀) h
    have hmem (i : Fin m) : (e i : U) ∈ Uh := by
      change ‖(p (e i)).1.2‖ < ε / 2
      rw [show (p (e i)).1 = (z₀, w₀) from (e i).2]
      exact hw₀
    rw [hθ _ (hmem i), hθ _ (hmem i')] at h1
    have hover (i : Fin m) : p'' (j ⟨e i, hmem i⟩) = y₀ := by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (Prod.fst : E × ℂ → E) (e i).2
      · exact congrArg (Prod.snd : E × ℂ → ℂ) (e i).2
    have h2 := hinj (hover i) (hover i') h1
    exact congrArg (fun q : U'' ↦ q.1.2) h2
  · exact ⟨(hDne v (hδne v hδ).1).2.1, (hδne v hδ).2⟩
  · have hD' := (hδne _ hδ).1
    obtain ⟨A, hA, k, τ, ι, -, -, hτ, hA'⟩ := hlocal u hu.2 (hDne _ hD').1
    have h1 : ContinuousAt θ u := by
      have h2 : ContinuousAt (fun u ↦ ∑ i, (ι i : ℂ) * g.eval (τ i u)) u :=
        tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul ((g.continuous.continuousAt).comp (hτ i))
      refine h2.congr ?_
      filter_upwards [hA] with v hv using ((hA' v hv).2.2).symm
    have h2 : ContinuousAt (fun u ↦ D (p u).1) u :=
      ContinuousAt.comp (g := D) (f := fun u ↦ (p u).1) (hD.differentiableAt (hbox.mem_nhds hu)).continuousAt
        (continuous_subtype_val.comp hp.continuous).continuousAt
    exact (h2.pow 2).mul h1
  · exact (hΘ u hu (hδne _ hδ).1 _).mpr ⟨u, rfl, rfl⟩
  · have hD' := (hδne _ hδ).1
    obtain ⟨e⟩ := hmV _ hu hD'
    have h1 := (hδne _ hδ).2
    rw [ha _ hu hD' e] at h1
    have h2 := separable_prod_X_sub_C_iff.mp h1
    have h3 : e.symm ⟨u, rfl⟩ = e.symm ⟨u', (congrArg Subtype.val hpu).symm⟩ := h2 (by
      simp only [Equiv.apply_symm_apply]
      have hT' : D (p u).1 ^ 2 * θ u = D (p u').1 ^ 2 * θ u' := hT
      rwa [← hpu] at hT')
    exact congrArg Subtype.val (e.symm.injective h3)
  · have hD' := (hδne _ hδ).1
    obtain ⟨e⟩ := hmV _ hv hD'
    rw [ha _ hv hD' e, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hT
    obtain ⟨i, -, hi⟩ := hT
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    refine ⟨e i, (e i).2, ?_⟩
    change D (p (e i)).1 ^ 2 * θ (e i) = T
    rw [hi, show (p (e i)).1 = v from (e i).2]

end SGA.SGA1.ExposeXII.SheetSeparation
