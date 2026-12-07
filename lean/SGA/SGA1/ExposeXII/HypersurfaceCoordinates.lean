/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalizationTheorem

/-!
# Coordinates in which a hypersurface lies in the zeros of a squarefree polynomial

Let `δ` be a holomorphic function near `v₀ ∈ ℂᵈ`, with `δ(v₀) = 0`, and not identically zero near `v₀`. There are linear coordinates `(z, w)` around `v₀`,
and a monic polynomial `h_z(w)` whose coefficients are holomorphic functions of `z`, such that near `v₀`: the zeros of `δ` are zeros of `h`, the roots of
`h_z` are small, and some `h_z` is squarefree (`exists_coordinates`).

The polynomial comes from the fact that the zeros of `δ` are finite over the `z`-space (`IsolatedPoint.finite`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial

namespace SGA.SGA1.ExposeXII.HypersurfaceCoordinates

open IsolatedPoint GermLift FiniteModel SquarefreeFamily

/-- A monic polynomial over an integrally closed domain of characteristic zero divides a power of a monic separable polynomial that divides it. -/
lemma exists_squarefree {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A] {h : A[X]} (hm : h.Monic) :
    ∃ h₁ : A[X], h₁.Monic ∧ (h₁.map (algebraMap A (FractionRing A))).Separable ∧ h₁ ∣ h ∧ ∃ N, h ∣ h₁ ^ N := by
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hchar : CharZero K := charZero_of_injective_algebraMap hinj
  let hK : K[X] := h.map (algebraMap A K)
  have hKm : hK.Monic := hm.map _
  let I : Ideal K[X] := (Ideal.span {hK}).radical
  let g : K[X] := Submodule.IsPrincipal.generator I
  have hgI : Ideal.span {g} = I := Ideal.span_singleton_generator I
  have hgh : g ∣ hK := by
    rw [← Ideal.mem_span_singleton, hgI]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  obtain ⟨N, hN⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {hK}) (IsNoetherian.noetherian _)
  have hhg : hK ∣ g ^ N := by
    rw [← Ideal.mem_span_singleton]
    refine hN (Ideal.pow_mem_pow ?_ N)
    change g ∈ I
    rw [← hgI]
    exact Ideal.mem_span_singleton_self _
  have hg0 : g ≠ 0 := fun h0 ↦ hKm.ne_zero (zero_dvd_iff.mp (h0 ▸ hgh))
  have hgsep : g.Separable := by
    rw [PerfectField.separable_iff_squarefree]
    have h1 : IsRadical g := by
      intro n x hx
      rw [← Ideal.mem_span_singleton, hgI] at hx ⊢
      exact (Ideal.radical_isRadical _) ⟨n, hx⟩
    exact h1.squarefree hg0
  obtain ⟨h₁, hh₁⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hm hgh
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hmap : h₁.map (algebraMap A K) = g * C g.leadingCoeff⁻¹ := by
    have h2 : g * C g.leadingCoeff⁻¹ = (h₁.map (algebraMap A K) * C g.leadingCoeff) * C g.leadingCoeff⁻¹ :=
      congrArg (· * C g.leadingCoeff⁻¹) hh₁.symm
    rw [h2, mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, mul_one]
  have hmonK : (h₁.map (algebraMap A K)).Monic := by
    rw [hmap]
    exact monic_mul_leadingCoeff_inv hg0
  have hassoc : Associated (h₁.map (algebraMap A K)) g := by
    rw [hmap]
    exact associated_mul_unit_left _ _ (isUnit_C.mpr (inv_ne_zero hlc).isUnit)
  have hmon : h₁.Monic := monic_of_injective hinj hmonK
  refine ⟨h₁, hmon, ?_, ?_, N, ?_⟩
  · exact hgsep.of_dvd hassoc.dvd
  · exact (map_dvd_map _ hinj hmon).mp (hassoc.dvd.trans hgh)
  · refine (map_dvd_map _ hinj hm).mp ?_
    rw [Polynomial.map_pow]
    exact hhg.trans (pow_dvd_pow_of_dvd hassoc.symm.dvd N)

/-- An element of the maximal ideal of a finite local algebra is a root of a monic polynomial whose other coefficients are in the maximal ideal. -/
lemma exists_monic_of_mem_maximalIdeal (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B] [Module.Finite A B]
    {b : B} (hb : b ∈ IsLocalRing.maximalIdeal B) :
    ∃ p : A[X], p.Monic ∧ aeval b p = 0 ∧ ∀ k < p.natDegree, p.coeff k ∈ IsLocalRing.maximalIdeal A := by
  obtain ⟨k, hk⟩ := FiniteMapSheets.exists_maximalIdeal_pow_le A B
  let k' := k + 1
  have hk' : b ^ k' ∈ (IsLocalRing.maximalIdeal A).map (algebraMap A B) := hk (Ideal.pow_le_pow_right (Nat.le_succ k) (Ideal.pow_mem_pow hb k'))
  let f : Module.End A B := LinearMap.mulLeft A (b ^ k')
  have hf : LinearMap.range f ≤ IsLocalRing.maximalIdeal A • (⊤ : Submodule A B) := by
    rintro _ ⟨x, rfl⟩
    rw [Ideal.smul_top_eq_map]
    exact Ideal.mul_mem_right _ _ hk'
  obtain ⟨p, hp, -, hpc, hp0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A f (IsLocalRing.maximalIdeal A) hf
  have hp1 : aeval (b ^ k') p = 0 := by
    have h1 := congrArg (fun φ : Module.End A B ↦ φ 1) hp0
    have h2 : aeval f p = LinearMap.mulLeft A (aeval (b ^ k') p) := by
      have h3 := aeval_algHom_apply (Algebra.lmul A B) (b ^ k') p
      exact h3
    rw [h2] at h1
    simpa using h1
  have hk0 : k' ≠ 0 := Nat.succ_ne_zero k
  refine ⟨expand A k' p, hp.expand (Nat.pos_of_ne_zero hk0), by rw [expand_aeval, hp1], fun l hl ↦ ?_⟩
  rw [natDegree_expand] at hl
  rw [coeff_expand (Nat.pos_of_ne_zero hk0)]
  split_ifs with hdvd
  · have h1 : l / k' < p.natDegree := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hl)
    have h2 := hpc (l / k')
    exact (Ideal.pow_le_self (by omega)) h2
  · exact zero_mem _

/-- The roots of a monic polynomial with small coefficients are small. -/
lemma norm_lt_of_coeff_lt {n : ℕ} (c : Fin n → ℂ) {η ε : ℝ} (hε : 0 < ε) (hc : ∀ k, ‖c k‖ ≤ η) (hη : η * ∑ k : Fin n, (ε⁻¹) ^ (n - (k : ℕ)) < 1) {w : ℂ}
    (hw : (poly c).IsRoot w) : ‖w‖ < ε := by
  by_contra! hcon
  have hw0 : 0 < ‖w‖ := hε.trans_le hcon
  have h1 : w ^ n = -∑ k : Fin n, c k * w ^ (k : ℕ) := by
    have h2 := hw
    rw [IsRoot.def, poly, eval_add, eval_pow, eval_X, eval_finsetSum] at h2
    simp only [eval_mul, eval_C, eval_pow, eval_X] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h2 : ‖w‖ ^ n ≤ ∑ k : Fin n, η * ‖w‖ ^ (k : ℕ) := by
    rw [← norm_pow, h1, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc k) (by positivity)
  have h3 (k : Fin n) : ‖w‖ ^ (k : ℕ) ≤ ‖w‖ ^ n * (ε⁻¹) ^ (n - (k : ℕ)) := by
    have h4 : ‖w‖ ^ n = ‖w‖ ^ (k : ℕ) * ‖w‖ ^ (n - (k : ℕ)) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    have h5 : 1 ≤ ‖w‖ ^ (n - (k : ℕ)) * (ε⁻¹) ^ (n - (k : ℕ)) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hε, one_mul]
      exact hcon
    rw [h4, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h5
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Finset.univ_eq_empty, Finset.sum_empty, neg_zero] at h1
    exact one_ne_zero h1
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hc ⟨0, hn⟩)
  have h6 : ‖w‖ ^ n ≤ ‖w‖ ^ n * (η * ∑ k : Fin n, (ε⁻¹) ^ (n - (k : ℕ))) := by
    refine h2.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc η * ‖w‖ ^ (k : ℕ) ≤ η * (‖w‖ ^ n * (ε⁻¹) ^ (n - (k : ℕ))) := mul_le_mul_of_nonneg_left (h3 k) hη0
      _ = ‖w‖ ^ n * (η * (ε⁻¹) ^ (n - (k : ℕ))) := by ring
  have h7 : 0 < ‖w‖ ^ n := by positivity
  have h8 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hη h7) (by rw [mul_one])
  linarith

/-- Linear coordinates in which a given direction is the last one. -/
lemma exists_linearEquiv {e : ℕ} {u : Fin (e + 1) → ℂ} (hu : u ≠ 0) :
    ∃ A : (Fin (e + 1) → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ, ∀ t : ℂ, A (t • u) = (0, t) := by
  obtain ⟨L, hL⟩ := exists_linearMap_ker hu
  have hLu : L u = 0 := by
    -- the kernel has dimension at least one
    by_contra hne
    have hker : LinearMap.ker (L : (Fin (e + 1) → ℂ) →ₗ[ℂ] (Fin e → ℂ)) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨s, hs⟩ := hL x hx
      have h1 : s • L u = 0 := by
        rw [← map_smul, ← hs]
        exact hx
      rcases smul_eq_zero.mp h1 with h2 | h2
      · rw [hs, h2, zero_smul]
      · exact (hne h2).elim
    have h2 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h2
    omega
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hcon
    exact hu (funext hcon)
  let l : (Fin (e + 1) → ℂ) →L[ℂ] ℂ := (u i)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (e + 1) ↦ ℂ) i
  have hlu : l u = 1 := by
    change (u i)⁻¹ * u i = 1
    exact inv_mul_cancel₀ hi
  let A₀ : (Fin (e + 1) → ℂ) →ₗ[ℂ] (Fin e → ℂ) × ℂ := (L.prod l : (Fin (e + 1) → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ)
  have hA₀ : Function.Injective A₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : L x = 0 := congrArg Prod.fst hx
    have h2 : l x = 0 := congrArg Prod.snd hx
    obtain ⟨s, hs⟩ := hL x h1
    rw [hs, map_smul, hlu, smul_eq_mul, mul_one] at h2
    rw [hs, h2, zero_smul]
  have hdim : Module.finrank ℂ (Fin (e + 1) → ℂ) = Module.finrank ℂ ((Fin e → ℂ) × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
  refine ⟨(LinearMap.linearEquivOfInjective A₀ hA₀ hdim).toContinuousLinearEquiv, fun t ↦ ?_⟩
  change A₀ (t • u) = (0, t)
  refine Prod.ext ?_ ?_
  · change L (t • u) = 0
    rw [map_smul, hLu, smul_zero]
  · change l (t • u) = t
    rw [map_smul, hlu, smul_eq_mul, mul_one]

lemma isLocalRing_fiber {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) (a : D.zeroSet) : IsLocalRing (D.Fiber a) := inferInstance

/-- The zeros of a holomorphic function, as a local model. -/
def zeroLocus {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V) {δ : (Fin d → ℂ) → ℂ} (hδ : ∀ v ∈ V, AnalyticAt ℂ δ v) : LocalModelData ℂ (Fin d → ℂ) :=
  ⟨V, hV, 1, fun _ ↦ δ, fun _ ↦ hδ⟩

/-- A power of a class that is zero: the function vanishes near the point. -/
lemma eventually_eq_zero_of_pow {n : ℕ} {D : LocalModelData ℂ (Fin n → ℂ)} {a : D.zeroSet} {H : (Fin n → ℂ) → ℂ} (hH : AnalyticAt ℂ H a) {N : ℕ}
    (h : D.classOf a H hH ^ N = 0) : ∀ᶠ y : D.zeroSet in 𝓝 a, H y = 0 := by
  have hpow (k : ℕ) : D.classOf a (fun w ↦ H w ^ k) (hH.pow k) = D.classOf a H hH ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, ← D.classOf_one a]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_zero _)
    | succ k ih =>
      rw [pow_succ, ← ih, ← D.classOf_mul]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_succ _ _)
  obtain ⟨b, hb, hb'⟩ := D.exists_eq_sum_of_classOf_eq_zero (hH.pow N) ((hpow N).trans h)
  filter_upwards [(continuous_subtype_val.tendsto a).eventually hb'] with y hy
  have h1 : H y ^ N = 0 := hy.trans (Finset.sum_eq_zero fun i _ ↦ by rw [D.f_eq_zero, mul_zero])
  exact eq_zero_of_pow_eq_zero h1

/-- A polynomial that is separable over the fraction field of the germs is squarefree at some point of every ball. -/
lemma exists_separable {e n : ℕ} {z₁ : Fin e → ℂ} {c : (Fin e → ℂ) → Fin n → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ k, ∀ z ∈ Metric.ball z₁ ρ, AnalyticAt ℂ (fun z ↦ c z k) z) {p : (Germs z₁)[X]}
    (hp : germPoly hc (Metric.mem_ball_self hρ) = p) (hpm : p.Monic) (hpd : p.natDegree = n)
    (hs : (p.map (algebraMap (Germs z₁) (FractionRing (Germs z₁)))).Separable) : ∃ z ∈ Metric.ball z₁ ρ, (poly (c z)).Separable := by
  by_contra! hcon
  have hsub : Metric.ball z₁ ρ ⊆ Metric.ball z₁ ρ := Set.Subset.rfl
  let P := sectionPoly (v₀ := z₁) hc hsub
  let rs := P.resultant (derivative P) n (n - 1)
  have hzero : rs = 0 := by
    refine Subtype.ext (funext fun z ↦ ?_)
    have h1 : evalAt z rs = (poly (c z.1)).resultant (derivative (poly (c z.1))) := by
      rw [natDegree_derivative, natDegree_poly, ← map_sectionPoly_evalAt hc hsub z, derivative_map, resultant_map_map]
    have h2 : (poly (c z.1)).resultant (derivative (poly (c z.1))) = 0 := by
      by_contra h3
      rw [resultant_eq_zero_iff, not_and, not_not] at h3
      exact hcon z.1 z.2 (h3 (Or.inl (monic_poly _).ne_zero))
    exact h1.trans h2
  have hres : p.resultant (derivative p) n (n - 1) = 0 := by
    rw [← hp, ← map_sectionPoly_gam hc (Metric.mem_ball_self hρ) hρ hsub, derivative_map, resultant_map_map]
    exact (congrArg (gam hρ) hzero).trans (map_zero _)
  have hchar : CharZero (FractionRing (Germs z₁)) := charZero_of_injective_algebraMap (IsFractionRing.injective (Germs z₁) _)
  have h4 : (p.map (algebraMap (Germs z₁) (FractionRing (Germs z₁)))).resultant
      (derivative (p.map (algebraMap (Germs z₁) (FractionRing (Germs z₁))))) = 0 := by
    rw [natDegree_derivative, hpm.natDegree_map, hpd, derivative_map, resultant_map_map, hres, map_zero]
  rw [resultant_eq_zero_iff] at h4
  exact h4.2 hs

/-- **Coordinates for a hypersurface**: near a zero of `δ`, the zeros of `δ` are zeros of a monic polynomial in the last coordinate. Its roots are
small, and it is squarefree at some point. -/
theorem exists_coordinates {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V) {δ : (Fin d → ℂ) → ℂ} (hδ : ∀ v ∈ V, AnalyticAt ℂ δ v) {v₀ : Fin d → ℂ}
    (hv₀ : v₀ ∈ V) (h0 : δ v₀ = 0) (hne : ∃ᶠ v in 𝓝 v₀, δ v ≠ 0) :
    ∃ (e n : ℕ) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ) (c : (Fin e → ℂ) → Fin n → ℂ) (ρ ε : ℝ), 0 < ρ ∧ 0 < ε ∧
      DifferentiableOn ℂ c (Metric.ball 0 ρ) ∧ (∀ z ∈ Metric.ball 0 ρ, ∀ w, (poly (c z)).IsRoot w → ‖w‖ < ε / 2) ∧
      (∃ z₀ ∈ Metric.ball 0 ρ, (poly (c z₀)).Separable) ∧
      ∀ v, (A (v - v₀)).1 ∈ Metric.ball 0 ρ → ‖(A (v - v₀)).2‖ < ε → v ∈ V ∧ (δ v = 0 → (poly (c (A (v - v₀)).1)).eval (A (v - v₀)).2 = 0) := by
  classical
  -- a direction in which `δ` is not identically zero
  obtain ⟨R, hR, hRδ⟩ := Metric.nhds_basis_ball.mem_iff.mp (hδ v₀ hv₀).eventually_analyticAt
  obtain ⟨v₁, hv₁, hv₁R⟩ := (hne.and_eventually (Metric.ball_mem_nhds v₀ hR)).exists
  let u : Fin d → ℂ := v₁ - v₀
  have hu : u ≠ 0 := fun h ↦ hv₁ (by rw [sub_eq_zero.mp h, h0])
  rcases d with _ | e
  · exact (hu (Subsingleton.elim _ _)).elim
  obtain ⟨A, hA⟩ := exists_linearEquiv hu
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let g : ℂ → ℂ := fun s ↦ δ (v₀ + s • u)
  have hmem (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (R / ‖u‖)) : v₀ + s • u ∈ Metric.ball v₀ R := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hun] at hs
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact hs
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 (R / ‖u‖)) := fun s hs ↦
    AnalyticAt.comp (g := δ) (f := fun s : ℂ ↦ v₀ + s • u) (hRδ (hmem s hs)) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have h1R : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (R / ‖u‖) := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hun, one_mul]
    exact mem_ball_iff_norm.mp hv₁R
  have h0R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R / ‖u‖) := Metric.mem_ball_self (by positivity)
  have hgne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g s ≠ 0 := by
    rcases (hg 0 h0R).eventually_eq_zero_or_eventually_ne_zero with h | h
    · refine (hv₁ ?_).elim
      have h2 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero Metric.isPreconnected_ball h0R h h1R
      change δ (v₀ + (1 : ℂ) • u) = 0 at h2
      rwa [one_smul, add_sub_cancel] at h2
    · exact h
  obtain ⟨η₀, hη₀, hη₀g⟩ := Metric.mem_nhdsWithin_iff.mp hgne
  -- the zeros of `δ`, and the projection
  let D := zeroLocus hV hδ
  let a : D.zeroSet := ⟨v₀, hv₀, fun _ ↦ h0⟩
  let T : (Fin (e + 1) → ℂ) → (Fin e → ℂ) × ℂ := fun v ↦ A (v - v₀)
  have hTan (v) : AnalyticAt ℂ T v := (A : (Fin (e + 1) → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ).analyticAt _ |>.comp (analyticAt_id.sub analyticAt_const)
  have hT0 : T v₀ = 0 := by
    change A (v₀ - v₀) = 0
    rw [sub_self, map_zero]
  let Φ : (Fin (e + 1) → ℂ) → Fin e → ℂ := fun v ↦ (T v).1
  let G : (Fin (e + 1) → ℂ) → ℂ := fun v ↦ (T v).2
  have hΦ : AnalyticAt ℂ Φ a := analyticAt_fst.comp (hTan v₀)
  have hG : AnalyticAt ℂ G a := analyticAt_snd.comp (hTan v₀)
  have hΦ0 : Φ a = 0 := congrArg Prod.fst hT0
  have hG0 : G a = 0 := congrArg Prod.snd hT0
  have hiso : ∀ᶠ y in 𝓝 a, Φ (y : D.zeroSet).1 = 0 → y = a := by
    have hGc : Tendsto (fun y : D.zeroSet ↦ G y.1) (𝓝 a) (𝓝 0) := by
      have h2 := hG.continuousAt.tendsto.comp (continuous_subtype_val.tendsto a)
      rwa [hG0] at h2
    filter_upwards [hGc.eventually (Metric.ball_mem_nhds 0 hη₀)] with y hy hy0
    have h2 : T y.1 = A (G y.1 • u) := by
      rw [hA]
      exact Prod.ext hy0 rfl
    have h3 : y.1 = v₀ + G y.1 • u := by
      have h4 := A.injective h2
      rw [← h4]
      abel
    have h5 : G y.1 = 0 := by
      by_contra hne0
      refine hη₀g ⟨hy, hne0⟩ ?_
      change δ (v₀ + G y.1 • u) = 0
      rw [← h3]
      exact y.2.2 (0 : Fin 1)
    refine Subtype.ext ?_
    rw [h3, h5, zero_smul, add_zero]
  -- the monic equation of the last coordinate
  let Gm := Germs (Φ a)
  let _ : Algebra Gm (D.Fiber a) := (germMap D a hΦ).toAlgebra
  have hfin : Module.Finite Gm (D.Fiber a) := IsolatedPoint.finite hΦ hΦ0 hiso
  have hFa : IsLocalRing (D.Fiber a) := isLocalRing_fiber D a
  let γ : D.Fiber a := D.classOf a G hG
  have hγ : γ ∈ IsLocalRing.maximalIdeal (D.Fiber a) := by
    rw [mem_maximalIdeal_fiber_iff, evalFiber_classOf]
    exact hG0
  obtain ⟨p, hp, hp0, hpc⟩ := exists_monic_of_mem_maximalIdeal Gm (D.Fiber a) hγ
  obtain ⟨h₁, hh₁, hsep, hdvd, N, hN⟩ := exists_squarefree hp
  let n := h₁.natDegree
  choose c' hc' hcc' using fun k : Fin n ↦ exists_germOf_eq (h₁.coeff k)
  -- the coefficients vanish at the centre
  let evs : Gm →+* ℂ := evalStalk (Φ a)
  have hpX : p.map evs = Polynomial.X ^ p.natDegree := by
    ext k
    rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy k p.natDegree with hk | hk | hk
    · rw [ite_eq_right hk.ne]
      exact (mem_maximalIdeal_stalk_iff _).mp (hpc k hk)
    · rw [hk, hp.coeff_natDegree, map_one, ite_eq_left rfl]
    · rw [coeff_eq_zero_of_natDegree_lt hk, map_zero, ite_eq_right hk.ne']
  have hh₁X : h₁.map evs = Polynomial.X ^ n := by
    have h2 : h₁.map evs ∣ Polynomial.X ^ p.natDegree := by
      rw [← hpX]
      exact Polynomial.map_dvd evs hdvd
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X _).mp h2
    have h3 : h₁.map evs = Polynomial.X ^ i := eq_of_monic_of_associated (hh₁.map evs) (monic_X_pow i) hi
    have h4 := congrArg natDegree h3
    rw [hh₁.natDegree_map, natDegree_X_pow] at h4
    rw [h3, ← h4]
  have hc'0 (k : Fin n) : c' k (Φ a) = 0 := by
    have h2 := congrArg (fun q : ℂ[X] ↦ q.coeff k) hh₁X
    simp only [coeff_map, coeff_X_pow] at h2
    rw [ite_eq_right k.2.ne, ← hcc' k] at h2
    exact (evalStalk_germOf (c' k) (hc' k)).symm.trans h2
  -- the equation on the zeros of `δ`
  have hcΦ (k : Fin n) : AnalyticAt ℂ (fun v ↦ c' k (Φ v)) a := (hc' k).comp hΦ
  let H : (Fin (e + 1) → ℂ) → ℂ := fun v ↦ G v ^ n + ∑ k, c' k (Φ v) * G v ^ (k : ℕ)
  have hsum : AnalyticAt ℂ (fun v ↦ ∑ k, c' k (Φ v) * G v ^ (k : ℕ)) a := Finset.univ.analyticAt_fun_sum fun k _ ↦ (hcΦ k).mul (hG.pow _)
  have hH : AnalyticAt ℂ H a := (hG.pow _).add hsum
  have hGpow (k : ℕ) : D.classOf a (fun w ↦ G w ^ k) (hG.pow k) = γ ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, ← D.classOf_one a]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_zero _)
    | succ k ih =>
      rw [pow_succ, ← ih, ← D.classOf_mul]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_succ _ _)
  have hHγ : D.classOf a H hH = aeval γ h₁ := by
    have h2 : D.classOf a H hH = D.classOf a (fun w ↦ G w ^ n) (hG.pow n) + D.classOf a _ hsum := (D.classOf_add (hG.pow n) hsum).symm ▸ rfl
    rw [h2, hGpow, classOf_sum_pow D a (fun k v ↦ c' k (Φ v)) hcΦ G hG, aeval_eq_sum_range, Finset.sum_range_succ, hh₁.coeff_natDegree, one_smul,
      Finset.sum_range]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl)
    rw [Algebra.smul_def, ← hcc' k]
    exact congrArg (· * γ ^ (k : ℕ)) (germMap_germOf D a hΦ (c' k) (hc' k)).symm
  have hHzero : ∀ᶠ y : D.zeroSet in 𝓝 a, H y = 0 := by
    refine eventually_eq_zero_of_pow hH (N := N) ?_
    rw [hHγ, ← map_pow]
    obtain ⟨q, hq⟩ := hN
    rw [hq, map_mul, hp0, zero_mul]
  -- a box
  obtain ⟨M, hM, hMsub⟩ := mem_nhds_subtype _ _ _ |>.mp hHzero
  let Ah : (Fin (e + 1) → ℂ) ≃ₜ (Fin e → ℂ) × ℂ := (Homeomorph.subRight v₀).trans A.toHomeomorph
  have hAh (v) : Ah v = T v := rfl
  have hMV : M ∩ V ∈ 𝓝 v₀ := inter_mem hM (hV.mem_nhds hv₀)
  have hMA : Ah.symm ⁻¹' (M ∩ V) ∈ 𝓝 (0 : (Fin e → ℂ) × ℂ) := by
    have h2 : Ah.symm 0 = v₀ := by
      rw [Homeomorph.symm_apply_eq, hAh, hT0]
    refine Ah.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [h2]
    exact hMV
  obtain ⟨ε, hε, hεsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hMA
  obtain ⟨η, hη, hηsum⟩ : ∃ η > 0, η * ∑ k : Fin n, ((ε / 2)⁻¹) ^ (n - (k : ℕ)) < 1 := by
    let S : ℝ := ∑ k : Fin n, ((ε / 2)⁻¹) ^ (n - (k : ℕ))
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by positivity
    refine ⟨(S + 1)⁻¹, by positivity, ?_⟩
    change (S + 1)⁻¹ * S < 1
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hcnear : ∀ᶠ z in 𝓝 (Φ a), ∀ k, AnalyticAt ℂ (c' k) z ∧ ‖c' k z‖ < η := eventually_all.mpr fun k ↦
    (hc' k).eventually_analyticAt.and ((hc' k).continuousAt.norm.eventually_lt continuousAt_const (by rw [hc'0, norm_zero]; exact hη))
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hcnear
  let ρ := min ρ₁ ε
  have hρ : 0 < ρ := lt_min hρ₁ hε
  let c : (Fin e → ℂ) → Fin n → ℂ := fun z k ↦ c' k z
  have hball : Metric.ball (Φ a) ρ = Metric.ball 0 ρ := by rw [hΦ0]
  have hcan (z) (hz : z ∈ Metric.ball (Φ a) ρ) (k) : AnalyticAt ℂ (c' k) z ∧ ‖c' k z‖ < η := hρ₁sub (Metric.ball_subset_ball (min_le_left _ _) hz) k
  refine ⟨e, n, A, c, ρ, ε, hρ, hε, ?_, ?_, ?_, fun v hv1 hv2 ↦ ?_⟩
  · rw [← hball]
    intro z hz
    exact (differentiableAt_pi.mpr fun k ↦ (hcan z hz k).1.differentiableAt).differentiableWithinAt
  · rw [← hball]
    intro z hz w hw
    exact norm_lt_of_coeff_lt (c z) (by positivity) (fun k ↦ (hcan z hz k).2.le) hηsum hw
  · rw [← hball]
    refine exists_separable hρ (c := c) (fun k z hz ↦ (hcan z hz k).1) ?_ hh₁ rfl hsep
    have h2 : germPoly (a := c) (fun k z hz ↦ (hcan z hz k).1) (Metric.mem_ball_self hρ) = h₁ := by
      rw [germPoly]
      conv_rhs => rw [hh₁.as_sum, Finset.sum_range]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hcc' k]
    exact h2
  · have h2 : T v ∈ Metric.ball (0 : (Fin e → ℂ) × ℂ) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      refine max_lt ?_ hv2
      exact (mem_ball_zero_iff.mp hv1).trans_le (min_le_right _ _)
    have h3 := hεsub h2
    have h4 : Ah.symm (T v) = v := by rw [← hAh, Homeomorph.symm_apply_apply]
    rw [Set.mem_preimage, h4] at h3
    refine ⟨h3.2, fun hδv ↦ ?_⟩
    have h5 : H v = 0 := hMsub (show (⟨v, h3.2, fun _ ↦ hδv⟩ : D.zeroSet) ∈ Subtype.val ⁻¹' M from h3.1)
    rw [poly, eval_add, eval_pow, eval_X, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact h5

end SGA.SGA1.ExposeXII.HypersurfaceCoordinates
