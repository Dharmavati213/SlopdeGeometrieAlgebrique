/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import SGA.Foundations.Analytic.Nullstellensatz
import SGA.Foundations.Analytic.Osgood
import SGA.Foundations.Analytic.SheetSums
import SGA.Foundations.Analytic.WeaklyHolomorphicAlgebra

/-!
# Weakly holomorphic functions are meromorphic

Let `P = (s₁, …, sₘ)` be a prime ideal of `ℂ{z}` with zero set `Z` near `0`, and `h ∉ P`. Let `φ` be a function that is
bounded and locally holomorphic on `Z ∖ {h = 0}` near `0`. Then there are `a, b ∈ ℂ{z}`, `b ∉ P`, with `b φ = a` on
`Z ∖ {h = 0}` near `0` (`AnalyticGeometry.weaklyHolomorphicPrime`).

## Proof

Induction on the number of variables, as for Rückert's Nullstellensatz.

* If `P = 0`, the function `h² φ` extends to a holomorphic function (`differentiableAt_sq_mul`).
* Otherwise, after a linear change of coordinates, `P ⊆ ℂ{z, y}` contains a Weierstrass polynomial in `y`. Let
  `Q = P ∩ ℂ{z}`. Let `μ(z, y)` be a polynomial in `y` of least degree with `μ ∈ P` and with a leading coefficient `c ∉ Q`.
  Over a point `z` of the zero set of `Q` where some `H ∉ Q` is not zero, the points of `Z` near `0` are the `(z, t)` with
  `μ(z, t) = 0`, and these roots are simple. So the sums `∑ₜ φ(z, t) tᵏ` are bounded and locally holomorphic on the zero
  set of `Q`, off `H = 0`. By induction they are quotients of convergent power series. Interpolation gives `φ` back
  (`sum_roots_interpolation`).
-/

open scoped NNReal ENNReal Topology
open Filter Finset MvPowerSeries

noncomputable section

namespace AnalyticGeometry

/-! ### The statement -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Near `z`, the function `φ` agrees on `Z` with a holomorphic function. -/
def IsLocallyHolomorphicAt (Z : E → Prop) (φ : E → ℂ) (z : E) : Prop :=
  ∃ F : E → ℂ, (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w) ∧ ∀ᶠ w in 𝓝 z, Z w → φ w = F w

/-- The function `φ` is bounded and locally holomorphic on `Z ∖ {h = 0}`, near `0`. -/
structure IsWeaklyHolomorphic (Z : E → Prop) (h φ : E → ℂ) : Prop where
  holomorphic : ∀ᶠ z in 𝓝 (0 : E), Z z → h z ≠ 0 → IsLocallyHolomorphicAt Z φ z
  bounded : ∃ C : ℝ, ∀ᶠ z in 𝓝 (0 : E), Z z → h z ≠ 0 → ‖φ z‖ ≤ C

end Defs

/-- Weakly holomorphic functions on the zero set of a prime ideal of `ℂ{z_σ}` are meromorphic. -/
def WeaklyHolomorphicPrime (σ : Type) [Fintype σ] : Prop :=
  ∀ (P : Ideal (convergent σ ℂ)), P.IsPrime → ∀ (ι : Type) [Fintype ι] (s : ι → convergent σ ℂ),
    Ideal.span (Set.range s) = P → ∀ h ∉ P, ∀ φ : (σ → ℂ) → ℂ,
      IsWeaklyHolomorphic (ZeroLocus s) (tsumEval h.1) φ →
        ∃ a b : convergent σ ℂ, b ∉ P ∧ ∀ᶠ z in 𝓝 (0 : σ → ℂ), ZeroLocus s z → tsumEval h.1 z ≠ 0 →
          tsumEval b.1 z * φ z = tsumEval a.1 z

/-! ### Changes of coordinates -/

section Transport

variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- A change of coordinates: the statement for `P` follows from the statement for the image of `P`. -/
lemma transportWeaklyHolomorphic (Φ : convergent σ ℂ ≃+* convergent τ ℂ) (L : (τ → ℂ) ≃L[ℂ] (σ → ℂ))
    (hΦ : ∀ f, ∀ᶠ w in 𝓝 (0 : τ → ℂ), tsumEval (Φ f).1 w = tsumEval f.1 (L w))
    (P : Ideal (convergent σ ℂ)) (ι : Type) [Finite ι] (s : ι → convergent σ ℂ)
    (hs : Ideal.span (Set.range s) = P) (h : convergent σ ℂ) (hh : h ∉ P) (φ : (σ → ℂ) → ℂ)
    (hφ : IsWeaklyHolomorphic (ZeroLocus s) (tsumEval h.1) φ)
    (H : ∀ s' : ι → convergent τ ℂ, Ideal.span (Set.range s') = P.map Φ → ∀ h' ∉ P.map Φ, ∀ φ' : (τ → ℂ) → ℂ,
      IsWeaklyHolomorphic (ZeroLocus s') (tsumEval h'.1) φ' →
        ∃ a b : convergent τ ℂ, b ∉ P.map Φ ∧ ∀ᶠ z in 𝓝 (0 : τ → ℂ), ZeroLocus s' z → tsumEval h'.1 z ≠ 0 →
          tsumEval b.1 z * φ' z = tsumEval a.1 z) :
    ∃ a b : convergent σ ℂ, b ∉ P ∧ ∀ᶠ z in 𝓝 (0 : σ → ℂ), ZeroLocus s z → tsumEval h.1 z ≠ 0 →
      tsumEval b.1 z * φ z = tsumEval a.1 z := by
  have hs' : Ideal.span (Set.range (Φ ∘ s)) = P.map Φ := by
    rw [Set.range_comp, ← Ideal.map_span, hs]
  have hmem (f : convergent σ ℂ) (hf : Φ f ∈ P.map Φ) : f ∈ P := by
    rw [Ideal.mem_map_of_equiv] at hf
    obtain ⟨x, hx, hxf⟩ := hf
    exact Φ.injective hxf ▸ hx
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    have := L.continuous.tendsto 0
    rwa [map_zero] at this
  have hL' : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    have := L.symm.continuous.tendsto 0
    rwa [map_zero] at this
  have hZ : ∀ᶠ w in 𝓝 (0 : τ → ℂ), (ZeroLocus (Φ ∘ s) w ↔ ZeroLocus s (L w)) ∧
      tsumEval (Φ h).1 w = tsumEval h.1 (L w) := by
    filter_upwards [eventually_all.mpr fun i ↦ hΦ (s i), hΦ h] with w h₁ h₂
    exact ⟨⟨fun hw i ↦ (h₁ i).symm.trans (hw i), fun hw i ↦ (h₁ i).trans (hw i)⟩, h₂⟩
  have hφ' : IsWeaklyHolomorphic (ZeroLocus (Φ ∘ s)) (tsumEval (Φ h).1) (fun w ↦ φ (L w)) := by
    constructor
    · filter_upwards [hL.eventually hφ.holomorphic, hZ.eventually_nhds] with w h₁ h₂ hw hhw
      have h₀ := h₂.self_of_nhds
      obtain ⟨F, hF, hF'⟩ := h₁ (h₀.1.mp hw) (by rwa [← h₀.2])
      refine ⟨fun w ↦ F (L w), ?_, ?_⟩
      · filter_upwards [L.continuous.continuousAt.eventually hF] with v hv
        exact hv.comp v L.differentiableAt
      · filter_upwards [L.continuous.continuousAt.eventually hF', h₂] with v hv hv' hvZ
        exact hv (hv'.1.mp hvZ)
    · obtain ⟨C, hC⟩ := hφ.bounded
      refine ⟨C, ?_⟩
      filter_upwards [hL.eventually hC, hZ] with w h₁ h₂ hw hhw
      exact h₁ (h₂.1.mp hw) (by rwa [← h₂.2])
  obtain ⟨a, b, hb, hab⟩ := H (Φ ∘ s) hs' (Φ h) (fun hf ↦ hh (hmem h hf)) _ hφ'
  refine ⟨Φ.symm a, Φ.symm b, fun hbP ↦ hb ?_, ?_⟩
  · have := Ideal.mem_map_of_mem Φ hbP
    rwa [RingEquiv.apply_symm_apply] at this
  · have ha' := hΦ (Φ.symm a)
    have hb' := hΦ (Φ.symm b)
    rw [RingEquiv.apply_symm_apply] at ha' hb'
    filter_upwards [hL'.eventually hab, hL'.eventually hZ, hL'.eventually ha', hL'.eventually hb']
      with z h₁ h₂ h₃ h₄ hz hhz
    rw [ContinuousLinearEquiv.apply_symm_apply] at h₁ h₂ h₃ h₄
    rw [← h₃, ← h₄]
    exact h₁ (h₂.1.mpr hz) (by rwa [h₂.2])

/-- The statement does not depend on the coordinates. -/
lemma weaklyHolomorphicPrime_of_equiv (Φ : convergent σ ℂ ≃+* convergent τ ℂ) (L : (τ → ℂ) ≃L[ℂ] (σ → ℂ))
    (hΦ : ∀ f, ∀ᶠ w in 𝓝 (0 : τ → ℂ), tsumEval (Φ f).1 w = tsumEval f.1 (L w))
    (H : WeaklyHolomorphicPrime τ) : WeaklyHolomorphicPrime σ := by
  intro P hP ι _ s hs h hh φ hφ
  exact transportWeaklyHolomorphic Φ L hΦ P ι s hs h hh φ hφ
    (H _ (Ideal.map_isPrime_of_equiv Φ) ι)

end Transport

/-! ### The zero ideal -/

section Bot

variable {σ : Type} [Fintype σ]

/-- A bounded holomorphic function off the zero set of `h`, multiplied by `h²`, extends. -/
lemma exists_of_eq_bot {ι : Type} (s : ι → convergent σ ℂ) (hs : Ideal.span (Set.range s) = ⊥)
    {h : convergent σ ℂ} (hh : h ≠ 0) {φ : (σ → ℂ) → ℂ}
    (hφ : IsWeaklyHolomorphic (ZeroLocus s) (tsumEval h.1) φ) :
    ∃ a b : convergent σ ℂ, b ∉ (⊥ : Ideal (convergent σ ℂ)) ∧ ∀ᶠ z in 𝓝 (0 : σ → ℂ), ZeroLocus s z →
      tsumEval h.1 z ≠ 0 → tsumEval b.1 z * φ z = tsumEval a.1 z := by
  classical
  have hZ (z : σ → ℂ) : ZeroLocus s z := fun i ↦ by
    have : s i ∈ Ideal.span (Set.range s) := Ideal.subset_span ⟨i, rfl⟩
    rw [hs, Ideal.mem_bot] at this
    rw [this]
    simp [tsumEval]
  let φ' : (σ → ℂ) → ℂ := fun z ↦ if tsumEval h.1 z = 0 then 0 else φ z
  let G : (σ → ℂ) → ℂ := fun z ↦ tsumEval h.1 z ^ 2 * φ' z
  obtain ⟨C, hC⟩ := hφ.bounded
  have hhan : ∀ᶠ z in 𝓝 (0 : σ → ℂ), AnalyticAt ℂ (tsumEval h.1) z :=
    (analyticAt_tsumEval h.2).eventually_analyticAt
  have hall := (hφ.holomorphic.and hC).and hhan
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.mp hall
  have hGd : DifferentiableOn ℂ G U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨⟨h₁, -⟩, h₃⟩ := hU z hz
    by_cases hz0 : tsumEval h.1 z = 0
    · refine differentiableAt_sq_mul h₃.differentiableAt hz0 (C := max C 0) ?_
      filter_upwards [hUo.mem_nhds hz] with w hw
      by_cases hw0 : tsumEval h.1 w = 0
      · simp only [φ', ite_eq_left hw0, norm_zero]
        exact le_max_right _ _
      · simp only [φ', ite_eq_right hw0]
        exact ((hU w hw).1.2 (hZ w) hw0).trans (le_max_left _ _)
    · obtain ⟨F, hF, hF'⟩ := h₁ (hZ z) hz0
      have hd : DifferentiableAt ℂ (fun w ↦ tsumEval h.1 w ^ 2 * F w) z :=
        (h₃.differentiableAt.pow 2).mul hF.self_of_nhds
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hF', h₃.continuousAt.eventually_ne hz0] with w hw hw0
      simp only [G, φ', ite_eq_right hw0, hw (hZ w)]
  have hGa : AnalyticAt ℂ G 0 := analyticAt_of_differentiableOn hUo hGd h0U
  obtain ⟨a, ha, hGeq⟩ := exists_convergent_eventuallyEq hGa
  refine ⟨⟨a, ha⟩, h ^ 2, ?_, ?_⟩
  · rw [Ideal.mem_bot]
    exact pow_ne_zero 2 hh
  · have hsq : ∀ᶠ z in 𝓝 (0 : σ → ℂ), tsumEval (h ^ 2).1 z = tsumEval h.1 z ^ 2 := by
      have e : germEval σ ℂ (h ^ 2) = Germ.coeRingHom _ (fun z ↦ tsumEval h.1 z ^ 2) := by
        rw [map_pow, germEval_apply, ← map_pow]
        rfl
      exact eventually_of_germEval_eq e
    filter_upwards [hGeq, hsq] with z h₁ h₂ _ hz0
    rw [h₂, ← h₁]
    simp only [G, φ', ite_eq_right hz0]

lemma weaklyHolomorphicPrime_of_isEmpty [IsEmpty σ] : WeaklyHolomorphicPrime σ := by
  intro P hP ι _ s hs h hh φ hφ
  have hP0 := eq_bot_of_isPrime_of_isEmpty P
  subst hP0
  exact exists_of_eq_bot s hs (fun h0 ↦ hh (by rw [h0]; exact Ideal.zero_mem _)) hφ

end Bot

/-! ### Polynomials with coefficients in `ℂ{z}`, near `0` -/

section PolyAt

open Polynomial in
/-- The polynomial over `ℂ` obtained from `p` by evaluating the coefficients at `z`. -/
def polyAt {τ : Type} (p : (convergent τ ℂ)[X]) (z : τ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (tsumEval (p.coeff k).1 z)

variable {τ : Type}

lemma tsumEval_zero' (z : τ → ℂ) : tsumEval (0 : convergent τ ℂ).1 z = 0 := by
  simp [tsumEval]

lemma coeff_polyAt (p : Polynomial (convergent τ ℂ)) (z : τ → ℂ) (k : ℕ) :
    (polyAt p z).coeff k = tsumEval (p.coeff k).1 z := by
  rw [polyAt, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), tsumEval_zero']

lemma natDegree_polyAt_le (p : Polynomial (convergent τ ℂ)) (z : τ → ℂ) :
    (polyAt p z).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_polyAt, Polynomial.coeff_eq_zero_of_natDegree_lt hk, tsumEval_zero']

variable [Fintype τ]

/-- An identity between germs of power series holds near `0`. -/
lemma eventually_tsumEval_mul (f g : convergent τ ℂ) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval (f * g).1 z = tsumEval f.1 z * tsumEval g.1 z :=
  (eventually_tsumEval_add_mul f.2 g.2).mono fun _ hz ↦ hz.2

lemma eventually_tsumEval_add (f g : convergent τ ℂ) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval (f + g).1 z = tsumEval f.1 z + tsumEval g.1 z :=
  (eventually_tsumEval_add_mul f.2 g.2).mono fun _ hz ↦ hz.1

lemma eventually_tsumEval_sum {κ : Type*} (T : Finset κ) (f : κ → convergent τ ℂ) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval (∑ k ∈ T, f k).1 z = ∑ k ∈ T, tsumEval (f k).1 z := by
  classical
  induction T using Finset.induction_on with
  | empty => exact Eventually.of_forall fun z ↦ by simpa using tsumEval_zero' z
  | insert a T ha ih =>
    filter_upwards [ih, eventually_tsumEval_add (f a) (∑ k ∈ T, f k)] with z h₁ h₂
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h₂, h₁]

lemma eventually_tsumEval_prod {κ : Type*} (T : Finset κ) (f : κ → convergent τ ℂ) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval (∏ k ∈ T, f k).1 z = ∏ k ∈ T, tsumEval (f k).1 z := by
  classical
  induction T using Finset.induction_on with
  | empty => exact Eventually.of_forall fun z ↦ by simp
  | insert a T ha ih =>
    filter_upwards [ih, eventually_tsumEval_mul (f a) (∏ k ∈ T, f k)] with z h₁ h₂
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h₂, h₁]

lemma eventually_tsumEval_pow (f : convergent τ ℂ) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), tsumEval (f ^ n).1 z = tsumEval f.1 z ^ n := by
  induction n with
  | zero => exact Eventually.of_forall fun z ↦ by simp
  | succ n ih =>
    filter_upwards [ih, eventually_tsumEval_mul (f ^ n) f] with z h₁ h₂
    rw [pow_succ, pow_succ, h₂, h₁]

lemma eventually_polyAt_mul (p q : Polynomial (convergent τ ℂ)) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), polyAt (p * q) z = polyAt p z * polyAt q z := by
  have h (k : ℕ) : ∀ᶠ z in 𝓝 (0 : τ → ℂ),
      (polyAt (p * q) z).coeff k = (polyAt p z * polyAt q z).coeff k := by
    have h₁ : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ x ∈ Finset.antidiagonal k,
        tsumEval (p.coeff x.1 * q.coeff x.2).1 z = tsumEval (p.coeff x.1).1 z * tsumEval (q.coeff x.2).1 z :=
      (eventually_all_finset _).mpr fun x _ ↦ eventually_tsumEval_mul _ _
    filter_upwards [h₁, eventually_tsumEval_sum (Finset.antidiagonal k)
      (fun x ↦ p.coeff x.1 * q.coeff x.2)] with z h₁ h₂
    rw [coeff_polyAt, Polynomial.coeff_mul, h₂, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [h₁ x hx, coeff_polyAt, coeff_polyAt]
  have h' : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ k ∈ Finset.range (p.natDegree + q.natDegree + 1),
      (polyAt (p * q) z).coeff k = (polyAt p z * polyAt q z).coeff k :=
    (eventually_all_finset _).mpr fun k _ ↦ h k
  filter_upwards [h'] with z hz
  ext k
  by_cases hk : k < p.natDegree + q.natDegree + 1
  · exact hz k (Finset.mem_range.mpr hk)
  · have h₁ : (polyAt (p * q) z).natDegree < k := by
      have := natDegree_polyAt_le (p * q) z
      have := Polynomial.natDegree_mul_le (p := p) (q := q)
      omega
    have h₂ : (polyAt p z * polyAt q z).natDegree < k := by
      have := natDegree_polyAt_le p z
      have := natDegree_polyAt_le q z
      have := Polynomial.natDegree_mul_le (p := polyAt p z) (q := polyAt q z)
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h₁, Polynomial.coeff_eq_zero_of_natDegree_lt h₂]

lemma eventually_polyAt_add (p q : Polynomial (convergent τ ℂ)) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), polyAt (p + q) z = polyAt p z + polyAt q z := by
  have h' : ∀ᶠ z in 𝓝 (0 : τ → ℂ), ∀ k ∈ Finset.range (p.natDegree + q.natDegree + 1),
      tsumEval (p.coeff k + q.coeff k).1 z = tsumEval (p.coeff k).1 z + tsumEval (q.coeff k).1 z :=
    (eventually_all_finset _).mpr fun k _ ↦ eventually_tsumEval_add _ _
  filter_upwards [h'] with z hz
  ext k
  rw [Polynomial.coeff_add, coeff_polyAt, coeff_polyAt, coeff_polyAt, Polynomial.coeff_add]
  by_cases hk : k < p.natDegree + q.natDegree + 1
  · exact hz k (Finset.mem_range.mpr hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), add_zero, tsumEval_zero', add_zero]

lemma eventually_polyAt_C_pow (c : convergent τ ℂ) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0 : τ → ℂ), polyAt (Polynomial.C c ^ n) z = Polynomial.C (tsumEval c.1 z ^ n) := by
  filter_upwards [eventually_tsumEval_pow c n] with z hz
  ext k
  rw [← Polynomial.C_pow, coeff_polyAt, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs
  · exact hz
  · exact tsumEval_zero' z

/-- The value of `p(y)` at `(z, t)` near `0`. -/
lemma eventually_tsumEval_aeval (p : Polynomial (convergent τ ℂ)) :
    ∀ᶠ x in 𝓝 (0 : Option τ → ℂ), tsumEval (Polynomial.aeval (yVar τ ℂ) p).1 x =
      (polyAt p fun i ↦ x (some i)).eval (x none) := by
  have h : germEval (Option τ) ℂ (Polynomial.aeval (yVar τ ℂ) p) =
      Germ.coeRingHom _ (∑ k ∈ Finset.range (p.natDegree + 1),
        (fun x : Option τ → ℂ ↦ tsumEval (p.coeff k).1 fun i ↦ x (some i)) *
          (fun x : Option τ → ℂ ↦ x none) ^ k) := by
    rw [Polynomial.aeval_eq_sum_range]
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, germEval_algebraMap, germEval_yVar]
  filter_upwards [eventually_of_germEval_eq h] with x hx
  rw [hx, polyAt, Polynomial.eval_finsetSum]
  simp [Finset.sum_apply]

end PolyAt

end AnalyticGeometry
