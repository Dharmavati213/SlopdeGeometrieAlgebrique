/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import SGA.Foundations.Analytic.StructureSheafCoherent
import SGA.Foundations.Analytic.WeaklyHolomorphicStep

/-!
# Weakly holomorphic functions on local models

Let `Z = Z(D)` be a local model in `ℂⁿ`, `x` a point of `Z` whose local ring is a domain, and `G` a function analytic at `x`
whose class in the local ring is not zero.

* `eventually_frequently_ne_zero`: near `x`, the zero set of `G` is nowhere dense in `Z`.
* `exists_quotient`: a function that is bounded and locally holomorphic on `Z ∖ {G = 0}` near `x` is a quotient of two functions
  analytic at `x`.
* `eventually_notMem_or_of_disjoint`: if `Z ∖ {G = 0}` is the union of two disjoint open sets near `x`, then one of them is empty
  near `x`.
* `exists_extension`: if the local ring is also integrally closed, a locally holomorphic function on `Z ∖ {G = 0}` that satisfies a
  monic equation with coefficients analytic at `x` extends to a function analytic at `x`. (This is a form of Riemann's extension
  theorem.)
-/

open scoped Topology
open Filter MvPowerSeries

noncomputable section

namespace AnalyticGeometry

namespace LocalModelData

variable {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) (x : D.zeroSet)

/-- A property holds near `x` in `Z` if and only if it holds at the points of `Z` near `x` in `ℂⁿ`. -/
lemma eventually_zeroSet_iff {p : D.zeroSet → Prop} :
    (∀ᶠ y in 𝓝 x, p y) ↔ ∀ᶠ z in 𝓝 (x : Fin n → ℂ), ∀ hz : z ∈ D.zeroSet, p ⟨z, hz⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
  exact ⟨fun h hz ↦ h ⟨z, hz⟩ rfl, fun h y hy ↦ by subst hy; exact h y.2⟩

/-- Near `y`, the function `φ` on `Z` is the restriction of a holomorphic function. -/
def IsHolomorphicAt (φ : D.zeroSet → ℂ) (y : D.zeroSet) : Prop :=
  ∃ F : (Fin n → ℂ) → ℂ, (∀ᶠ w in 𝓝 (y : Fin n → ℂ), DifferentiableAt ℂ F w) ∧ ∀ᶠ w in 𝓝 y, φ w = F w

/-! ### The ideal of `Z` at `x` as an ideal of convergent power series -/

/-- The equations of `Z`, as convergent power series centred at `x`. -/
def seriesEquations (i : Fin D.k) : convergent (Fin n) ℂ :=
  (convergentStalkEquiv (x : Fin n → ℂ)).symm (germOf (D.f i) (D.analyticAt_f i x (D.mem_U x)))

/-- The ideal of `Z` at `x`, in the ring of convergent power series centred at `x`. -/
def seriesIdeal : Ideal (convergent (Fin n) ℂ) := Ideal.span (Set.range (D.seriesEquations x))

/-- A function analytic at `x`, as a convergent power series centred at `x`. -/
def seriesOf (G : (Fin n → ℂ) → ℂ) (hG : AnalyticAt ℂ G x) : convergent (Fin n) ℂ :=
  (convergentStalkEquiv (x : Fin n → ℂ)).symm (germOf G hG)

lemma eventually_tsumEval_seriesOf (G : (Fin n → ℂ) → ℂ) (hG : AnalyticAt ℂ G x) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), tsumEval (D.seriesOf x G hG).1 w = G (w + x) :=
  eventually_tsumEval_convergentStalkEquiv_symm _ hG

/-- Every convergent power series comes from a function analytic at `x`. -/
lemma exists_seriesOf_eq (f : convergent (Fin n) ℂ) :
    ∃ (G : (Fin n → ℂ) → ℂ) (hG : AnalyticAt ℂ G x), D.seriesOf x G hG = f := by
  obtain ⟨G, hG, h⟩ := exists_germOf_eq (convergentStalkEquiv (x : Fin n → ℂ) f)
  exact ⟨G, hG, by rw [seriesOf, h, RingEquiv.symm_apply_apply]⟩

lemma ideal_eq_map : D.ideal x (D.mem_U x) = (D.seriesIdeal x).map (convergentStalkEquiv (x : Fin n → ℂ)) := by
  have e : (convergentStalkEquiv (x : Fin n → ℂ) : convergent (Fin n) ℂ → _) ∘ D.seriesEquations x =
      fun i ↦ germOf (D.f i) (D.analyticAt_f i x (D.mem_U x)) :=
    funext fun i ↦ RingEquiv.apply_symm_apply _ _
  rw [seriesIdeal, Ideal.map_span, ← Set.range_comp, e]
  rfl

/-- The class of `G` in the local ring is zero if and only if its power series is in the ideal. -/
lemma classOf_eq_zero_iff (G : (Fin n → ℂ) → ℂ) (hG : AnalyticAt ℂ G x) :
    D.classOf x G hG = 0 ↔ D.seriesOf x G hG ∈ D.seriesIdeal x := by
  rw [classOf, Ideal.Quotient.eq_zero_iff_mem, ideal_eq_map, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨f, hf, h⟩
    rw [seriesOf, ← h, RingEquiv.symm_apply_apply]
    exact hf
  · intro h
    exact ⟨_, h, RingEquiv.apply_symm_apply _ _⟩

lemma isPrime_seriesIdeal [IsDomain (D.Fiber x)] : (D.seriesIdeal x).IsPrime := by
  have h₁ : (D.ideal x (D.mem_U x)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have h₂ : D.seriesIdeal x = (D.ideal x (D.mem_U x)).comap (convergentStalkEquiv (x : Fin n → ℂ)) := by
    rw [ideal_eq_map]
    exact (Ideal.comap_map_of_bijective _ (convergentStalkEquiv (x : Fin n → ℂ)).bijective).symm
  rw [h₂]
  exact Ideal.comap_isPrime _ _

/-- The zero set of the equations near `0` is `Z`, translated. -/
lemma eventually_zeroLocus_iff :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ZeroLocus (D.seriesEquations x) w ↔ w + (x : Fin n → ℂ) ∈ D.zeroSet := by
  have hU : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), w + (x : Fin n → ℂ) ∈ D.U :=
    (tendsto_add_nhds (x : Fin n → ℂ)).eventually (D.isOpen_U.mem_nhds (D.mem_U x))
  have hs : ∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), tsumEval (D.seriesEquations x i).1 w = D.f i (w + x) := fun i ↦
    eventually_tsumEval_convergentStalkEquiv_symm _ _
  filter_upwards [hU, eventually_all.mpr hs] with w hwU hws
  exact ⟨fun h ↦ ⟨hwU, fun i ↦ (hws i).symm.trans (h i)⟩, fun h i ↦ (hws i).trans (h.2 i)⟩

/-! ### Functions that vanish on `Z` -/

/-- A function that is zero on `Z ∖ {G = 0}` near `x` has class zero, if the local ring is a domain. -/
lemma classOf_eq_zero_of_eventually [IsDomain (D.Fiber x)] {G F : (Fin n → ℂ) → ℂ} (hG : AnalyticAt ℂ G x)
    (hF : AnalyticAt ℂ F x) (hG0 : D.classOf x G hG ≠ 0) (h : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → F y = 0) :
    D.classOf x F hF = 0 := by
  have h₁ : ∀ᶠ y in 𝓝 x, (F * G) ((y : D.zeroSet) : Fin n → ℂ) = 0 := by
    filter_upwards [h] with y hy
    by_cases hGy : G (y : D.zeroSet) = 0
    · simp [hGy]
    · simp [hy hGy]
  have h₂ := D.isNilpotent_classOf_of_eventually_eq_zero x (F * G) (hF.mul hG) h₁
  rw [D.classOf_mul hF hG] at h₂
  exact (mul_eq_zero.mp h₂.eq_zero).resolve_right hG0

/-- If the class of `F` is zero, then `F` is zero on `Z` near `x`. -/
lemma eventually_eq_zero_of_classOf {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F x) (h : D.classOf x F hF = 0) :
    ∀ᶠ y in 𝓝 x, F (y : D.zeroSet) = 0 := by
  obtain ⟨c, -, hc⟩ := D.exists_eq_sum_of_classOf_eq_zero hF h
  rw [eventually_zeroSet_iff]
  filter_upwards [hc] with z hz hzZ
  rw [hz]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hzZ.2 i, mul_zero]

/-- Near `x`, the zero set of a function whose class at `x` is not a zero divisor is nowhere dense in `Z`. -/
theorem eventually_frequently_ne_zero {G : (Fin n → ℂ) → ℂ} (hG : AnalyticAt ℂ G x)
    (hreg : ∀ t : D.Fiber x, t * D.classOf x G hG = 0 → t = 0) :
    ∀ᶠ y in 𝓝 x, ∃ᶠ y' in 𝓝 y, G (y' : D.zeroSet) ≠ 0 := by
  obtain ⟨V, hV, hxV, hGV, m, s, hs, hrel⟩ := D.exists_relations_fiber (g := fun _ : Fin 1 ↦ G) x fun _ ↦ hG
  -- the relations at `x` are zero, so they are zero near `x`
  have hs0 (j : Fin m) : D.classOf x (s j 0) (hs j 0 x hxV) = 0 := by
    have hmem : (fun i ↦ D.classOf x (s j i) (hs j i x hxV)) ∈
        relationModule (fun i : Fin 1 ↦ D.classOf x G (hGV i x hxV)) := by
      rw [hrel x hxV]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [mem_relationModule, Fin.sum_univ_one] at hmem
    exact hreg _ hmem
  have hnear (j : Fin m) : ∀ᶠ z in 𝓝 (x : Fin n → ℂ), ∀ (hz : z ∈ D.zeroSet) (hzV : z ∈ V),
      D.classOf ⟨z, hz⟩ (s j 0) (hs j 0 z hzV) = 0 := by
    obtain ⟨c, hc, he⟩ := D.exists_eq_sum_of_classOf_eq_zero (hs j 0 x hxV) (hs0 j)
    have hc' : ∀ᶠ z in 𝓝 (x : Fin n → ℂ), ∀ i, AnalyticAt ℂ (c i) z :=
      eventually_all.mpr fun i ↦ (hc i).eventually_analyticAt
    filter_upwards [he.eventually_nhds, hc'] with z hz hcz hzZ hzV
    have hsum : AnalyticAt ℂ (fun y ↦ ∑ i, c i y * D.f i y) z := by
      refine (Finset.univ.analyticAt_sum fun i _ ↦ (hcz i).mul (D.analyticAt_f i z hzZ.1)).congr ?_
      exact Eventually.of_forall fun y ↦ by simp
    rw [D.classOf_congr (x := ⟨z, hzZ⟩) (hs j 0 z hzV) hz, classOf, Ideal.Quotient.eq_zero_iff_mem]
    have e : germOf (fun y ↦ ∑ i, c i y * D.f i y) hsum =
        ∑ i, germOf (c i) (hcz i) * germOf (D.f i) (D.analyticAt_f i z hzZ.1) := by
      rw [germOf_sum (g := fun i y ↦ c i y * D.f i y) Finset.univ
        (fun i ↦ (hcz i).mul (D.analyticAt_f i z hzZ.1))]
      exact Finset.sum_congr rfl fun i _ ↦ germOf_mul (hcz i) (D.analyticAt_f i z hzZ.1)
    have hmem : germOf (fun y ↦ ∑ i, c i y * D.f i y) hsum ∈ D.ideal z hzZ.1 := by
      rw [e]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    exact hmem
  rw [eventually_zeroSet_iff]
  filter_upwards [eventually_all.mpr hnear, hV.mem_nhds hxV] with z hz hzV hzZ
  -- at `z`, the class of `G` is not a zero divisor
  by_contra hcon
  rw [not_frequently] at hcon
  have h₀ : ∀ᶠ y' in 𝓝 (⟨z, hzZ⟩ : D.zeroSet), G (y' : D.zeroSet) = 0 := by
    filter_upwards [hcon] with y' hy'
    exact not_not.mp hy'
  have hnil := D.isNilpotent_classOf_of_eventually_eq_zero ⟨z, hzZ⟩ G (hGV 0 z hzV) h₀
  have hreg' : ∀ t : D.Fiber ⟨z, hzZ⟩, t * D.classOf ⟨z, hzZ⟩ G (hGV 0 z hzV) = 0 → t = 0 := by
    intro t ht
    have hmem : (fun _ : Fin 1 ↦ t) ∈ relationModule (fun i : Fin 1 ↦ D.classOf ⟨z, hzZ⟩ G (hGV i z hzV)) := by
      rw [mem_relationModule, Fin.sum_univ_one]
      exact ht
    rw [hrel ⟨z, hzZ⟩ hzV, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hz j hzZ hzV, mul_zero]
  obtain ⟨N, hN⟩ := hnil
  have hpow : ∀ k : ℕ, D.classOf ⟨z, hzZ⟩ G (hGV 0 z hzV) ^ k ≠ 0 := by
    intro k
    induction k with
    | zero =>
      have hnt : ∀ y : D.zeroSet, Nontrivial (D.Fiber y) := fun y ↦ inferInstance
      rw [pow_zero]
      exact (hnt ⟨z, hzZ⟩).exists_pair_ne.elim fun a ⟨b, hab⟩ h ↦ hab (by rw [← one_mul a, ← one_mul b, h, zero_mul, zero_mul])
    | succ k ih => exact fun h ↦ ih (hreg' _ (by rw [← pow_succ]; exact h))
  exact hpow N hN

/-- The same for a domain. -/
theorem eventually_frequently_ne_zero_of_isDomain [IsDomain (D.Fiber x)] {G : (Fin n → ℂ) → ℂ}
    (hG : AnalyticAt ℂ G x) (hG0 : D.classOf x G hG ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ᶠ y' in 𝓝 y, G (y' : D.zeroSet) ≠ 0 :=
  D.eventually_frequently_ne_zero x hG fun _ ht ↦ (mul_eq_zero.mp ht).resolve_right hG0

/-! ### Quotients -/

/-- **Weakly holomorphic functions are meromorphic**: if the local ring at `x` is a domain, a function that is bounded and locally
holomorphic on `Z ∖ {G = 0}` near `x` is a quotient of two functions analytic at `x`. -/
theorem exists_quotient [IsDomain (D.Fiber x)] {G : (Fin n → ℂ) → ℂ} (hG : AnalyticAt ℂ G x)
    (hG0 : D.classOf x G hG ≠ 0) {φ : D.zeroSet → ℂ}
    (hφ : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → D.IsHolomorphicAt φ y)
    {C : ℝ} (hC : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → ‖φ y‖ ≤ C) :
    ∃ (a b : (Fin n → ℂ) → ℂ) (_ : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x), D.classOf x b hb ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → b y * φ y = a y := by
  classical
  have hP := D.isPrime_seriesIdeal x
  -- the function on `ℂⁿ`, translated
  let φ' : (Fin n → ℂ) → ℂ := fun w ↦ if h : w + (x : Fin n → ℂ) ∈ D.zeroSet then φ ⟨_, h⟩ else 0
  have hφ'val (w : Fin n → ℂ) (h : w + (x : Fin n → ℂ) ∈ D.zeroSet) : φ' w = φ ⟨_, h⟩ := dite_eq_left h
  have hg : D.seriesOf x G hG ∉ D.seriesIdeal x := fun h ↦ hG0 ((D.classOf_eq_zero_iff x G hG).mpr h)
  have hZ := D.eventually_zeroLocus_iff x
  have hGs := D.eventually_tsumEval_seriesOf x G hG
  have hadd := tendsto_add_nhds (x : Fin n → ℂ)
  have hwh : IsWeaklyHolomorphic (ZeroLocus (D.seriesEquations x)) (tsumEval (D.seriesOf x G hG).1) φ' := by
    constructor
    · filter_upwards [hadd.eventually ((D.eventually_zeroSet_iff x).mp hφ), hZ.eventually_nhds, hGs]
        with w hw₁ hw₂ hw₃ hwZ hwG
      have hwZ' := hw₂.self_of_nhds.mp hwZ
      obtain ⟨F, hF, hF'⟩ := hw₁ hwZ' (by rw [← hw₃]; exact hwG)
      have hcont : Tendsto (fun v : Fin n → ℂ ↦ v + (x : Fin n → ℂ)) (𝓝 w) (𝓝 (w + x)) :=
        (continuous_add_const _).tendsto w
      refine ⟨fun v ↦ F (v + x), ?_, ?_⟩
      · filter_upwards [hcont.eventually hF] with v hv
        exact hv.comp v (differentiableAt_id.add_const _)
      · filter_upwards [hcont.eventually ((D.eventually_zeroSet_iff _).mp hF'), hw₂] with v hv₁ hv₂ hvZ
        have hvZ' := hv₂.mp hvZ
        rw [hφ'val v hvZ']
        exact hv₁ hvZ'
    · refine ⟨C, ?_⟩
      filter_upwards [hadd.eventually ((D.eventually_zeroSet_iff x).mp hC), hZ, hGs] with w hw₁ hw₂ hw₃ hwZ hwG
      rw [hφ'val w (hw₂.mp hwZ)]
      exact hw₁ (hw₂.mp hwZ) (by rw [← hw₃]; exact hwG)
  obtain ⟨a, b, hb, hab⟩ := weaklyHolomorphicPrime (Fin n) (D.seriesIdeal x) hP (Fin D.k) (D.seriesEquations x) rfl
    (D.seriesOf x G hG) hg φ' hwh
  obtain ⟨a', ha', rfl⟩ := D.exists_seriesOf_eq x a
  obtain ⟨b', hb', rfl⟩ := D.exists_seriesOf_eq x b
  refine ⟨a', b', ha', hb', fun h ↦ hb ((D.classOf_eq_zero_iff x b' hb').mp h), ?_⟩
  rw [eventually_zeroSet_iff]
  have hsub : Tendsto (fun z : Fin n → ℂ ↦ z - (x : Fin n → ℂ)) (𝓝 x) (𝓝 0) := tendsto_sub_nhds_zero _
  filter_upwards [hsub.eventually hab, hsub.eventually hZ, hsub.eventually hGs,
    hsub.eventually (D.eventually_tsumEval_seriesOf x a' ha'),
    hsub.eventually (D.eventually_tsumEval_seriesOf x b' hb')] with z h₁ h₂ h₃ h₄ h₅ hzZ hzG
  rw [sub_add_cancel] at h₂ h₃ h₄ h₅
  have e := h₁ (h₂.mpr hzZ) (by rw [h₃]; exact hzG)
  rw [h₄, h₅, hφ'val (z - x) (by rw [sub_add_cancel]; exact hzZ)] at e
  have e' : (⟨z - (x : Fin n → ℂ) + x, by rw [sub_add_cancel]; exact hzZ⟩ : D.zeroSet) = ⟨z, hzZ⟩ :=
    Subtype.ext (sub_add_cancel _ _)
  rw [e'] at e
  exact e

/-! ### Connectedness -/

/-- **Local irreducibility**: if the local ring at `x` is a domain, and `Z ∖ {G = 0}` is the union of two disjoint open sets near
`x`, then one of them is empty near `x`. -/
theorem eventually_notMem_or_of_disjoint [IsDomain (D.Fiber x)] {G : (Fin n → ℂ) → ℂ} (hG : AnalyticAt ℂ G x)
    (hG0 : D.classOf x G hG ≠ 0) {A B : Set D.zeroSet} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → y ∈ A ∪ B) :
    (∀ᶠ y in 𝓝 x, y ∉ A) ∨ ∀ᶠ y in 𝓝 x, y ∉ B := by
  classical
  let φ : D.zeroSet → ℂ := A.indicator 1
  have hφA (y : D.zeroSet) (hy : y ∈ A) : φ y = 1 := Set.indicator_of_mem hy _
  have hφB (y : D.zeroSet) (hy : y ∈ B) : φ y = 0 :=
    Set.indicator_of_notMem (fun h ↦ hAB.le_bot ⟨h, hy⟩) _
  have hhol : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → D.IsHolomorphicAt φ y := by
    filter_upwards [hcov] with y hy hGy
    rcases hy hGy with h | h
    · exact ⟨fun _ ↦ 1, Eventually.of_forall fun _ ↦ differentiableAt_const _,
        (hA.eventually_mem h).mono fun w hw ↦ hφA w hw⟩
    · exact ⟨fun _ ↦ 0, Eventually.of_forall fun _ ↦ differentiableAt_const _,
        (hB.eventually_mem h).mono fun w hw ↦ hφB w hw⟩
  have hbdd : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → ‖φ y‖ ≤ 1 := by
    filter_upwards [hcov] with y hy hGy
    rcases hy hGy with h | h
    · simp [hφA y h]
    · simp [hφB y h]
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := D.exists_quotient x hG hG0 hhol hbdd
  -- `a (a - b) = 0`
  have haa : D.classOf x (a * (a - b)) (ha.mul (ha.sub hb)) = 0 := by
    refine D.classOf_eq_zero_of_eventually x hG _ hG0 ?_
    filter_upwards [hcov, hab] with y hy habY hGy
    have e := habY hGy
    rcases hy hGy with h | h
    · rw [hφA y h, mul_one] at e
      simp [e]
    · rw [hφB y h, mul_zero] at e
      simp [← e]
  rw [D.classOf_mul ha (ha.sub hb)] at haa
  -- an open set inside the zero set of `b` or of `G` is empty near `x`
  have hempty (S : Set D.zeroSet) (hS : IsOpen S)
      (h : ∀ᶠ y in 𝓝 x, y ∈ S → G (y : D.zeroSet) ≠ 0 → b y = 0) : ∀ᶠ y in 𝓝 x, y ∉ S := by
    have hbG : D.classOf x (b * G) (hb.mul hG) ≠ 0 := by
      rw [D.classOf_mul hb hG]
      exact mul_ne_zero hb0 hG0
    filter_upwards [h.eventually_nhds, D.eventually_frequently_ne_zero_of_isDomain x (hb.mul hG) hbG]
      with y hy hfr hyS
    obtain ⟨y', hy'₁, hy'₂, hy'₃⟩ := (hfr.and_eventually (hy.and (hS.eventually_mem hyS))).exists
    simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hy'₁
    exact hy'₁.1 (hy'₂ hy'₃ hy'₁.2)
  rcases mul_eq_zero.mp haa with h | h
  · -- `a = 0`: then `b` is zero on `A`
    left
    refine hempty A hA ?_
    filter_upwards [D.eventually_eq_zero_of_classOf x ha h, hab] with y hy habY hyA hGy
    have e := habY hGy
    rwa [hφA y hyA, mul_one, hy] at e
  · -- `a = b`: then `b` is zero on `B`
    right
    refine hempty B hB ?_
    filter_upwards [D.eventually_eq_zero_of_classOf x (ha.sub hb) h, hab] with y hy habY hyB hGy
    have e := habY hGy
    rw [hφB y hyB, mul_zero] at e
    have e' : a (y : D.zeroSet) - b y = 0 := hy
    rw [← e, zero_sub, neg_eq_zero] at e'
    exact e'

/-! ### Riemann's extension theorem -/

/-- **Riemann's extension theorem**: let the local ring at `x` be an integrally closed domain. A locally holomorphic function on
`Z ∖ {G = 0}` that satisfies a monic equation `φᵐ + c_{m-1} φᵐ⁻¹ + ⋯ + c₀ = 0` with `cᵢ` analytic at `x` extends to a function
analytic at `x`. -/
theorem exists_extension [IsDomain (D.Fiber x)] [IsIntegrallyClosed (D.Fiber x)] {G : (Fin n → ℂ) → ℂ}
    (hG : AnalyticAt ℂ G x) (hG0 : D.classOf x G hG ≠ 0) {φ : D.zeroSet → ℂ}
    (hφ : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → D.IsHolomorphicAt φ y)
    {m : ℕ} (c : Fin m → (Fin n → ℂ) → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) x)
    (heq : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → φ y ^ m + ∑ i, c i y * φ y ^ (i : ℕ) = 0) :
    ∃ (T : (Fin n → ℂ) → ℂ) (_ : AnalyticAt ℂ T x), ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → φ y = T y := by
  classical
  -- `φ` is bounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖c i (y : D.zeroSet)‖ ≤ M := by
    have hci (i : Fin m) : ∀ᶠ y in 𝓝 x, ‖c i (y : D.zeroSet)‖ ≤ ‖c i x‖ + 1 := by
      have h₁ : ContinuousAt (fun y : D.zeroSet ↦ ‖c i y‖) x :=
        ((hc i).continuousAt.norm).comp continuous_subtype_val.continuousAt
      filter_upwards [h₁.eventually (gt_mem_nhds (lt_add_one ‖c i x‖))] with y hy
      exact hy.le
    refine ⟨∑ i, (‖c i x‖ + 1), ?_⟩
    filter_upwards [eventually_all.mpr hci] with y hy i
    exact (hy i).trans (Finset.single_le_sum (f := fun i ↦ ‖c i x‖ + 1) (fun j _ ↦ by positivity)
      (Finset.mem_univ i))
  have hbdd : ∀ᶠ y in 𝓝 x, G (y : D.zeroSet) ≠ 0 → ‖φ y‖ ≤ max 1 (m * M) := by
    filter_upwards [heq, hM] with y hy hMy hGy
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hm : m ≠ 0 := by
      rintro rfl
      simpa using hy hGy
    have hpow : ‖φ y‖ ^ m ≤ ∑ i : Fin m, M * ‖φ y‖ ^ (m - 1) := by
      have e : φ y ^ m = -∑ i, c i y * φ y ^ (i : ℕ) := eq_neg_of_add_eq_zero_left (hy hGy)
      rw [← norm_pow, e, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_pow]
      refine mul_le_mul (hMy i) (pow_le_pow_right₀ h1.le (by have := i.2; omega)) (by positivity) ?_
      exact (norm_nonneg _).trans (hMy i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hpow
    have hpos : 0 < ‖φ y‖ ^ (m - 1) := pow_pos (by linarith) _
    have e : ‖φ y‖ ^ m = ‖φ y‖ * ‖φ y‖ ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e] at hpow
    exact absurd (le_of_mul_le_mul_right hpow hpos) (not_le.mpr h2)
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := D.exists_quotient x hG hG0 hφ hbdd
  -- the quotient of the classes is integral
  set α := D.classOf x a ha
  set β := D.classOf x b hb
  set γ : Fin m → D.Fiber x := fun i ↦ D.classOf x (c i) (hc i)
  have hclass : α ^ m + ∑ i, γ i * α ^ (i : ℕ) * β ^ (m - i) = 0 := by
    let F : (Fin n → ℂ) → ℂ := a ^ m + ∑ i, c i * a ^ (i : ℕ) * b ^ (m - i)
    have hsum : AnalyticAt ℂ (∑ i, c i * a ^ (i : ℕ) * b ^ (m - i)) (x : Fin n → ℂ) :=
      Finset.univ.analyticAt_sum fun i _ ↦ ((hc i).mul (ha.pow _)).mul (hb.pow _)
    have hFan : AnalyticAt ℂ F x := (ha.pow m).add hsum
    have hF0 : D.classOf x F hFan = 0 := by
      refine D.classOf_eq_zero_of_eventually x hG _ hG0 ?_
      filter_upwards [hab, heq] with y h₁ h₂ hGy
      have e₁ := h₁ hGy
      have e₂ := h₂ hGy
      simp only [F, Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, ← e₁]
      have e₃ : (b y * φ y) ^ m + ∑ i, c i y * (b y * φ y) ^ (i : ℕ) * b y ^ (m - (i : ℕ)) =
          b y ^ m * (φ y ^ m + ∑ i, c i y * φ y ^ (i : ℕ)) := by
        rw [mul_add, mul_pow, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have e₄ : b (y : D.zeroSet) ^ m = b y ^ (i : ℕ) * b y ^ (m - (i : ℕ)) := by
          rw [← pow_add]
          congr 1
          have := i.2
          omega
        rw [e₄]
        ring
      rw [e₃, e₂, mul_zero]
    have hmk : D.classOf x F hFan = α ^ m + ∑ i, γ i * α ^ (i : ℕ) * β ^ (m - i) := by
      have hpow (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f x) (k : ℕ) :
          D.classOf x (f ^ k) (hf.pow k) = D.classOf x f hf ^ k := by
        induction k with
        | zero => exact (D.classOf_one x).trans (pow_zero _).symm
        | succ k ih =>
          rw [pow_succ (D.classOf x f hf), ← ih, ← D.classOf_mul (hf.pow k) hf]
          rfl
      have hsumc : D.classOf x (∑ i, c i * a ^ (i : ℕ) * b ^ (m - i)) hsum = ∑ i, γ i * α ^ (i : ℕ) * β ^ (m - i) := by
        have e := germOf_sum (g := fun i y ↦ (c i * a ^ (i : ℕ) * b ^ (m - i)) y) Finset.univ
          (fun i ↦ ((hc i).mul (ha.pow (i : ℕ))).mul (hb.pow (m - i)))
        rw [classOf]
        have e' : germOf (∑ i, c i * a ^ (i : ℕ) * b ^ (m - i)) hsum =
            ∑ i, germOf (c i * a ^ (i : ℕ) * b ^ (m - i)) (((hc i).mul (ha.pow (i : ℕ))).mul (hb.pow (m - i))) := by
          exact (germOf_congr hsum (Eventually.of_forall fun y ↦ by simp)).trans (e _)
        rw [e', map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change D.classOf x (c i * a ^ (i : ℕ) * b ^ (m - i)) _ = _
        rw [D.classOf_mul ((hc i).mul (ha.pow _)) (hb.pow _), D.classOf_mul (hc i) (ha.pow _), hpow a ha, hpow b hb]
      rw [← hsumc, ← hpow a ha, ← D.classOf_add (ha.pow m) hsum]
    rw [← hmk]
    exact hF0
  obtain ⟨t, ht⟩ : ∃ t : D.Fiber x, α = β * t := by
    let K := FractionRing (D.Fiber x)
    let ψ := algebraMap (D.Fiber x) K
    have hβ : ψ β ≠ 0 := fun h ↦ hb0 (IsFractionRing.injective (D.Fiber x) K (h.trans (map_zero ψ).symm))
    have hint : IsIntegral (D.Fiber x) (ψ α / ψ β) := by
      refine ⟨Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (γ i) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
      · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
        refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero m hβ)
        have h₁ := congrArg ψ hclass
        rw [map_add, map_pow, map_sum, map_zero] at h₁
        simp only [map_mul, map_pow] at h₁
        rw [← h₁, mul_add, Finset.mul_sum]
        congr 1
        · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hβ)]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have e₄ : ψ β ^ m = ψ β ^ (i : ℕ) * ψ β ^ (m - (i : ℕ)) := by
            rw [← pow_add]
            congr 1
            have := i.2
            omega
          have e₅ : ψ β ^ (i : ℕ) * (ψ β ^ (i : ℕ))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hβ)
          rw [e₄, div_pow, div_eq_mul_inv]
          linear_combination (ψ (γ i) * ψ α ^ (i : ℕ) * ψ β ^ (m - (i : ℕ))) * e₅
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨t, IsFractionRing.injective (D.Fiber x) K ?_⟩
    change ψ α = ψ (β * t)
    have ht' : ψ t = ψ α / ψ β := ht
    rw [map_mul, ht', mul_div_cancel₀ _ hβ]
  obtain ⟨T, hT, rfl⟩ := D.classOf_surjective x t
  refine ⟨T, hT, ?_⟩
  have hdiff : D.classOf x (a - b * T) (ha.sub (hb.mul hT)) = 0 := by
    have e : D.classOf x (a - b * T) (ha.sub (hb.mul hT)) = α - D.classOf x (b * T) (hb.mul hT) := by
      rw [classOf, germOf_sub ha (hb.mul hT), map_sub]
      rfl
    rw [e, D.classOf_mul hb hT, ht, sub_self]
  have hbT : ∀ᶠ y in 𝓝 x, a (y : D.zeroSet) = b y * T y := by
    filter_upwards [D.eventually_eq_zero_of_classOf x _ hdiff] with y hy
    exact sub_eq_zero.mp hy
  have hbG : D.classOf x (b * G) (hb.mul hG) ≠ 0 := by
    rw [D.classOf_mul hb hG]
    exact mul_ne_zero hb0 hG0
  have hTan : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ T (y : D.zeroSet) :=
    continuous_subtype_val.continuousAt.eventually hT.eventually_analyticAt
  filter_upwards [hab.eventually_nhds, hbT.eventually_nhds, hφ,
    D.eventually_frequently_ne_zero_of_isDomain x (hb.mul hG) hbG, hTan] with y h₁ h₂ h₃ h₄ h₅ hGy
  obtain ⟨F, hF, hF'⟩ := h₃ hGy
  -- `F - T` is zero at points as near as we want to `y`
  have hcont : Tendsto (fun w : D.zeroSet ↦ F w - T w) (𝓝 y) (𝓝 (F y - T y)) :=
    ((hF.self_of_nhds.continuousAt.sub h₅.continuousAt).comp continuous_subtype_val.continuousAt).tendsto
  have hfr : ∃ᶠ w in 𝓝 y, F (w : D.zeroSet) - T w = 0 := by
    refine (h₄.and_eventually (h₁.and (h₂.and hF'))).mono fun w ⟨hw₁, hw₂, hw₃, hw₄⟩ ↦ ?_
    simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hw₁
    have e := hw₂ hw₁.2
    rw [hw₃] at e
    rw [← hw₄, mul_left_cancel₀ hw₁.1 e, sub_self]
  have h0 : F y - T y = 0 :=
    isClosed_singleton.mem_of_frequently_of_tendsto (s := {(0 : ℂ)}) hfr hcont
  rw [hF'.self_of_nhds]
  exact sub_eq_zero.mp h0

end LocalModelData

end AnalyticGeometry
