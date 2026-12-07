/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.OkaStalkPolynomial
import SGA.Foundations.Analytic.OkaFactorization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Weierstrass isomorphism for germs

Let `𝕜` be an algebraically closed complete field, `a ∈ 𝕜ⁿ`, `R = 𝒪_{𝕜ⁿ,a}` and `ω ∈ R[t]` a monic
polynomial. Let `t₁, …, t_s` be the distinct roots of `ω(a, t) ∈ 𝕜[t]`. Then evaluation of
polynomials as germs at the points `(a, tⱼ)` of `𝕜ⁿ⁺¹` induces a ring isomorphism
`R[t]/(ω) ≃ ∏ⱼ 𝒪_{𝕜ⁿ⁺¹,(a,tⱼ)}/(ω)` (`AnalyticGeometry.weierstrassStalkEquiv`). This is the germ
form of the statement that the projection of the zero set of a Weierstrass polynomial is a finite
map whose direct image of the structure sheaf is `𝒪[t]/(ω)`, free of rank `deg ω`
([Grauert–Remmert, *Coherent analytic sheaves*, 2.3.4–2.3.5]; [Gunning–Rossi, III.B]).

Proof: at each root `tⱼ`, of multiplicity `bⱼ`, `ω = Wⱼ Qⱼ` with `Wⱼ` monic,
`Wⱼ(a, t) = (t - tⱼ)^bⱼ` and `Qⱼ(a, tⱼ) ≠ 0` (`exists_stalkPolynomial_weierstrass_factorization`,
from Weierstrass preparation). The germ of `Wⱼ` at `(a, tⱼ)` is regular of order `bⱼ = deg Wⱼ`,
so Weierstrass division by it shows `R[t]/(Wⱼ) ≃ 𝒪_{(a,tⱼ)}/(Wⱼ) = 𝒪_{(a,tⱼ)}/(ω)`
(`AnalyticGeometry.weierstrassFactorQuotientEquiv`). The `Wⱼ` are pairwise coprime (their values
at `a` are, and coprimality of monic polynomials over a local ring is read on the resultant), and
`∏ Wⱼ = ω` by degrees, so the Chinese remainder theorem concludes. No Hensel factorization is
needed beyond Weierstrass preparation.
-/

universe u

open MvPowerSeries Filter
open scoped Polynomial

noncomputable section

namespace AnalyticGeometry

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type u} [Fintype σ]

/-! ### Points of `𝕜^σ × 𝕜` and values of polynomial germs -/

/-- The point `(a, t)` of `𝕜^σ × 𝕜 = 𝕜^{Option σ}` (the last coordinate is `none`). -/
def fiberPoint (a : σ → 𝕜) (t : 𝕜) : Option σ → 𝕜 := fun o ↦ o.elim t a

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype σ] in
@[simp] lemma fiberPoint_none (a : σ → 𝕜) (t : 𝕜) : fiberPoint a t none = t := rfl

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype σ] in
@[simp] lemma fiberPoint_some (a : σ → 𝕜) (t : 𝕜) (i : σ) : fiberPoint a t (some i) = a i := rfl

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype σ] in
lemma baseCoordinates_fiberPoint (a : σ → 𝕜) (t : 𝕜) : baseCoordinates (fiberPoint a t) = a :=
  rfl

/-- Evaluation of a polynomial with coefficients in `𝒪_{𝕜^σ,a}` as a germ at `(a, t)`. -/
def fiberEval (a : σ → 𝕜) (t : 𝕜) :
    ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] →+*
      (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk (fiberPoint a t) :=
  polynomialStalkEval (fiberPoint a t)

/-- A polynomial with coefficients in `𝒪_{𝕜^σ,a}`, recentred at `(a, t)` as a polynomial with
coefficients convergent series. -/
def fiberSeries (a : σ → 𝕜) (t : 𝕜) :
    ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] ≃+* (convergent σ 𝕜)[X] :=
  polynomialStalkSeriesEquiv (fiberPoint a t)

lemma fiberEval_eq_series (a : σ → 𝕜) (t : 𝕜) (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]) :
    fiberEval a t P = convergentStalkEquiv (fiberPoint a t) (polyY (fiberSeries a t P)) :=
  polynomialStalkEval_eq_series (fiberPoint a t) P

/-- The value at `x` of the germ of a polynomial `P` (in the last coordinate, with coefficients
germs at the base point) is the value at the last coordinate of `x` of the polynomial of values
of the coefficients. -/
lemma evalStalk_polynomialStalkEval (x : Option σ → 𝕜)
    (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk (baseCoordinates x))[X]) :
    evalStalk x (polynomialStalkEval x P) =
      (P.map (evalStalk (baseCoordinates x))).eval (x none) := by
  have h : (evalStalk x).comp (baseStalkPullback x) = evalStalk (baseCoordinates x) :=
    RingHom.ext fun s ↦ evalStalk_stalkPullback (Φ := baseCoordinates)
      (hΦ := analyticAt_baseCoordinates x) s
  rw [polynomialStalkEval, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, h,
    Polynomial.eval_map]
  congr 1
  exact evalStalk_germOf _ _

/-- The polynomial of values at the origin of the recentred series of `P` is the Taylor shift
of the polynomial of values of `P` at the base point. -/
lemma map_polynomialStalkSeriesEquiv (x : Option σ → 𝕜)
    (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk (baseCoordinates x))[X]) :
    (polynomialStalkSeriesEquiv x P).map convergentConstantCoeff =
      (P.map (evalStalk (baseCoordinates x))).taylor (x none) := by
  change (Polynomial.taylor (algebraMap 𝕜 (convergent σ 𝕜) (x none))
    (P.map (convergentStalkEquiv (baseCoordinates x)).symm.toRingHom)).map _ = _
  rw [Polynomial.map_taylor, Polynomial.map_map, convergentConstantCoeff_algebraMap]
  congr 2
  ext s
  obtain ⟨f, rfl⟩ := (convergentStalkEquiv (baseCoordinates x)).surjective s
  change convergentConstantCoeff ((convergentStalkEquiv _).symm (convergentStalkEquiv _ f)) = _
  rw [RingEquiv.symm_apply_apply, convergentConstantCoeff_apply, convergentStalkEquiv_apply,
    evalStalk_convergentToStalk]

lemma leadingCoeff_polynomialStalkSeriesEquiv (x : Option σ → 𝕜)
    (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk (baseCoordinates x))[X]) :
    (polynomialStalkSeriesEquiv x P).leadingCoeff =
      (convergentStalkEquiv (baseCoordinates x)).symm P.leadingCoeff := by
  change (Polynomial.taylor _
    (P.map (convergentStalkEquiv (baseCoordinates x)).symm.toRingHom)).leadingCoeff = _
  rw [Polynomial.leadingCoeff_taylor, Polynomial.leadingCoeff_map_of_injective
    (convergentStalkEquiv (baseCoordinates x)).symm.injective]
  rfl

omit [CompleteSpace 𝕜] [Fintype σ] in
/-- A series polynomial whose values at the origin vanish below order `m` and not at `m` is
regular of order `m` in the last variable. -/
lemma isRegularOfOrder_polyY_of_map {S : (convergent σ 𝕜)[X]} {m : ℕ}
    (h₀ : ∀ j < m, (S.map convergentConstantCoeff).coeff j = 0)
    (h₁ : (S.map convergentConstantCoeff).coeff m ≠ 0) :
    IsRegularOfOrder m (polyY S).1 := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [coeff_single_none_polyY]
    simpa only [Polynomial.coeff_map, convergentConstantCoeff_apply] using h₀ j hj
  · rw [coeff_single_none_polyY]
    simpa only [Polynomial.coeff_map, convergentConstantCoeff_apply] using h₁

lemma evalStalk_fiberEval (a : σ → 𝕜) (t : 𝕜) (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]) :
    evalStalk (fiberPoint a t) (fiberEval a t P) = (P.map (evalStalk a)).eval t :=
  evalStalk_polynomialStalkEval (fiberPoint a t) P

lemma map_fiberSeries (a : σ → 𝕜) (t : 𝕜) (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]) :
    (fiberSeries a t P).map convergentConstantCoeff = (P.map (evalStalk a)).taylor t :=
  map_polynomialStalkSeriesEquiv (fiberPoint a t) P

lemma natDegree_fiberSeries (a : σ → 𝕜) (t : 𝕜)
    (P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]) :
    (fiberSeries a t P).natDegree = P.natDegree :=
  natDegree_polynomialStalkSeriesEquiv (fiberPoint a t) P

lemma monic_fiberSeries (a : σ → 𝕜) (t : 𝕜) {P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]}
    (hP : P.Monic) : (fiberSeries a t P).Monic :=
  monic_polynomialStalkSeriesEquiv (fiberPoint a t) P hP

/-! ### A Weierstrass factor at one point -/

section Factor

variable {a : σ → 𝕜} {t : 𝕜} {W : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]}

/-- The recentred series of a monic `W` with `W(a, ·) = (· - t)^deg W` is regular of order
`deg W` at `(a, t)`. -/
lemma isRegularOfOrder_fiberSeries
    (hWmap : W.map (evalStalk a) = (Polynomial.X - Polynomial.C t) ^ W.natDegree) :
    IsRegularOfOrder (fiberSeries a t W).natDegree (polyY (fiberSeries a t W)).1 := by
  have hmap : (fiberSeries a t W).map convergentConstantCoeff = Polynomial.X ^ W.natDegree := by
    rw [map_fiberSeries, hWmap, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
      Polynomial.taylor_C, add_sub_cancel_right]
  rw [natDegree_fiberSeries]
  refine isRegularOfOrder_polyY_of_map (fun j hj ↦ ?_) ?_
  · simp [hmap, Polynomial.coeff_X_pow, hj.ne]
  · simp [hmap, Polynomial.coeff_X_pow]

/-- Division by a Weierstrass factor: if the germ at `(a, t)` of a polynomial `g` is a multiple
of the germ of `W`, then `W` divides `g`. -/
lemma dvd_of_fiberEval_mem_span (hW : W.Monic)
    (hWmap : W.map (evalStalk a) = (Polynomial.X - Polynomial.C t) ^ W.natDegree)
    {g : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]}
    (hg : fiberEval a t g ∈ Ideal.span {fiberEval a t W}) : W ∣ g := by
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hg
  obtain ⟨h', rfl⟩ := (convergentStalkEquiv (fiberPoint a t)).surjective h
  rw [fiberEval_eq_series, fiberEval_eq_series, ← map_mul] at hh
  have hh' : polyY (fiberSeries a t W) * h' = polyY (fiberSeries a t g) := by
    rw [mul_comm]
    exact (convergentStalkEquiv (fiberPoint a t)).injective hh
  have hdiv := (MvPowerSeries.eq_polyY_divByMonic_of_mul_eq _ _ (monic_fiberSeries a t hW)
    (isRegularOfOrder_fiberSeries hWmap) h' hh').2
  have hdvd : fiberSeries a t W ∣ fiberSeries a t g :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (monic_fiberSeries a t hW)).mp hdiv
  simpa only [RingEquiv.symm_apply_apply] using map_dvd (fiberSeries a t).symm hdvd

/-- Weierstrass division by a Weierstrass factor: every germ at `(a, t)` is congruent, modulo
the germ of `W`, to the germ of a polynomial. -/
lemma exists_sub_fiberEval_mem_span
    (hWmap : W.map (evalStalk a) = (Polynomial.X - Polynomial.C t) ^ W.natDegree)
    (s : (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk (fiberPoint a t)) :
    ∃ g : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X],
      s - fiberEval a t g ∈ Ideal.span {fiberEval a t W} := by
  obtain ⟨F, rfl⟩ := (convergentStalkEquiv (fiberPoint a t)).surjective s
  obtain ⟨q, hq, r, hr, hlow, hF⟩ := MvPowerSeries.exists_weierstrassDiv
    (polyY (fiberSeries a t W)).2 (isRegularOfOrder_fiberSeries hWmap) F.2
  obtain ⟨G, -, hG⟩ := MvPowerSeries.exists_polyY_of_isLow (f := ⟨r, hr⟩) hlow
  refine ⟨(fiberSeries a t).symm G,
    Ideal.mem_span_singleton'.mpr ⟨convergentStalkEquiv (fiberPoint a t) ⟨q, hq⟩, ?_⟩⟩
  rw [fiberEval_eq_series, fiberEval_eq_series, RingEquiv.apply_symm_apply, hG, ← map_mul,
    ← map_sub]
  congr 1
  apply Subtype.ext
  change q * (polyY (fiberSeries a t W)).1 = F.1 - r
  rw [hF, mul_comm]
  ring

end Factor

/-! ### Coprimality of monic polynomials over a stalk -/

/-- Two monic polynomials over `𝒪_{E,a}` whose polynomials of values at `a` are coprime are
coprime: the resultant is a unit, as its value at `a` is the resultant of the values. -/
lemma isCoprime_of_isCoprime_map_evalStalk {E : Type u} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {a : E} {P Q : ((analyticPresheaf 𝕜 E).stalk a)[X]} (hP : P.Monic)
    (hQ : Q.Monic) (h : IsCoprime (P.map (evalStalk a)) (Q.map (evalStalk a))) :
    IsCoprime P Q := by
  rw [← Polynomial.isUnit_resultant_iff_isCoprime hP, isUnit_stalk_iff]
  rw [← Polynomial.isUnit_resultant_iff_isCoprime (hP.map _)] at h
  have e : (P.map (evalStalk a)).resultant (Q.map (evalStalk a)) =
      evalStalk a (P.resultant Q) := by
    rw [← Polynomial.resultant_map_map P Q P.natDegree Q.natDegree (evalStalk a),
      hP.natDegree_map, hQ.natDegree_map]
  rw [← e]
  exact h.ne_zero

/-! ### The decomposition along the roots -/

section Decomposition

variable (a : σ → 𝕜) {P : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]}

/-- Weierstrass factorization of a monic `P` at a point `t`: `P = W Q` with `W` monic,
`W(a, ·) = (· - t)^deg W` and `Q` a unit at `(a, t)`. -/
lemma exists_weierstrassFactor (hP : P.Monic) (t : 𝕜) :
    ∃ W Q : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X], W.Monic ∧ P = W * Q ∧
      W.map (evalStalk a) = (Polynomial.X - Polynomial.C t) ^ W.natDegree ∧
      IsUnit (fiberEval a t Q) := by
  obtain ⟨b, W, Q, -, hW, -, hWdeg, hfac, hWmap, hQval⟩ :=
    exists_stalkPolynomial_weierstrass_factorization a P hP t
  refine ⟨W, Q, hW, hfac, by rw [hWdeg, hWmap], ?_⟩
  rw [isUnit_stalk_iff, evalStalk_fiberEval]
  have h : evalStalk a (germOf (fun _ : σ → 𝕜 ↦ t) analyticAt_const) = t := evalStalk_germOf _ _
  rwa [← h, Polynomial.eval_map_apply]

/-- The Weierstrass factor of `P` at `t` (`exists_weierstrassFactor`). -/
def weierstrassFactor (hP : P.Monic) (t : 𝕜) : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] :=
  (exists_weierstrassFactor a hP t).choose

variable {a}

lemma monic_weierstrassFactor (hP : P.Monic) (t : 𝕜) : (weierstrassFactor a hP t).Monic :=
  (exists_weierstrassFactor a hP t).choose_spec.choose_spec.1

lemma weierstrassFactor_dvd (hP : P.Monic) (t : 𝕜) : weierstrassFactor a hP t ∣ P :=
  ⟨_, (exists_weierstrassFactor a hP t).choose_spec.choose_spec.2.1⟩

lemma map_weierstrassFactor (hP : P.Monic) (t : 𝕜) :
    (weierstrassFactor a hP t).map (evalStalk a) =
      (Polynomial.X - Polynomial.C t) ^ (weierstrassFactor a hP t).natDegree :=
  (exists_weierstrassFactor a hP t).choose_spec.choose_spec.2.2.1

lemma weierstrassFactor_mul_cofactor (hP : P.Monic) (t : 𝕜) :
    ∃ Q : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X],
      P = weierstrassFactor a hP t * Q ∧ IsUnit (fiberEval a t Q) :=
  ⟨_, (exists_weierstrassFactor a hP t).choose_spec.choose_spec.2.1,
    (exists_weierstrassFactor a hP t).choose_spec.choose_spec.2.2.2⟩

/-- At `(a, t)`, `P` and its Weierstrass factor generate the same ideal. -/
lemma span_fiberEval_weierstrassFactor (hP : P.Monic) (t : 𝕜) :
    Ideal.span {fiberEval a t (weierstrassFactor a hP t)} = Ideal.span {fiberEval a t P} := by
  obtain ⟨Q, hfac, hQ⟩ := weierstrassFactor_mul_cofactor hP t
  conv_rhs => rw [hfac, map_mul, Ideal.span_singleton_mul_right_unit hQ]

lemma natDegree_weierstrassFactor (hP : P.Monic) (t : 𝕜) :
    (weierstrassFactor a hP t).natDegree = (P.map (evalStalk a)).rootMultiplicity t := by
  obtain ⟨Q, hfac, hQ⟩ := weierstrassFactor_mul_cofactor hP t
  rw [isUnit_stalk_iff, evalStalk_fiberEval] at hQ
  have hne : (P.map (evalStalk a)) ≠ 0 := (hP.map _).ne_zero
  conv_rhs => rw [hfac, Polynomial.map_mul, map_weierstrassFactor]
  rw [hfac, Polynomial.map_mul, map_weierstrassFactor] at hne
  rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hQ, add_zero]

/-- The Weierstrass factor at a point which is not a root is a unit at another point. -/
lemma isUnit_fiberEval_weierstrassFactor (hP : P.Monic) {s t : 𝕜} (hst : s ≠ t) :
    IsUnit (fiberEval a t (weierstrassFactor a hP s)) := by
  rw [isUnit_stalk_iff, evalStalk_fiberEval, map_weierstrassFactor, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr hst.symm)

lemma isCoprime_weierstrassFactor (hP : P.Monic) {s t : 𝕜} (hst : s ≠ t) :
    IsCoprime (weierstrassFactor a hP s) (weierstrassFactor a hP t) := by
  refine isCoprime_of_isCoprime_map_evalStalk (monic_weierstrassFactor hP s)
    (monic_weierstrassFactor hP t) ?_
  rw [map_weierstrassFactor, map_weierstrassFactor]
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hst).isUnit).pow

variable (a P) in
open Classical in
/-- The distinct roots of `P(a, ·)`, the points of the fibre over `a` of the zero set of `P`. -/
def residueRoots : Finset 𝕜 := (P.map (evalStalk a)).roots.toFinset

omit [CompleteSpace 𝕜] in
lemma mem_residueRoots (hP : P.Monic) {t : 𝕜} :
    t ∈ residueRoots a P ↔ (P.map (evalStalk a)).eval t = 0 := by
  classical
  rw [residueRoots, Multiset.mem_toFinset, Polynomial.mem_roots (hP.map _).ne_zero,
    Polynomial.IsRoot.def]

/-- `P` is the product of its Weierstrass factors at the roots of `P(a, ·)`. -/
theorem prod_weierstrassFactor [IsAlgClosed 𝕜] (hP : P.Monic) :
    ∏ t ∈ residueRoots a P, weierstrassFactor a hP t = P := by
  classical
  have hmonic : (∏ t ∈ residueRoots a P, weierstrassFactor a hP t).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ ↦ monic_weierstrassFactor hP t
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic hP ?_ ?_).symm
  · exact Finset.prod_dvd_of_coprime
      (fun s _ t _ hst ↦ isCoprime_weierstrassFactor hP hst)
      fun t _ ↦ weierstrassFactor_dvd hP t
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ monic_weierstrassFactor hP t]
    simp_rw [natDegree_weierstrassFactor]
    apply le_of_eq
    rw [← hP.natDegree_map (evalStalk a), ← IsAlgClosed.card_roots_eq_natDegree,
      ← Multiset.toFinset_sum_count_eq, residueRoots]
    refine Finset.sum_congr (by congr) fun t _ ↦ ?_
    convert Polynomial.count_roots (a := t) (P.map (evalStalk a))

/-! ### The isomorphism -/

variable (P) in
/-- The ring map `𝒪_a[t] → 𝒪_{(a,t)}/(P)`: germ at `(a, t)` modulo `P`. -/
def fiberQuotientMap (t : 𝕜) :
    ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] →+*
      (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk (fiberPoint a t) ⧸
        Ideal.span {fiberEval a t P} :=
  (Ideal.Quotient.mk _).comp (fiberEval a t)

lemma surjective_fiberQuotientMap (hP : P.Monic) (t : 𝕜) :
    Function.Surjective (fiberQuotientMap P t) := by
  intro y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g, hg⟩ := exists_sub_fiberEval_mem_span (map_weierstrassFactor hP t) s
  rw [span_fiberEval_weierstrassFactor] at hg
  exact ⟨g, (Ideal.Quotient.eq.mpr hg).symm⟩

lemma ker_fiberQuotientMap (hP : P.Monic) (t : 𝕜) :
    RingHom.ker (fiberQuotientMap P t) = Ideal.span {weierstrassFactor a hP t} := by
  ext g
  rw [RingHom.mem_ker, fiberQuotientMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    ← span_fiberEval_weierstrassFactor hP t, Ideal.mem_span_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact Ideal.mem_span_singleton.mpr (dvd_of_fiberEval_mem_span (monic_weierstrassFactor hP t)
      (map_weierstrassFactor hP t) (Ideal.mem_span_singleton.mpr h))
  · exact map_dvd _ (Ideal.mem_span_singleton.mp h)

/-- **Weierstrass division at one point**: `𝒪_a[t]/(W) ≃ 𝒪_{(a,t)}/(P)` for the Weierstrass
factor `W` of `P` at `t`. -/
def weierstrassFactorQuotientEquiv (hP : P.Monic) (t : 𝕜) :
    ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] ⧸ Ideal.span {weierstrassFactor a hP t} ≃+*
      (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk (fiberPoint a t) ⧸
        Ideal.span {fiberEval a t P} :=
  (Ideal.quotEquivOfEq (ker_fiberQuotientMap hP t)).symm.trans
    (RingHom.quotientKerEquivOfSurjective (surjective_fiberQuotientMap hP t))

@[simp] lemma weierstrassFactorQuotientEquiv_mk (hP : P.Monic) (t : 𝕜)
    (g : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]) :
    weierstrassFactorQuotientEquiv hP t (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (fiberEval a t g) :=
  rfl

lemma span_eq_iInf_weierstrassFactor [IsAlgClosed 𝕜] (hP : P.Monic) :
    Ideal.span {P} = ⨅ t : residueRoots a P, Ideal.span {weierstrassFactor a hP t} := by
  rw [Ideal.iInf_span_singleton fun s t hst ↦
    isCoprime_weierstrassFactor hP (Subtype.coe_injective.ne hst), Finset.prod_coe_sort,
    prod_weierstrassFactor hP]

/-- **The Weierstrass isomorphism for germs**: for a monic `P ∈ 𝒪_{𝕜^σ,a}[t]`, `𝕜` algebraically
closed, evaluation of germs at the points `(a, t)`, `t` a root of `P(a, ·)`, induces a ring
isomorphism `𝒪_a[t]/(P) ≃ ∏_t 𝒪_{(a,t)}/(P)`. -/
def weierstrassStalkEquiv [IsAlgClosed 𝕜] (hP : P.Monic) :
    ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] ⧸ Ideal.span {P} ≃+*
      ∀ t : residueRoots a P, (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk (fiberPoint a t) ⧸
        Ideal.span {fiberEval a t P} :=
  (Ideal.quotEquivOfEq (span_eq_iInf_weierstrassFactor hP)).trans
    ((Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hst ↦
      (Ideal.isCoprime_span_singleton_iff _ _).mpr
        (isCoprime_weierstrassFactor hP (Subtype.coe_injective.ne hst))).trans
      (RingEquiv.piCongrRight fun t ↦ weierstrassFactorQuotientEquiv hP t))

@[simp] lemma weierstrassStalkEquiv_mk [IsAlgClosed 𝕜] (hP : P.Monic)
    (g : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X]) (t : residueRoots a P) :
    weierstrassStalkEquiv hP (Ideal.Quotient.mk _ g) t = Ideal.Quotient.mk _ (fiberEval a t g) :=
  rfl

end Decomposition

end AnalyticGeometry
