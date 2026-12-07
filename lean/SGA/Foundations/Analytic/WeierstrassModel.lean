/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassPolynomialStalk
import SGA.Foundations.Analytic.OkaAnalyticPolynomial
import Mathlib.RingTheory.AdjoinRoot

/-!
# The zero set of a monic polynomial over a local model

Let `D` be a local model `Z(D) ⊆ U ⊆ 𝕜^σ` and `ω(z, t) = tᵇ + ∑_{k < b} c_k(z) tᵏ` a monic
polynomial in `t` whose coefficients `c_k` are analytic on `U`. The *Weierstrass model*
`D.weierstrassModel c` is the local model in `𝕜^σ × 𝕜` cut out by the equations of `D` (pulled back
to `U × 𝕜`) and `ω`; the projection `(z, t) ↦ z` is a morphism of local models
`D.weierstrassProjection c` ([Grauert–Remmert, *Coherent analytic sheaves*, 2.3: Weierstrass
maps]).

For `a ∈ Z(D)` the points of the fibre over `a` are the `(a, t)` with `t` a root of `ω(a, ·)`, and
the *stalk Weierstrass isomorphism* (`bijective_weierstrassFiberMap`, `𝕜` algebraically closed)
says that
`(r_k)_{k < b} ↦ (∑_k r_k tᵏ)_{(a,t)}`, `𝒪_{Z(D),a}ᵇ → ∏_{ω(a,t) = 0} 𝒪_{Z(ω),(a,t)}`,
is bijective: `𝒪_{Z(D),a}[t]/(ω)` is free with basis `1, …, t^{b-1}` and is the product of the
local rings of `Z(ω)` at the points over `a`. This is the germ form of the statement that the
direct image of `𝒪_{Z(ω)}` under the projection is free of rank `b`; it comes from the case of a
smooth base (`AnalyticGeometry.weierstrassStalkEquiv`) by reduction modulo the equations of `D`.
-/

universe u

open MvPowerSeries Filter CategoryTheory TopologicalSpace Opposite
open scoped Polynomial Topology

noncomputable section

namespace AnalyticGeometry

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type u} [Fintype σ]

/-! ### Germs of polynomial functions -/

/-- The function `ω(z, t) = tᵇ + ∑_{k < b} c_k(z) tᵏ` on `𝕜^σ × 𝕜 = 𝕜^{Option σ}`. -/
def weierstrassFun {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) : (Option σ → 𝕜) → 𝕜 :=
  fun x ↦ x none ^ b + ∑ k, c k (baseCoordinates x) * x none ^ (k : ℕ)

omit [CompleteSpace 𝕜] in
lemma analyticAt_lastCoordinate_pow (n : ℕ) (x : Option σ → 𝕜) :
    AnalyticAt 𝕜 (fun y : Option σ → 𝕜 ↦ y none ^ n) x :=
  (analyticAt_apply none x).pow n

omit [CompleteSpace 𝕜] in
lemma analyticAt_comp_baseCoordinates {g : (σ → 𝕜) → 𝕜} {x : Option σ → 𝕜}
    (hg : AnalyticAt 𝕜 g (baseCoordinates x)) :
    AnalyticAt 𝕜 (fun y ↦ g (baseCoordinates y)) x :=
  hg.comp (analyticAt_baseCoordinates x)

omit [CompleteSpace 𝕜] in
lemma analyticAt_weierstrassFun {b : ℕ} {c : Fin b → (σ → 𝕜) → 𝕜} {x : Option σ → 𝕜}
    (hc : ∀ k, AnalyticAt 𝕜 (c k) (baseCoordinates x)) :
    AnalyticAt 𝕜 (weierstrassFun c) x := by
  refine (analyticAt_lastCoordinate_pow b x).add ?_
  have := Finset.univ.analyticAt_sum fun k _ ↦
    (analyticAt_comp_baseCoordinates (hc k)).mul (analyticAt_lastCoordinate_pow (k : ℕ) x)
  refine this.congr (Eventually.of_forall fun y ↦ ?_)
  simp

lemma germOf_lastCoordinate_pow (n : ℕ) (x : Option σ → 𝕜) :
    germOf (fun y : Option σ → 𝕜 ↦ y none ^ n) (analyticAt_lastCoordinate_pow n x) =
      lastCoordinateGerm x ^ n := by
  induction n with
  | zero => simpa using germOf_one
  | succ n ih =>
    rw [pow_succ, ← ih, lastCoordinateGerm, ← germOf_mul]
    exact germOf_congr _ (Eventually.of_forall fun y ↦ by simp [pow_succ])

/-- The polynomial `tᵇ + ∑ c_k tᵏ` with coefficients the germs of the `c_k` at `a`. -/
def germPolynomial {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (a : σ → 𝕜)
    (hc : ∀ k, AnalyticAt 𝕜 (c k) a) : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a)[X] :=
  Polynomial.X ^ b + ∑ k, Polynomial.C (germOf (c k) (hc k)) * Polynomial.X ^ (k : ℕ)

lemma degree_germPolynomial_sub_lt {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (a : σ → 𝕜)
    (hc : ∀ k, AnalyticAt 𝕜 (c k) a) :
    (∑ k, Polynomial.C (germOf (c k) (hc k)) * Polynomial.X ^ (k : ℕ)).degree <
      (b : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe b)).mpr fun k _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr k.2

lemma monic_germPolynomial {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (a : σ → 𝕜)
    (hc : ∀ k, AnalyticAt 𝕜 (c k) a) : (germPolynomial c a hc).Monic :=
  Polynomial.monic_X_pow_add (degree_germPolynomial_sub_lt c a hc)

lemma natDegree_germPolynomial {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (a : σ → 𝕜)
    (hc : ∀ k, AnalyticAt 𝕜 (c k) a) : (germPolynomial c a hc).natDegree = b := by
  rw [germPolynomial, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact degree_germPolynomial_sub_lt c a hc

/-- Pullback of germs at `a` along the projection, as germs at `(a, t)`. -/
def fiberPullback (a : σ → 𝕜) (t : 𝕜) :
    (analyticPresheaf 𝕜 (σ → 𝕜)).stalk a →+*
      (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk (fiberPoint a t) :=
  baseStalkPullback (fiberPoint a t)

lemma fiberEval_C (a : σ → 𝕜) (t : 𝕜) (r : (analyticPresheaf 𝕜 (σ → 𝕜)).stalk a) :
    fiberEval a t (Polynomial.C r) = fiberPullback a t r :=
  Polynomial.eval₂_C _ _

lemma fiberEval_X (a : σ → 𝕜) (t : 𝕜) :
    fiberEval a t Polynomial.X = lastCoordinateGerm (fiberPoint a t) := by
  exact Polynomial.eval₂_X _ _

lemma fiberPullback_germOf (a : σ → 𝕜) (t : 𝕜) (g : (σ → 𝕜) → 𝕜) (hg : AnalyticAt 𝕜 g a) :
    fiberPullback a t (germOf g hg) =
      germOf (fun y ↦ g (baseCoordinates y))
        (analyticAt_comp_baseCoordinates (x := fiberPoint a t) hg) :=
  stalkPullback_germOf _ _ g hg

/-- The germ at `(a, t)` of the polynomial with coefficients the germs of the `c_k` at `a` is the
germ of the function `ω`. -/
lemma fiberEval_germPolynomial {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (a : σ → 𝕜)
    (hc : ∀ k, AnalyticAt 𝕜 (c k) a) (t : 𝕜) :
    fiberEval a t (germPolynomial c a hc) =
      germOf (weierstrassFun c) (analyticAt_weierstrassFun (x := fiberPoint a t) hc) := by
  have hsum : ∀ k : Fin b, AnalyticAt 𝕜
      (fun y : Option σ → 𝕜 ↦ c k (baseCoordinates y) * y none ^ (k : ℕ)) (fiberPoint a t) :=
    fun k ↦ (analyticAt_comp_baseCoordinates (x := fiberPoint a t) (hc k)).mul
      (analyticAt_lastCoordinate_pow (k : ℕ) _)
  have hS : AnalyticAt 𝕜 (fun y ↦ ∑ k ∈ Finset.univ, (fun k (y : Option σ → 𝕜) ↦
      c k (baseCoordinates y) * y none ^ (k : ℕ)) k y) (fiberPoint a t) :=
    Finset.univ.analyticAt_fun_sum fun k _ ↦ hsum k
  have e₁ : germOf (weierstrassFun c) (analyticAt_weierstrassFun (x := fiberPoint a t) hc) =
      germOf _ (analyticAt_lastCoordinate_pow b (fiberPoint a t)) + germOf _ hS := by
    rw [← germOf_add]
    exact germOf_congr _ (Eventually.of_forall fun y ↦ by simp [weierstrassFun])
  rw [e₁, germOf_sum Finset.univ hsum hS, germOf_lastCoordinate_pow, germPolynomial, map_add,
    map_pow, fiberEval_X, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, fiberEval_C, fiberEval_X, ← germOf_lastCoordinate_pow]
  exact (congrArg (· * _) (fiberPullback_germOf a t (c k) (hc k))).trans (germOf_mul _ _).symm

/-- The value of `P(a, ·)` at a point is the value of `ω`. -/
lemma eval_map_germPolynomial {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (a : σ → 𝕜)
    (hc : ∀ k, AnalyticAt 𝕜 (c k) a) (t : 𝕜) :
    ((germPolynomial c a hc).map (evalStalk a)).eval t = weierstrassFun c (fiberPoint a t) := by
  rw [← evalStalk_fiberEval, fiberEval_germPolynomial, evalStalk_germOf]

/-- A polynomial of degree `< b` is the sum of its first `b` monomials. -/
lemma sum_fin_C_mul_X_pow_coeff {R : Type*} [CommRing R] {g : R[X]} {b : ℕ}
    (hg : g.degree < b) : ∑ k : Fin b, Polynomial.C (g.coeff k) * Polynomial.X ^ (k : ℕ) = g := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < b
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
      (hk (Fin.ext h.symm)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · rw [Finset.sum_eq_zero fun (k : Fin b) _ ↦ ite_eq_right_iff.mpr fun (h : n = k) ↦
      (hn (h ▸ k.2)).elim,
      Polynomial.coeff_eq_zero_of_degree_lt (hg.trans_le (by exact_mod_cast not_lt.mp hn))]

lemma degree_sum_fin_C_mul_X_pow_lt {R : Type*} [CommRing R] {b : ℕ} (d : Fin b → R) :
    (∑ k : Fin b, Polynomial.C (d k) * Polynomial.X ^ (k : ℕ)).degree < (b : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe b)).mpr fun k _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr k.2

lemma coeff_sum_fin_C_mul_X_pow {R : Type*} [CommRing R] {b : ℕ} (d : Fin b → R) (k : Fin b) :
    (∑ j : Fin b, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)).coeff k = d k := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
    (hj (Fin.ext h.symm)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-! ### The Weierstrass model -/

namespace LocalModelData

variable (D : LocalModelData 𝕜 (σ → 𝕜)) {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜)
  (hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z)

/-- The *Weierstrass model* of `ω = tᵇ + ∑ c_k tᵏ` over `D`: the local model in `𝕜^σ × 𝕜` with
ambient open `U × 𝕜` cut out by `ω` and the equations of `D`. -/
def weierstrassModel : LocalModelData 𝕜 (Option σ → 𝕜) where
  U := baseCoordinates ⁻¹' D.U
  isOpen_U := D.isOpen_U.preimage continuous_baseCoordinates
  k := D.k + 1
  f := Fin.cons (weierstrassFun c) fun i y ↦ D.f i (baseCoordinates y)
  analyticAt_f := Fin.cases (fun _ hx ↦ analyticAt_weierstrassFun fun k ↦ hc k _ hx)
    fun i _ hx ↦ analyticAt_comp_baseCoordinates (D.analyticAt_f i _ hx)

variable {D c hc}

omit [CompleteSpace 𝕜] in
lemma mem_weierstrassModel_zeroSet {x : Option σ → 𝕜} :
    x ∈ (D.weierstrassModel c hc).zeroSet ↔
      baseCoordinates x ∈ D.zeroSet ∧ weierstrassFun c x = 0 := by
  refine ⟨fun ⟨hU, h⟩ ↦ ⟨⟨hU, fun i ↦ h i.succ⟩, h ⟨0, Nat.succ_pos D.k⟩⟩,
    fun ⟨⟨hU, h⟩, hω⟩ ↦ ⟨hU, ?_⟩⟩
  exact Fin.cases hω fun i ↦ h i

variable (D c hc)

/-- The projection `(z, t) ↦ z` of the Weierstrass model onto `D`. -/
def weierstrassProjection : AnalyticMap (D.weierstrassModel c hc) D where
  toFun := baseCoordinates
  analyticAt y _ := analyticAt_baseCoordinates y
  mapsTo _ hy := hy.1
  mem_ideal y i := by
    rw [stalkPullback_germOf]
    exact Ideal.subset_span ⟨i.succ, rfl⟩

variable {D c hc}

/-- The ideal of the Weierstrass model at `(a, t)`: generated by `ω` and the equations of `D`. -/
lemma weierstrassModel_ideal (a : σ → 𝕜) (ha : a ∈ D.U) (t : 𝕜)
    (h : fiberPoint a t ∈ (D.weierstrassModel c hc).U) :
    (D.weierstrassModel c hc).ideal (fiberPoint a t) h =
      Ideal.span {fiberEval a t (germPolynomial c a fun k ↦ hc k a ha)} ⊔
        (D.ideal a ha).map (fiberPullback a t) := by
  have hgen (i : Fin D.k) : germOf (fun y ↦ D.f i (baseCoordinates y))
      (analyticAt_comp_baseCoordinates (x := fiberPoint a t) (D.analyticAt_f i a ha)) ∈
        (D.ideal a ha).map (fiberPullback a t) := by
    rw [← fiberPullback_germOf a t (D.f i) (D.analyticAt_f i a ha)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  have hω : fiberEval a t (germPolynomial c a fun k ↦ hc k a ha) =
      germOf ((D.weierstrassModel c hc).f ⟨0, Nat.succ_pos D.k⟩)
        ((D.weierstrassModel c hc).analyticAt_f ⟨0, Nat.succ_pos D.k⟩ _ h) :=
    fiberEval_germPolynomial c a _ t
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_of_eq hω))
    | succ i => exact Ideal.mem_sup_right (hgen i)
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, hω]
      exact Ideal.subset_span ⟨⟨0, Nat.succ_pos D.k⟩, rfl⟩
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, fiberPullback_germOf]
      exact Ideal.subset_span ⟨i.succ, rfl⟩

/-! ### The stalk Weierstrass isomorphism -/

section Fiber

variable (a : D.zeroSet)

/-- The polynomial `ω` at `a ∈ Z(D)`, with coefficients germs at `a`. -/
abbrev weierstrassGermPolynomial : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk (a : σ → 𝕜))[X] :=
  germPolynomial c a.1 fun k ↦ hc k a.1 (D.mem_U a)

lemma fiberPoint_mem_weierstrassModel_zeroSet {t : 𝕜}
    (ht : t ∈ residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a)) :
    fiberPoint a.1 t ∈ (D.weierstrassModel c hc).zeroSet := by
  refine mem_weierstrassModel_zeroSet.mpr ⟨a.2, ?_⟩
  rw [← eval_map_germPolynomial c a.1 fun k ↦ hc k a.1 (D.mem_U a)]
  exact (mem_residueRoots (monic_germPolynomial _ _ _)).mp ht

/-- The point `(a, t)` of the Weierstrass model, for `t` a root of `ω(a, ·)`. -/
abbrev rootPoint (t : residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a)) :
    (D.weierstrassModel c hc).zeroSet :=
  ⟨fiberPoint a.1 t, fiberPoint_mem_weierstrassModel_zeroSet a t.2⟩

/-- The stalk Weierstrass map `(r_k)_{k < b} ↦ (∑ r_k tᵏ)_{(a,t)}`, from `𝒪_{Z(D),a}ᵇ` to the
product of the local rings of the Weierstrass model at the points over `a`. -/
def weierstrassFiberMap (r : Fin b → D.Fiber a)
    (t : residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a)) :
    (D.weierstrassModel c hc).Fiber (rootPoint a t) :=
  ∑ k, (D.weierstrassProjection c hc).fiberMap (rootPoint a t) (r k) *
    (D.weierstrassModel c hc).classOf (rootPoint a t) (fun x ↦ x none ^ (k : ℕ))
      (analyticAt_lastCoordinate_pow _ _)

lemma weierstrassFiberMap_mk (r : Fin b → (analyticPresheaf 𝕜 (σ → 𝕜)).stalk (a : σ → 𝕜))
    (t : residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a)) :
    weierstrassFiberMap a (fun k ↦ Ideal.Quotient.mk _ (r k)) t =
      Ideal.Quotient.mk _ (fiberEval a.1 t
        (∑ k, Polynomial.C (r k) * Polynomial.X ^ (k : ℕ))) := by
  rw [weierstrassFiberMap, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, fiberEval_C, fiberEval_X, ← germOf_lastCoordinate_pow]
  rfl

theorem bijective_weierstrassFiberMap [IsAlgClosed 𝕜] :
    Function.Bijective (weierstrassFiberMap (D := D) (c := c) (hc := hc) a) := by
  set P := weierstrassGermPolynomial (c := c) (hc := hc) a
  have hP : P.Monic := monic_germPolynomial _ _ _
  have hPdeg : P.degree = b := by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero, natDegree_germPolynomial]
  set W := weierstrassStalkEquiv hP
  have hideal (t : residueRoots a.1 P) :
      (D.weierstrassModel c hc).ideal (rootPoint a t) (D.weierstrassModel c hc |>.mem_U _) =
        Ideal.span {fiberEval a.1 t P} ⊔ (D.ideal a.1 (D.mem_U a)).map (fiberPullback a.1 t) :=
    weierstrassModel_ideal a.1 (D.mem_U a) t _
  have hlift (v : ∀ t : residueRoots a.1 P, (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk
      (fiberPoint a.1 t)) : ∃ g : ((analyticPresheaf 𝕜 (σ → 𝕜)).stalk a.1)[X],
      ∀ t : residueRoots a.1 P, fiberEval a.1 t g - v t ∈ Ideal.span {fiberEval a.1 t P} := by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (W.symm fun t ↦ Ideal.Quotient.mk _ (v t))
    refine ⟨g, fun t ↦ Ideal.Quotient.eq.mp ?_⟩
    have := congrFun (congrArg W hg) t
    rwa [RingEquiv.apply_symm_apply, weierstrassStalkEquiv_mk] at this
  constructor
  · intro x x' hxx'
    obtain ⟨r, rfl⟩ : ∃ r : Fin b → (analyticPresheaf 𝕜 (σ → 𝕜)).stalk a.1,
        (fun k ↦ Ideal.Quotient.mk _ (r k)) = x :=
      ⟨fun k ↦ (Ideal.Quotient.mk_surjective (x k)).choose,
        funext fun k ↦ (Ideal.Quotient.mk_surjective (x k)).choose_spec⟩
    obtain ⟨r', rfl⟩ : ∃ r : Fin b → (analyticPresheaf 𝕜 (σ → 𝕜)).stalk a.1,
        (fun k ↦ Ideal.Quotient.mk _ (r k)) = x' :=
      ⟨fun k ↦ (Ideal.Quotient.mk_surjective (x' k)).choose,
        funext fun k ↦ (Ideal.Quotient.mk_surjective (x' k)).choose_spec⟩
    funext k
    refine Ideal.Quotient.eq.mpr ?_
    set g := ∑ j, Polynomial.C (r j - r' j) * Polynomial.X ^ (j : ℕ)
    have hdec (t : residueRoots a.1 P) : ∃ (u : (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk
        (fiberPoint a.1 t)) (h : Fin D.k → (analyticPresheaf 𝕜 (Option σ → 𝕜)).stalk
        (fiberPoint a.1 t)), fiberEval a.1 t g = u * fiberEval a.1 t P +
          ∑ i, h i * fiberPullback a.1 t (germOf (D.f i) (D.analyticAt_f i a.1 (D.mem_U a))) := by
      have h₀ := congrFun hxx' t
      rw [weierstrassFiberMap_mk, weierstrassFiberMap_mk, Ideal.Quotient.eq, hideal] at h₀
      have hg : fiberEval a.1 t g = fiberEval a.1 t
          (∑ j, Polynomial.C (r j) * Polynomial.X ^ (j : ℕ)) -
            fiberEval a.1 t (∑ j, Polynomial.C (r' j) * Polynomial.X ^ (j : ℕ)) := by
        rw [← map_sub, ← Finset.sum_sub_distrib]
        simp only [g, map_sub, sub_mul]
      rw [← hg, Submodule.mem_sup] at h₀
      obtain ⟨y, hy, z, hz, hyz⟩ := h₀
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      rw [LocalModelData.ideal, Ideal.map_span, ← Set.range_comp,
        Ideal.mem_span_range_iff_exists_fun] at hz
      obtain ⟨h, rfl⟩ := hz
      exact ⟨u, h, hyz.symm⟩
    choose u h hdec using hdec
    choose H hH using fun i ↦ hlift fun t ↦ h t i
    set G := ∑ i, Polynomial.C (germOf (D.f i) (D.analyticAt_f i a.1 (D.mem_U a))) * H i
    have hWG : W (Ideal.Quotient.mk _ g) = W (Ideal.Quotient.mk _ G) := by
      funext t
      rw [weierstrassStalkEquiv_mk, weierstrassStalkEquiv_mk, Ideal.Quotient.eq, hdec t]
      have e : u t * fiberEval a.1 t P + ∑ i, h t i *
          fiberPullback a.1 t (germOf (D.f i) (D.analyticAt_f i a.1 (D.mem_U a))) -
            fiberEval a.1 t G = u t * fiberEval a.1 t P - ∑ i,
              (fiberEval a.1 t (H i) - h t i) *
                fiberPullback a.1 t (germOf (D.f i) (D.analyticAt_f i a.1 (D.mem_U a))) := by
        have hG : fiberEval a.1 t G = ∑ i, fiberEval a.1 t (H i) *
            fiberPullback a.1 t (germOf (D.f i) (D.analyticAt_f i a.1 (D.mem_U a))) := by
          simp only [G, map_sum, map_mul, fiberEval_C, mul_comm]
        rw [hG, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [e]
      refine sub_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
        (sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (hH i t))
    have hdvd : P ∣ g - G :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (W.injective hWG))
    have hmod : g %ₘ P = G %ₘ P := by
      have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr hdvd
      have := map_sub (Polynomial.modByMonicHom P) g G
      simp only [Polynomial.modByMonicHom_apply] at this
      rwa [this, sub_eq_zero] at h0
    have hgmod : g %ₘ P = g := by
      rw [Polynomial.modByMonic_eq_self_iff hP, hPdeg]
      exact degree_sum_fin_C_mul_X_pow_lt _
    have hGmod : G %ₘ P = ∑ i, germOf (D.f i) (D.analyticAt_f i a.1 (D.mem_U a)) • (H i %ₘ P) := by
      rw [← Polynomial.modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.modByMonicHom_apply]
    have hk : r k - r' k = (G %ₘ P).coeff k := by
      rw [← hmod, hgmod, coeff_sum_fin_C_mul_X_pow]
    rw [hk, hGmod, Polynomial.finsetSum_coeff]
    refine sum_mem fun i _ ↦ ?_
    rw [Polynomial.coeff_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro v
    choose s hs using fun t ↦ Ideal.Quotient.mk_surjective (v t)
    obtain ⟨g, hg⟩ := hlift s
    refine ⟨fun k ↦ Ideal.Quotient.mk _ ((g %ₘ P).coeff k), funext fun t ↦ ?_⟩
    have hdeg : (g %ₘ P).degree < b := hPdeg ▸ Polynomial.degree_modByMonic_lt g hP
    rw [weierstrassFiberMap_mk, sum_fin_C_mul_X_pow_coeff hdeg, ← hs t, Ideal.Quotient.eq,
      hideal]
    refine Ideal.mem_sup_left ?_
    have e : fiberEval a.1 t (g %ₘ P) - s t =
        (fiberEval a.1 t g - s t) - fiberEval a.1 t (g /ₘ P) * fiberEval a.1 t P := by
      rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul]
      ring
    rw [e]
    exact sub_mem (hg t) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

end Fiber

end LocalModelData

end AnalyticGeometry
