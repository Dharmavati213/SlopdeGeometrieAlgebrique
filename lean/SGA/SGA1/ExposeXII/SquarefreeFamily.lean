/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.FundamentalGroupFGConvex
import SGA.SGA1.ExposeXII.FibrewiseCovering
import SGA.SGA1.ExposeXII.IntegralSeparatingFunction
import SGA.SGA1.ExposeXII.RiemannHigherPolyPoints
import SGA.SGA1.ExposeXII.RiemannExtensionCriterion

/-!
# The family of all monic squarefree polynomials of degree `n`

Let `Total n` be the set of pairs `(c, x)`, where `c` gives the coefficients of a monic squarefree polynomial `p` of degree `n`, and `x` is a
complex number with `p(x) ≠ 0`. It is the set of points of an affine variety, so the Riemann existence theorem holds for it.

* `SquarefreeFamily.nonempty_universalCovering`: for each `m` there is a finite covering of `Total n`, whose points are classes of paths in the
  fibres of `(c, x) ↦ c`, and on which all coverings with `m` sheets of these fibres become trivial. A given fibre of this covering is
  separated by a function which is integral over the polynomials.
-/

noncomputable section

open Topology Polynomial Set unitInterval CategoryTheory

namespace SGA.SGA1.ExposeXII.SquarefreeFamily

open RiemannHigher

variable {n : ℕ}

/-- The monic polynomial of degree `n` with given coefficients. -/
def poly (c : Fin n → ℂ) : ℂ[X] := Polynomial.X ^ n + ∑ i : Fin n, C (c i) * Polynomial.X ^ (i : ℕ)

variable (n) in
/-- The universal monic polynomial of degree `n`. -/
def upoly : (MvPolynomial (Fin n) ℂ)[X] :=
  Polynomial.X ^ n + ∑ i : Fin n, C (MvPolynomial.X i) * Polynomial.X ^ (i : ℕ)

lemma map_upoly (c : Fin n → ℂ) : (upoly n).map (MvPolynomial.eval c) = poly c := by
  simp [upoly, poly, Polynomial.map_sum]

lemma degree_sum_lt {R : Type*} [CommRing R] (c : Fin n → R) :
    (∑ i : Fin n, C (c i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
    (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2))

lemma monic_poly (c : Fin n → ℂ) : (poly c).Monic := monic_X_pow_add (degree_sum_lt c)

lemma monic_upoly : (upoly n).Monic := monic_X_pow_add (degree_sum_lt _)

lemma natDegree_poly (c : Fin n → ℂ) : (poly c).natDegree = n := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [poly, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_lt c), degree_X_pow]

lemma natDegree_upoly : (upoly n).natDegree = n := by
  have h := (monic_upoly (n := n)).natDegree_map (MvPolynomial.eval (0 : Fin n → ℂ))
  rw [map_upoly, natDegree_poly] at h
  exact h.symm

lemma coeff_poly (c : Fin n → ℂ) (k : ℕ) : (poly c).coeff k = if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  classical
  rw [poly, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h2 : k < n
  · rw [dite_eq_left h2, ite_eq_right (by omega), zero_add, Finset.sum_eq_single ⟨k, h2⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h ↦ hb (Fin.ext h.symm)
    · simp
  · rw [dite_eq_right h2, Finset.sum_eq_zero, add_zero]
    intro i _
    exact ite_eq_right (by have := i.2; omega)

lemma continuous_coeff_poly (k : ℕ) : Continuous fun c : Fin n → ℂ ↦ (poly c).coeff k := by
  simp only [coeff_poly]
  split_ifs <;> fun_prop

/-- The discriminant (up to sign) of the universal polynomial. -/
def disc (n : ℕ) : MvPolynomial (Fin n) ℂ := (upoly n).resultant (derivative (upoly n))

lemma eval_disc (c : Fin n → ℂ) : MvPolynomial.eval c (disc n) = (poly c).resultant (derivative (poly c)) := by
  have hd : (derivative (poly c)).natDegree = (derivative (upoly n)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, natDegree_poly, natDegree_upoly]
  rw [disc, ← resultant_map_map, ← derivative_map, map_upoly, natDegree_upoly, natDegree_poly, hd]

lemma eval_disc_ne_zero_iff (c : Fin n → ℂ) : MvPolynomial.eval c (disc n) ≠ 0 ↔ (poly c).Separable := by
  rw [eval_disc, Ne, resultant_eq_zero_iff, not_and, not_not]
  exact ⟨fun h ↦ h (Or.inl (monic_poly c).ne_zero), fun h _ ↦ h⟩

variable (n) in
/-- The monic squarefree polynomials. -/
abbrev Base : Type := {c : Fin n → ℂ // (poly c).Separable}

lemma isOpen_separable : IsOpen {c : Fin n → ℂ | (poly c).Separable} := by
  simp only [← eval_disc_ne_zero_iff]
  exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

instance : StronglyLocallyContractibleSpace (Base n) :=
  IsOpen.stronglyLocallyContractibleSpace isOpen_separable

variable (n) in
/-- The pairs of a monic squarefree polynomial and a number that is not a root. -/
abbrev Total : Type := PolyComplement fun c : Base n ↦ poly c.1

/-- The projection. -/
abbrev toBase (y : Total n) : Base n := y.1.1

/-- A number that is larger than the roots. -/
def far (c : Fin n → ℂ) : ℂ := ((2 + ∑ i, ‖c i‖ : ℝ) : ℂ)

lemma continuous_far : Continuous (far (n := n)) := by
  unfold far
  fun_prop

lemma norm_lt_of_isRoot (c : Fin n → ℂ) {x : ℂ} (hx : (poly c).IsRoot x) : ‖x‖ < 2 + ∑ i, ‖c i‖ := by
  have h1 := norm_le_of_isRoot_of_monic (monic_poly c) hx
  rw [natDegree_poly, Finset.sum_range] at h1
  have h2 : ∑ i : Fin n, ‖(poly c).coeff i‖ = ∑ i, ‖c i‖ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [coeff_poly, dite_eq_left i.2]
  linarith

lemma eval_far (c : Fin n → ℂ) : (poly c).eval (far c) ≠ 0 := by
  intro h
  have h1 := norm_lt_of_isRoot c h
  have h0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  rw [far, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
  exact lt_irrefl _ h1

/-- The section of the family given by `far`. -/
def sec (c : Base n) : Total n := ⟨(c, far c.1), eval_far c.1⟩

lemma sec_toBase (c : Base n) : toBase (sec c) = c := rfl

lemma continuous_sec : Continuous (sec (n := n)) := by
  unfold sec
  have := continuous_far (n := n)
  fun_prop

/-- Evaluation of polynomials in the coefficients and in the variable. -/
def ev (e : (Fin n → ℂ) × ℂ) : (MvPolynomial (Fin n) ℂ)[X] →+* ℂ :=
  (evalRingHom e.2).comp (mapRingHom (MvPolynomial.eval e.1))

lemma ev_apply (e : (Fin n → ℂ) × ℂ) (a : (MvPolynomial (Fin n) ℂ)[X]) : ev e a = (a.map (MvPolynomial.eval e.1)).eval e.2 := rfl

lemma continuous_ev (a : (MvPolynomial (Fin n) ℂ)[X]) : Continuous fun e : (Fin n → ℂ) × ℂ ↦ ev e a := by
  simp only [ev_apply, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le (p := a))), coeff_map]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

lemma differentiable_ev (a : (MvPolynomial (Fin n) ℂ)[X]) : Differentiable ℂ fun e : (Fin n → ℂ) × ℂ ↦ ev e a := by
  have hM (p : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun c : Fin n → ℂ ↦ MvPolynomial.eval c p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact hp.mul (differentiable_apply i)
  simp only [ev_apply, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le (p := a))), coeff_map]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  exact ((hM _).comp differentiable_fst).mul (differentiable_snd.pow i)

variable (n) in
/-- The equation of the complement of `Total n` in the affine space. -/
def eqn : (MvPolynomial (Fin n) ℂ)[X] := C (disc n) * upoly n

lemma ev_eqn (e : (Fin n → ℂ) × ℂ) : ev e (eqn n) = MvPolynomial.eval e.1 (disc n) * (poly e.1).eval e.2 := by
  rw [ev_apply, eqn, Polynomial.map_mul, map_C, map_upoly, eval_mul, eval_C]

variable (n) in
/-- `Total n` is the set of points of an affine variety. -/
def homeo : Points ℂ (Localization.Away (eqn n)) ≃ₜ Total n :=
  (polyAwayHomeomorph (eqn n)).trans
    { toFun y := ⟨(⟨Points.homeomorphMvPolynomial (Fin n) y.1.1, (eval_disc_ne_zero_iff _).mp fun h ↦ y.2 (by
          have h1 : ((eqn n).map (y.1.1 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom).eval y.1.2 =
              ev (Points.homeomorphMvPolynomial (Fin n) y.1.1, y.1.2) (eqn n) := by
            rw [ev_apply, toRingHom_eq_eval]
          rw [h1, ev_eqn, h, zero_mul])⟩, y.1.2), fun h ↦ y.2 (by
          have h1 : ((eqn n).map (y.1.1 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom).eval y.1.2 =
              ev (Points.homeomorphMvPolynomial (Fin n) y.1.1, y.1.2) (eqn n) := by
            rw [ev_apply, toRingHom_eq_eval]
          rw [h1, ev_eqn, h, mul_zero])⟩
      invFun y := ⟨((Points.homeomorphMvPolynomial (Fin n)).symm y.1.1.1, y.1.2), by
        change ((eqn n).map ((Points.homeomorphMvPolynomial (Fin n)).symm y.1.1.1 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom).eval y.1.2 ≠ 0
        rw [toRingHom_eq_eval, Homeomorph.apply_symm_apply]
        change ev (y.1.1.1, y.1.2) (eqn n) ≠ 0
        rw [ev_eqn]
        exact mul_ne_zero ((eval_disc_ne_zero_iff _).mpr y.1.1.2) y.2⟩
      left_inv y := Subtype.ext (Prod.ext (Homeomorph.symm_apply_apply _ _) rfl)
      right_inv y := Subtype.ext (Prod.ext (Subtype.ext (Homeomorph.apply_symm_apply _ _)) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
where
  toRingHom_eq_eval (w : Points ℂ (MvPolynomial (Fin n) ℂ)) : (w : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom =
      MvPolynomial.eval (Points.homeomorphMvPolynomial (Fin n) w) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · rw [MvPolynomial.eval_C]
      exact (w : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).commutes a
    · rw [MvPolynomial.eval_X]
      rfl

lemma ringHom_eq_ev (χ : Points ℂ (Localization.Away (eqn n))) :
    (χ : Localization.Away (eqn n) →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap (MvPolynomial (Fin n) ℂ)[X] _) =
      ev ((homeo n χ).1.1.1, (homeo n χ).1.2) := by
  refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_) ?_
  · have h1 : ev ((homeo n χ).1.1.1, (homeo n χ).1.2) (C (MvPolynomial.C a)) = a := by simp [ev_apply]
    refine Eq.trans ?_ h1.symm
    exact (((χ : Localization.Away (eqn n) →ₐ[ℂ] ℂ).comp (Algebra.ofId _ _)).commutes a)
  · have h1 : ev ((homeo n χ).1.1.1, (homeo n χ).1.2) (C (MvPolynomial.X i)) = (homeo n χ).1.1.1 i := by simp [ev_apply]
    exact Eq.trans rfl h1.symm
  · have h1 : ev ((homeo n χ).1.1.1, (homeo n χ).1.2) Polynomial.X = (homeo n χ).1.2 := by simp [ev_apply]
    exact Eq.trans rfl h1.symm

/-- The fundamental group of a space that is homeomorphic to `ℂ` without finitely many points is finitely generated. -/
lemma fg_fundamentalGroup {F : Type} [TopologicalSpace F] {S : Set ℂ} (hS : S.Finite) (e : (Sᶜ : Set ℂ) ≃ₜ F) (x : F) :
    Group.FG (FundamentalGroup F x) := by
  obtain ⟨y, rfl⟩ := e.surjective x
  have := Complex.fg_fundamentalGroup_compl hS y
  refine Group.fg_of_surjective (f := FundamentalGroup.map (e : C((Sᶜ : Set ℂ), F)) y) fun g ↦ ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (g : Path.Homotopic.Quotient (e y) (e y))
  let γ' : Path y y := ⟨⟨fun t ↦ e.symm (γ t), by fun_prop⟩, by simp, by simp⟩
  refine ⟨(Path.Homotopic.Quotient.mk γ' : Path.Homotopic.Quotient y y), ?_⟩
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
  exact e.apply_symm_apply _

lemma nonempty_pointedChart (c : Base n) : Nonempty (PointedChart (toBase (n := n)) sec sec_toBase c) :=
  nonempty_pointedChart_polyComplement (G := fun c : Base n ↦ poly c.1) (t₀ := fun c : Base n ↦ far c.1) (r := n) (fun c ↦ monic_poly c.1) (fun c ↦ natDegree_poly c.1)
    (fun k ↦ (continuous_coeff_poly k).comp continuous_subtype_val) (fun c ↦ c.2)
    (continuous_far.comp continuous_subtype_val) (fun c ↦ eval_far c.1) c

/-- A fibre of the family is `ℂ` without the roots. -/
def fibreHomeo (c : Base n) : ({x : ℂ | (poly c.1).IsRoot x}ᶜ : Set ℂ) ≃ₜ {x : Total n // toBase x = c} where
  toFun x := ⟨⟨(c, x.1), x.2⟩, rfl⟩
  invFun x := ⟨x.1.1.2, fun h ↦ x.1.2 (by
    have h1 : x.1.1.1 = c := x.2
    rw [h1]
    exact h)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨_, x⟩, hx⟩, rfl⟩
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance : ConnectedSpace (Total n) := by
  have hne : eqn n ≠ 0 := by
    refine mul_ne_zero (C_ne_zero.mpr fun h ↦ ?_) monic_upoly.ne_zero
    have h1 : (Polynomial.X ^ n - 1 : ℂ[X]).Separable := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact False.elim (by
          have h2 := (eval_disc_ne_zero_iff (0 : Fin 0 → ℂ)).mpr (by
            have : poly (0 : Fin 0 → ℂ) = 1 := by simp [poly]
            rw [this]
            exact separable_one)
          rw [h, map_zero] at h2
          exact h2 rfl)
      · exact (X_pow_sub_one_separable_iff).mpr (Nat.cast_ne_zero.mpr hn.ne')
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 := (eval_disc_ne_zero_iff (0 : Fin 0 → ℂ)).mpr (by
        have : poly (0 : Fin 0 → ℂ) = 1 := by simp [poly]
        rw [this]
        exact separable_one)
      rw [h, map_zero] at h2
      exact h2 rfl
    · let c : Fin n → ℂ := fun i ↦ if (i : ℕ) = 0 then -1 else 0
      have hc : poly c = Polynomial.X ^ n - 1 := by
        rw [poly, Finset.sum_eq_single ⟨0, hn⟩]
        · simp [c, sub_eq_add_neg]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [c, this]
        · simp
      have h2 := (eval_disc_ne_zero_iff c).mpr (by rw [hc]; exact h1)
      rw [h, map_zero] at h2
      exact h2 rfl
  have hdom : IsDomain (Localization.Away (eqn n)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have h1 : ConnectedSpace (Points ℂ (Localization.Away (eqn n))) := Points.connectedComparison _ inferInstance
  exact (homeo n).surjective.connectedSpace (homeo n).continuous

/-- A finite covering of the family on which the coverings with `m` sheets of the fibres become trivial, with a function that is integral over
the polynomials and separates the fibre over a given point. -/
structure UniversalCovering (n m : ℕ) (e₀ : Total n) where
  /-- The covering. -/
  space : Type
  /-- Its topology. -/
  [top : TopologicalSpace space]
  /-- The projection. -/
  proj : space → Total n
  /-- The class of a path. -/
  cl : FibrePath (toBase (n := n)) sec → space
  /-- The separating function. -/
  t : space → ℂ
  /-- The monic equation. -/
  R₀ : (MvPolynomial (Fin n) ℂ)[X][X]
  /-- The equation that is separable at the given point. -/
  R₁ : (MvPolynomial (Fin n) ℂ)[X][X]
  /-- A bound for the number of sheets. -/
  K : ℕ
  isCoveringMap : IsCoveringMap proj
  finite : ∀ x, (proj ⁻¹' {x}).Finite
  card_le : ∀ x, Nat.card (proj ⁻¹' {x}) ≤ K
  proj_cl : ∀ γ, proj (cl γ) = γ.1 1
  fibreSame : ∀ γ γ', cl γ = cl γ' → FibreSame sec_toBase m γ γ'
  exists_section : ∀ c : space, ∃ A : Set space, A ∈ 𝓝 c ∧ ∃ s : A → FibrePath (toBase (n := n)) sec,
    Continuous s ∧ ∀ a : A, cl (s a) = (a : space)
  continuous_t : Continuous t
  monic : R₀.Monic
  root₀ : ∀ c, R₀.eval₂ (ev ((proj c).1.1.1, (proj c).1.2)) (t c) = 0
  root₁ : ∀ c, R₁.eval₂ (ev ((proj c).1.1.1, (proj c).1.2)) (t c) = 0
  separable : (R₁.map (ev (e₀.1.1.1, e₀.1.2))).Separable
  natDegree : (R₁.map (ev (e₀.1.1.1, e₀.1.2))).natDegree = R₁.natDegree
  injOn : Set.InjOn t (proj ⁻¹' {e₀})

theorem nonempty_universalCovering (n m : ℕ) (e₀ : Total n) : Nonempty (UniversalCovering n m e₀) := by
  obtain ⟨K⟩ : Nonempty (∀ c : Base n, PointedChart (toBase (n := n)) sec sec_toBase c) := ⟨fun c ↦ (nonempty_pointedChart c).some⟩
  have hS (c : Base n) : {x : ℂ | (poly c.1).IsRoot x}.Finite := finite_setOfPred_isRoot (monic_poly c.1).ne_zero
  have hF (c : Base n) : StronglyLocallyContractibleSpace (K c).F := by
    let e := ((fibreHomeo c).trans ((K c).fibreHomeo (K c).mem_N)).symm
    have : StronglyLocallyContractibleSpace ({x : ℂ | (poly c.1).IsRoot x}ᶜ : Set ℂ) :=
      IsOpen.stronglyLocallyContractibleSpace (hS c).isClosed.isOpen_compl
    exact e.isOpenEmbedding.stronglyLocallyContractibleSpace
  obtain ⟨Z, tZ, q, cl, hq, hfin, hcl, hsame, hsec⟩ := exists_fibrewiseCovering (π := toBase (n := n)) (sec := sec)
    (hsec := sec_toBase) (continuous_fst.comp continuous_subtype_val) K hF
    (fun c ↦ fg_fundamentalGroup (hS c) ((fibreHomeo c).trans ((K c).fibreHomeo (K c).mem_N)) _) m
  let E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away (eqn n)))) :=
    ⟨Over.mk (TopCat.ofHom ⟨fun c : Z ↦ (homeo n).symm (q c), (homeo n).symm.continuous.comp hq.continuous⟩),
      hq.homeomorph_comp (homeo n).symm, fun x ↦ by
        refine (hfin (homeo n x)).subset fun c (hc : (homeo n).symm (q c) = x) ↦ ?_
        change q c = homeo n x
        rw [← hc, Homeomorph.apply_symm_apply]⟩
  obtain ⟨t, R₀, R₁, ht, hR₀, h0, h1, hs, hd, hi⟩ := exists_integral_function (eqn n) E ((homeo n).symm e₀)
  have hcard : ∃ N, ∀ x, Nat.card (q ⁻¹' {x}) = N := by
    have h1 : IsLocallyConstant fun x ↦ Nat.card (q ⁻¹' {x}) :=
      (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ hq.eventually_card_fiber_eq x
    exact ⟨_, fun x ↦ h1.apply_eq_of_preconnectedSpace x e₀⟩
  obtain ⟨N, hN⟩ := hcard
  have hev (c : Z) : (E.obj.hom c : Localization.Away (eqn n) →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap (MvPolynomial (Fin n) ℂ)[X] _) =
      ev ((q c).1.1.1, (q c).1.2) := by
    have h2 := ringHom_eq_ev (E.obj.hom c)
    have h3 : homeo n (E.obj.hom c) = q c := Homeomorph.apply_symm_apply _ _
    rw [h3] at h2
    exact h2
  have hev₀ : (((homeo n).symm e₀ : Points ℂ (Localization.Away (eqn n))) : Localization.Away (eqn n) →ₐ[ℂ] ℂ).toRingHom.comp
      (algebraMap (MvPolynomial (Fin n) ℂ)[X] _) = ev (e₀.1.1.1, e₀.1.2) := by
    have h2 := ringHom_eq_ev ((homeo n).symm e₀)
    rw [Homeomorph.apply_symm_apply] at h2
    exact h2
  refine ⟨⟨Z, q, cl, t, R₀, R₁, N, hq, hfin, fun x ↦ (hN x).le, hcl, hsame, hsec, ht, hR₀, fun c ↦ ?_, fun c ↦ ?_, ?_, ?_, ?_⟩⟩
  · rw [← hev]
    exact h0 c
  · rw [← hev]
    exact h1 c
  · rw [← hev₀]
    exact hs
  · rw [← hev₀]
    exact hd
  · intro a (ha : q a = e₀) b (hb : q b = e₀) hab
    refine hi ?_ ?_ hab
    · change (homeo n).symm (q a) = _
      rw [ha]
    · change (homeo n).symm (q b) = _
      rw [hb]

end SGA.SGA1.ExposeXII.SquarefreeFamily
