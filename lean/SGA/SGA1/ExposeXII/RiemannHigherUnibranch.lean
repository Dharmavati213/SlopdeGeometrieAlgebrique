/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalAnalyticGerm
import SGA.SGA1.ExposeXII.BranchedCover
import SGA.Foundations.Analytic.Analytification
import SGA.SGA1.ExposeXII.PrimitiveElement
import SGA.SGA1.ExposeXII.RiemannHigher
import SGA.Foundations.Analytic.SheetSums
import SGA.Foundations.Analytic.Osgood

/-!
# Normal complex varieties are locally irreducible

Let `A` be a normal domain of finite type over `ℂ`, `g ∈ A` nonzero and `x ∈ X(ℂ)`. Then `x` has arbitrarily
small open neighbourhoods `V` such that `V ∖ V(g)` is connected
(`topologicallyUnibranchStatement : TopologicallyUnibranchStatement`).

Proof. Project `X(ℂ)` to `ℂᵈ` by a Noether normalization `π`, a covering outside a hypersurface `h = 0`. Let
`V` be the part near `x` of the inverse image of a small ball. Suppose `V ∖ {h = 0}` is the disjoint union of
two nonempty open sets `P` and `Q`. Let `θ` be a primitive element with minimal polynomial `F`, and `e` the
function equal to `1` on `P` and `0` on the other sheets. The sums `∑ e(y) θ(y)ᵐ` over the fibres of `π`,
multiplied by `h²`, are analytic functions of the base point. By Lagrange interpolation so is a function `L`
equal to `h² e F'(θ)` on `V`. Then `L (L - h² F'(θ)) = 0` near `x`. Since `A` is normal, one factor vanishes
near `x`, so `e = 0` or `e = 1` near `x`. But both `P` and `Q` come arbitrarily close to `x`.
-/

noncomputable section

open Topology Set Filter Metric Polynomial

namespace SGA.SGA1.ExposeXII

namespace RiemannHigher

/-- A branched covering of `ℂᵈ` with the data used below: a function `h` on the base, outside which `π` is a
covering, and a function `θ` which is a simple root of a monic polynomial there and separates the points of
the fibres. -/
structure SheetData (A : Type) [CommRing A] [Algebra ℂ A] where
  /-- The dimension of the base. -/
  d : ℕ
  /-- The projection. -/
  π : Points ℂ A → (Fin d → ℂ)
  /-- The coordinates of the projection. -/
  c : Fin d → A
  π_apply : ∀ φ i, π φ i = φ (c i)
  proper : IsProperMap π
  finite : ∀ z, (π ⁻¹' {z}).Finite
  /-- The equation of the branch locus. -/
  h : MvPolynomial (Fin d) ℂ
  cov : IsCoveringMapOn π {z | MvPolynomial.eval z h ≠ 0}
  dense : Dense (π ⁻¹' {z | MvPolynomial.eval z h ≠ 0})
  /-- The primitive element. -/
  θ : A
  /-- The number of coefficients of its minimal polynomial. -/
  n : ℕ
  /-- The coefficients of its minimal polynomial. -/
  a : ℕ → MvPolynomial (Fin d) ℂ
  root : ∀ φ, ∑ i ∈ Finset.range n, MvPolynomial.eval (π φ) (a i) * φ θ ^ i = 0
  simple : ∀ φ, MvPolynomial.eval (π φ) h ≠ 0 →
    ∑ i ∈ Finset.range n, MvPolynomial.eval (π φ) (a i) * (i * φ θ ^ (i - 1)) ≠ 0
  sep : ∀ φ ψ, π φ = π ψ → MvPolynomial.eval (π φ) h ≠ 0 → φ θ = ψ θ → φ = ψ

/-- A domain of finite type has such data, with `h` divisible by a given nonzero `g`: where `h ≠ 0`, also
`g ≠ 0`. -/
theorem exists_sheetData (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {g : A} (hg : g ≠ 0) : ∃ D : SheetData A,
      ∀ φ : Points ℂ A, MvPolynomial.eval (D.π φ) D.h ≠ 0 → φ g ≠ 0 := by
  classical
  obtain ⟨D, g₀, hinj, hfin, hproj⟩ := Points.exists_branchedCover A
  let R := MvPolynomial (Fin D.dim) ℂ
  let : Algebra R A := g₀.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := .of_algebraMap_eq fun c ↦ (g₀.commutes c).symm
  have : Module.Finite R A := hfin
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  have : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (FractionRing R)).injective
  have heval : ∀ (φ : Points ℂ A) (p : R), MvPolynomial.eval (D.proj φ) p = φ (algebraMap R A p) := by
    intro φ p
    have : MvPolynomial.eval (D.proj φ) = φ.toRingHom.comp (algebraMap R A) := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
      · simp only [MvPolynomial.eval_C, RingHom.coe_comp, Function.comp_apply]
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact (φ.apply_algebraMap c).symm
      · rw [MvPolynomial.eval_X, hproj]
        rfl
    exact congr($this p)
  obtain ⟨θ, g₁, hg₁, hθ⟩ := exists_smul_mem_adjoin R A
  obtain ⟨a, b, c, hc, hab⟩ := exists_bezout_minpoly R A θ
  have hint : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
  have hgint : IsIntegral R g := Algebra.IsIntegral.isIntegral g
  have hne := Ideal.comap_ne_bot_of_integral_mem hg (Ideal.mem_span_singleton_self g) hgint
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hr
  let F := minpoly R θ
  let h : R := D.disc * g₁ * c * r
  have hh0 : h ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero D.disc_ne_zero hg₁) hc) hr0
  have hsplit : ∀ z, MvPolynomial.eval z h ≠ 0 → MvPolynomial.eval z D.disc ≠ 0 ∧
      MvPolynomial.eval z g₁ ≠ 0 ∧ MvPolynomial.eval z c ≠ 0 ∧ MvPolynomial.eval z r ≠ 0 := by
    intro z hz
    simp only [h, map_mul] at hz
    refine ⟨fun h0 ↦ hz ?_, fun h0 ↦ hz ?_, fun h0 ↦ hz ?_, fun h0 ↦ hz ?_⟩ <;> rw [h0] <;> ring
  have haeval : ∀ (φ : Points ℂ A) (p : R[X]), φ (aeval θ p) =
      ∑ i ∈ Finset.range (p.natDegree + 1), MvPolynomial.eval (D.proj φ) (p.coeff i) * φ θ ^ i := by
    intro φ p
    rw [aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_pow, heval]
  have haeval' : ∀ (φ : Points ℂ A) (p : R[X]), φ (aeval θ (derivative p)) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        MvPolynomial.eval (D.proj φ) (p.coeff i) * (i * φ θ ^ (i - 1)) := by
    intro φ p
    have h₁ : derivative p = ∑ i ∈ Finset.range (p.natDegree + 1),
        C (p.coeff i * i) * Polynomial.X ^ (i - 1) := by
      rw [derivative_apply, sum_over_range]
      intro i
      simp
    rw [h₁, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_mul, map_mul, map_natCast, map_natCast,
      map_pow, heval, mul_assoc]
  have hroot : ∀ φ : Points ℂ A, φ (aeval θ F) = 0 := fun φ ↦ by
    rw [minpoly.aeval, map_zero]
  refine ⟨⟨D.dim, D.proj, fun i ↦ g₀ (MvPolynomial.X i), hproj, D.isProperMap_proj,
    D.finite_proj_preimage, h, D.isCoveringMapOn_proj.mono fun z hz ↦ (hsplit z hz).1, ?_, θ,
    F.natDegree + 1, F.coeff, ?_, ?_, ?_⟩, ?_⟩
  · have hhA : algebraMap R A h ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hh0)
    have := Points.dense_apply_ne_zero AffineAnalytification.rueckertNullstellensatz hhA
    convert this using 1
    ext φ
    simp only [mem_preimage, mem_ofPred_eq, heval]
  · intro φ
    rw [← haeval]
    exact hroot φ
  · intro φ hφ
    rw [← haeval']
    intro h0
    have h₁ := congrArg (fun p : R[X] ↦ φ (aeval θ p)) hab
    simp only [map_add, map_mul, aeval_C] at h₁
    rw [hroot, h0, mul_zero, mul_zero, add_zero, ← heval] at h₁
    exact (hsplit _ hφ).2.2.1 h₁.symm
  · intro φ ψ hφψ hφ hθφ
    refine Points.ext fun b ↦ ?_
    have hb := hθ b
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨p, hp⟩ := hb
    have hp' : aeval θ p = algebraMap R A g₁ * b := by
      rw [← Algebra.smul_def]
      exact hp
    have e : φ (aeval θ p) = ψ (aeval θ p) := by
      rw [haeval, haeval, hφψ, hθφ]
    rw [hp', map_mul, map_mul, ← heval, ← heval, hφψ] at e
    rw [hφψ] at hφ
    exact mul_left_cancel₀ (hsplit _ hφ).2.1 e
  · intro φ hφ h0
    refine (hsplit _ hφ).2.2.2 ?_
    change MvPolynomial.eval (D.proj φ) r = 0
    rw [heval, ← hu, map_mul, h0, mul_zero]

namespace SheetData

variable {A : Type} [CommRing A] [Algebra ℂ A] (D : SheetData A)

/-- The interpolation function: `∑ᵢ aᵢ ∑_{k < i} θᵏ θ'^{i-1-k}`. -/
def interp (z : Fin D.d → ℂ) (s t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range D.n, MvPolynomial.eval z (D.a i) *
    ∑ k ∈ Finset.range i, s ^ k * t ^ (i - 1 - k)

lemma interp_eq_zero {φ ψ : Points ℂ A} (h : D.π φ = D.π ψ)
    (hh : MvPolynomial.eval (D.π φ) D.h ≠ 0) (hne : φ ≠ ψ) :
    D.interp (D.π φ) (φ D.θ) (ψ D.θ) = 0 := by
  have hθ : φ D.θ - ψ D.θ ≠ 0 := sub_ne_zero.mpr fun e ↦ hne (D.sep φ ψ h hh e)
  refine (mul_eq_zero.mp ?_).resolve_right hθ
  have h₁ := D.root φ
  have h₂ := D.root ψ
  rw [← h] at h₂
  rw [interp, Finset.sum_mul]
  have : ∀ i ∈ Finset.range D.n, MvPolynomial.eval (D.π φ) (D.a i) *
      (∑ k ∈ Finset.range i, φ D.θ ^ k * ψ D.θ ^ (i - 1 - k)) * (φ D.θ - ψ D.θ) =
      MvPolynomial.eval (D.π φ) (D.a i) * φ D.θ ^ i -
        MvPolynomial.eval (D.π φ) (D.a i) * ψ D.θ ^ i := fun i _ ↦ by
    rw [mul_assoc, (Commute.all (φ D.θ) (ψ D.θ)).geom_sum₂_mul, mul_sub]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, h₁, h₂, sub_zero]

lemma interp_self (φ : Points ℂ A) : D.interp (D.π φ) (φ D.θ) (φ D.θ) =
    ∑ i ∈ Finset.range D.n, MvPolynomial.eval (D.π φ) (D.a i) * (i * φ D.θ ^ (i - 1)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [geom_sum₂_self]

open Classical in
/-- `h²` times the sum of `θᵐ` over the sheets in `P`. -/
def sheetSum (P : Set (Points ℂ A)) (m : ℕ) (z : Fin D.d → ℂ) : ℂ :=
  MvPolynomial.eval z D.h ^ 2 *
    ∑ y ∈ (D.finite z).toFinset, if y ∈ P then y D.θ ^ m else 0

/-- The function equal to `h² e F'(θ)`, `e` the characteristic function of `P`. -/
def indicator (P : Set (Points ℂ A)) (z : Fin D.d → ℂ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range D.n, MvPolynomial.eval z (D.a i) *
    ∑ k ∈ Finset.range i, s ^ k * D.sheetSum P (i - 1 - k) z

open Classical in
lemma indicator_eq_sum (P : Set (Points ℂ A)) (z : Fin D.d → ℂ) (s : ℂ) :
    D.indicator P z s = MvPolynomial.eval z D.h ^ 2 *
      ∑ y ∈ (D.finite z).toFinset, if y ∈ P then D.interp z s (y D.θ) else 0 := by
  simp only [indicator, sheetSum, interp]
  have h₁ : ∀ y : Points ℂ A, (if y ∈ P then ∑ i ∈ Finset.range D.n,
      MvPolynomial.eval z (D.a i) * ∑ k ∈ Finset.range i, s ^ k * y D.θ ^ (i - 1 - k) else 0) =
      ∑ i ∈ Finset.range D.n, MvPolynomial.eval z (D.a i) * ∑ k ∈ Finset.range i,
        s ^ k * (if y ∈ P then y D.θ ^ (i - 1 - k) else 0) := fun y ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y _ ↦ h₁ y, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]

/-- The value of `indicator` at a point of `X(ℂ)`. -/
lemma indicator_apply (P : Set (Points ℂ A)) (φ : Points ℂ A) [Decidable (φ ∈ P)] :
    D.indicator P (D.π φ) (φ D.θ) = if φ ∈ P then MvPolynomial.eval (D.π φ) D.h ^ 2 *
      ∑ i ∈ Finset.range D.n, MvPolynomial.eval (D.π φ) (D.a i) * (i * φ D.θ ^ (i - 1)) else 0 := by
  classical
  rw [indicator_eq_sum]
  by_cases hh : MvPolynomial.eval (D.π φ) D.h = 0
  · rw [hh]
    simp
  rw [Finset.sum_eq_single φ]
  · rw [interp_self]
    split_ifs <;> simp
  · intro ψ hψ hne
    rw [Set.Finite.mem_toFinset] at hψ
    have hψ' : D.π φ = D.π ψ := (show D.π ψ = D.π φ from hψ).symm
    rw [D.interp_eq_zero hψ' hh hne.symm, ite_self]
  · intro h
    exact (h ((D.finite _).mem_toFinset.mpr rfl)).elim

/-- The fibres outside `h = 0` have at most `n` points. -/
lemma card_le (z : Fin D.d → ℂ) (hz : MvPolynomial.eval z D.h ≠ 0) :
    (D.finite z).toFinset.card ≤ D.n := by
  classical
  rcases (D.finite z).toFinset.eq_empty_or_nonempty with h0 | ⟨φ₀, hφ₀⟩
  · rw [h0]
    exact Nat.zero_le _
  have hφ₀' : D.π φ₀ = z := (D.finite z).mem_toFinset.mp hφ₀
  let p : ℂ[X] := ∑ i ∈ Finset.range D.n, C (MvPolynomial.eval z (D.a i)) * Polynomial.X ^ i
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have h₁ : (derivative p).eval (φ₀ D.θ) =
        ∑ i ∈ Finset.range D.n, MvPolynomial.eval z (D.a i) * (i * φ₀ D.θ ^ (i - 1)) := by
      simp only [p, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
        eval_pow, eval_X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h0, derivative_zero, eval_zero] at h₁
    exact D.simple φ₀ (by rw [hφ₀']; exact hz) (by rw [hφ₀']; exact h₁.symm)
  have hinj : Set.InjOn (fun φ : Points ℂ A ↦ φ D.θ) (D.finite z).toFinset := fun φ hφ ψ hψ h ↦ by
    have h₁ : D.π φ = z := (D.finite z).mem_toFinset.mp hφ
    have h₂ : D.π ψ = z := (D.finite z).mem_toFinset.mp hψ
    exact D.sep φ ψ (h₁.trans h₂.symm) (by rw [h₁]; exact hz) h
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : (D.finite z).toFinset.image (fun φ : Points ℂ A ↦ φ D.θ) ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hy
    have h₁ : D.π φ = z := (D.finite z).mem_toFinset.mp hφ
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    have := D.root φ
    rwa [h₁] at this
  refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' p).trans ?_))
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hi).le

/-- The sums over the sheets in `P` are analytic on a ball, if `P` is open and closed over the complement of
`h = 0` in the ball. -/
lemma analyticAt_sheetSum {z₀ : Fin D.d → ℂ} {r : ℝ} {P : Set (Points ℂ A)} (hP : IsOpen P)
    (hP' : IsOpen (D.π ⁻¹' (ball z₀ r ∩ {z | MvPolynomial.eval z D.h ≠ 0}) \ P)) (m : ℕ)
    {z : Fin D.d → ℂ} (hz : z ∈ ball z₀ r) : AnalyticAt ℂ (D.sheetSum P m) z := by
  classical
  refine AnalyticGeometry.analyticAt_of_differentiableOn (U := ball z₀ r) isOpen_ball
    (fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_) hz
  have hpoly : ∀ p : MvPolynomial (Fin D.d) ℂ, Differentiable ℂ fun z ↦ MvPolynomial.eval z p :=
    fun p z ↦ (AnalyticGeometry.analyticAt_eval_mvPolynomial p z).differentiableAt
  by_cases hh : MvPolynomial.eval z D.h = 0
  · -- bounded near `z`
    have hK : IsCompact (D.π ⁻¹' closedBall z 1) :=
      D.proper.isCompact_preimage (isCompact_closedBall z 1)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun φ : Points ℂ A ↦ φ D.θ)
      (Points.continuous_apply D.θ).continuousOn
    let s : (Fin D.d → ℂ) → ℂ := fun z ↦ if MvPolynomial.eval z D.h = 0 then 0 else
      ∑ y ∈ (D.finite z).toFinset, if y ∈ P then y D.θ ^ m else 0
    have hs : ∀ᶠ z' in 𝓝 z, ‖s z'‖ ≤ (D.n : ℝ) * max C 1 ^ m := by
      filter_upwards [closedBall_mem_nhds z one_pos] with z' hz'
      by_cases hh' : MvPolynomial.eval z' D.h = 0
      · simp only [s, hh', ite_true, norm_zero]
        positivity
      simp only [s, hh', ite_false]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (max C 1 ^ m) fun y hy ↦ ?_).trans ?_
      · have hy' : D.π y = z' := (D.finite z').mem_toFinset.mp hy
        have hyC : ‖y D.θ‖ ≤ C := hC y (show D.π y ∈ closedBall z 1 by rw [hy']; exact hz')
        split_ifs
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hyC.trans (le_max_left _ _)) m
        · rw [norm_zero]
          positivity
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast D.card_le z' hh'
    refine (differentiableAt_sq_mul (hpoly D.h z) hh hs).congr_of_eventuallyEq
      (Eventually.of_forall fun z' ↦ ?_)
    by_cases hh' : MvPolynomial.eval z' D.h = 0
    · simp [sheetSum, hh']
    · simp [sheetSum, s, hh']
  · refine ((hpoly D.h z).pow 2).mul ?_
    exact (D.cov.mono inter_subset_right).differentiableAt_sum_sheets (W := ball z₀ r ∩
      {z | MvPolynomial.eval z D.h ≠ 0}) D.finite hP hP' (Points.continuous_apply D.θ)
      (fun i ↦ hpoly (D.a i)) D.root (fun y hy ↦ D.simple y hy.2) m ⟨hz, hh⟩

end SheetData

end RiemannHigher

open RiemannHigher

/-- **Normal complex varieties are locally irreducible.** This proves `TopologicallyUnibranchStatement`: for
`A` a normal domain of finite type over `ℂ`, `g ≠ 0` and `x ∈ X(ℂ)`, `x` has arbitrarily small open
neighbourhoods `V` with `V ∖ V(g)` preconnected. -/
theorem topologicallyUnibranchStatement : TopologicallyUnibranchStatement := by
  classical
  intro A _ _ _ _ _ g hg x N hN
  obtain ⟨D, hDg⟩ := exists_sheetData A hg
  obtain ⟨m, q, hq, hqG⟩ := Points.eventually_eq_zero_or_of_mul A
  -- a small neighbourhood of `x`, separated from the rest of the fibre
  set z₀ := D.π x with hz₀
  have hfib : IsCompact (D.π ⁻¹' {z₀} \ {x}) := ((D.finite z₀).sdiff).isCompact
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hfU₂, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton hfib (disjoint_singleton_left.mpr fun h ↦ h.2 rfl)
  set U := U₁ ∩ interior N with hUdef
  have hUo : IsOpen U := hU₁.inter isOpen_interior
  have hxU : x ∈ U := ⟨hxU₁ rfl, mem_interior_iff_mem_nhds.mpr hN⟩
  have hUU₂ : Disjoint U U₂ := hdisj.mono_left inter_subset_left
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, D.π ⁻¹' ball z₀ r ⊆ U ∪ U₂ := by
    have h := D.proper.isClosedMap.eventually_nhds_fiber (p := (· ∈ U ∪ U₂)) z₀ fun x₀ hx₀ ↦ by
      by_cases h : x₀ = x
      · subst h; exact (hUo.union hU₂).mem_nhds (Or.inl hxU)
      · exact (hUo.union hU₂).mem_nhds (Or.inr (hfU₂ ⟨hx₀, h⟩))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨r, hr, fun y hy ↦ hrs hy y rfl⟩
  have hπ : Continuous D.π := D.proper.continuous
  set B := ball z₀ r with hB
  set W : Set (Fin D.d → ℂ) := {z | MvPolynomial.eval z D.h ≠ 0} with hW
  have hWo : IsOpen W := isOpen_ne_fun (MvPolynomial.continuous_eval D.h) continuous_const
  set V := U ∩ D.π ⁻¹' B with hV
  have hVo : IsOpen V := hUo.inter (isOpen_ball.preimage hπ)
  have hxV : x ∈ V := ⟨hxU, mem_ball_self hr⟩
  -- it is enough to remove `h = 0`
  suffices hmain : IsPreconnected (V ∩ D.π ⁻¹' W) by
    refine ⟨V, hVo, hxV, inter_subset_left.trans (inter_subset_right.trans interior_subset), ?_⟩
    refine hmain.subset_closure (fun φ hφ ↦ ⟨hφ.1, hDg φ hφ.2⟩) fun φ hφ ↦ ?_
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨ψ, hψO, hψW⟩ := mem_closure_iff_nhds.mp (D.dense φ) _
      (inter_mem hO (hVo.mem_nhds hφ.1))
    exact ⟨ψ, hψO.1, hψO.2, hψW⟩
  -- points of `V` outside `h = 0` can be joined to `x`
  have hjoin : ∀ y ∈ V ∩ D.π ⁻¹' W, ∃ Γ : Path y x, ∀ t : unitInterval, t ≠ 1 →
      Γ t ∈ V ∩ D.π ⁻¹' W := by
    rintro y ⟨⟨hyU, hyB⟩, hyW⟩
    obtain ⟨γ, hγr, hγW⟩ := exists_path_avoiding (q := D.h) hyB hyW
    have hUc : closure U ∩ D.π ⁻¹' range γ ⊆ U := by
      rintro u ⟨hu, t, ht⟩
      rcases hrU (show D.π u ∈ ball z₀ r from ht ▸ hγr t) with hu' | hu'
      · exact hu'
      · exact absurd hu' ((hUU₂.closure_left hU₂).notMem_of_mem_left hu)
    have hx' (x' : Points ℂ A) (hx'U : x' ∈ U) (hx'z : D.π x' = z₀) : x' = x := by
      by_contra hne
      exact hUU₂.notMem_of_mem_left hx'U (hfU₂ ⟨hx'z, hne⟩)
    obtain ⟨Γ, hΓU, hΓ⟩ := D.cov.exists_path_lift hπ γ hγW
      (D.proper.isCompact_preimage (isCompact_range γ.continuous)) hUo hUc hyU rfl hxU rfl hx'
    refine ⟨Γ, fun t ht ↦ ⟨⟨hΓU t, ?_⟩, ?_⟩⟩
    · change D.π (Γ t) ∈ B
      rw [hΓ]
      exact hγr t
    · change D.π (Γ t) ∈ W
      rw [hΓ]
      exact hγW t ht
  -- suppose `V ∖ {h = 0}` is cut into two pieces
  intro u v hu hv huv hPne hQne
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  set P := V ∩ D.π ⁻¹' W ∩ u with hPdef
  set Q := V ∩ D.π ⁻¹' W ∩ v with hQdef
  have hVWo : IsOpen (V ∩ D.π ⁻¹' W) := hVo.inter (hWo.preimage hπ)
  have hP : IsOpen P := hVWo.inter hu
  have hQ : IsOpen Q := hVWo.inter hv
  have hPQ : Disjoint P Q := Set.disjoint_left.mpr fun y hy hy' ↦
    (hempty.subset ⟨hy.1, hy.2, hy'.2⟩ : y ∈ (∅ : Set (Points ℂ A)))
  have hcompl : D.π ⁻¹' (B ∩ W) \ P = Q ∪ (U₂ ∩ D.π ⁻¹' (B ∩ W)) := by
    ext y
    constructor
    · rintro ⟨⟨hyB, hyW⟩, hyP⟩
      rcases hrU hyB with hyU | hyU
      · have hyV : y ∈ V ∩ D.π ⁻¹' W := ⟨⟨hyU, hyB⟩, hyW⟩
        rcases huv hyV with h | h
        · exact (hyP ⟨hyV, h⟩).elim
        · exact Or.inl ⟨hyV, h⟩
      · exact Or.inr ⟨hyU, hyB, hyW⟩
    · rintro (hy | ⟨hyU, hyB, hyW⟩)
      · exact ⟨⟨hy.1.1.2, hy.1.2⟩, fun hyP ↦ Set.disjoint_left.mp hPQ hyP hy⟩
      · exact ⟨⟨hyB, hyW⟩, fun hyP ↦ hUU₂.notMem_of_mem_left hyP.1.1.1 hyU⟩
  have hP' : IsOpen (D.π ⁻¹' (B ∩ W) \ P) := by
    rw [hcompl]
    exact hQ.union (hU₂.inter ((isOpen_ball.inter hWo).preimage hπ))
  -- both pieces come arbitrarily close to `x`
  have hclose : ∀ S T : Set (Points ℂ A), IsOpen S → IsOpen T → Disjoint S T →
      V ∩ D.π ⁻¹' W ⊆ S ∪ T → S ⊆ V ∩ D.π ⁻¹' W → S.Nonempty → ∃ᶠ y in 𝓝 x, y ∈ S := by
    rintro S T hS hT hST hcov hSV ⟨y, hy⟩
    obtain ⟨Γ, hΓ⟩ := hjoin y (hSV hy)
    have hmem : ∀ t : unitInterval, t ≠ 1 → Γ t ∈ S := by
      have hpre : IsPreconnected {t : unitInterval | t ≠ 1} := by
        have : {t : unitInterval | t ≠ 1} = Iio 1 := by
          ext t
          exact ⟨fun h ↦ lt_of_le_of_ne unitInterval.le_one' h, fun h ↦ ne_of_lt h⟩
        rw [this]
        exact isPreconnected_Iio
      have himg : IsPreconnected (Γ '' {t : unitInterval | t ≠ 1}) :=
        hpre.image _ Γ.continuous.continuousOn
      have hsub : Γ '' {t : unitInterval | t ≠ 1} ⊆ S ∪ T := by
        rintro _ ⟨t, ht, rfl⟩
        exact hcov (hΓ t ht)
      have h0 : (Γ '' {t : unitInterval | t ≠ 1} ∩ S).Nonempty :=
        ⟨y, ⟨0, zero_ne_one, Γ.source⟩, hy⟩
      have := himg.subset_left_of_subset_union hS hT hST hsub h0
      exact fun t ht ↦ this ⟨t, ht, rfl⟩
    rw [Filter.frequently_iff]
    intro O hO
    have hΓ1 : Tendsto Γ (𝓝 1) (𝓝 x) := by
      have := Γ.continuous.tendsto 1
      rwa [Γ.target] at this
    have hne : (𝓝[≠] (1 : unitInterval)).NeBot := inferInstance
    obtain ⟨t, htO, ht⟩ := ((hΓ1.mono_left nhdsWithin_le_nhds).eventually hO |>.and
      (self_mem_nhdsWithin : {(1 : unitInterval)}ᶜ ∈ 𝓝[≠] (1 : unitInterval))).exists
    exact ⟨Γ t, htO, hmem t ht⟩
  have hPx : ∃ᶠ y in 𝓝 x, y ∈ P := hclose P Q hP hQ hPQ (fun y hy ↦ by
    rcases huv hy with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩) inter_subset_left (by
      obtain ⟨y, hy, hyu⟩ := hPne
      exact ⟨y, hy, hyu⟩)
  have hQx : ∃ᶠ y in 𝓝 x, y ∈ Q := hclose Q P hQ hP hPQ.symm (fun y hy ↦ by
    rcases huv hy with h | h
    · exact Or.inr ⟨hy, h⟩
    · exact Or.inl ⟨hy, h⟩) inter_subset_left (by
      obtain ⟨y, hy, hyv⟩ := hQne
      exact ⟨y, hy, hyv⟩)
  -- the analytic functions of the coordinates
  choose cl hcl using fun i ↦ hq (D.c i)
  obtain ⟨Θ, hΘ⟩ := hq D.θ
  let ρ : (Fin m → ℂ) → (Fin D.d → ℂ) := fun X i ↦ MvPolynomial.eval X (cl i)
  have hρ : ∀ y : Points ℂ A, ρ (Points.coords q y) = D.π y := fun y ↦ funext fun i ↦ by
    rw [D.π_apply, ← hcl i, Points.apply_eq_eval]
  have hθ : ∀ y : Points ℂ A, MvPolynomial.eval (Points.coords q y) Θ = y D.θ := fun y ↦ by
    rw [← hΘ, Points.apply_eq_eval]
  have hρan : AnalyticAt ℂ ρ (Points.coords q x) :=
    AnalyticAt.pi fun i ↦ AnalyticGeometry.analyticAt_eval_mvPolynomial (cl i) _
  have hΘan : AnalyticAt ℂ (fun X ↦ MvPolynomial.eval X Θ) (Points.coords q x) :=
    AnalyticGeometry.analyticAt_eval_mvPolynomial Θ _
  have hpan : ∀ p : MvPolynomial (Fin D.d) ℂ,
      AnalyticAt ℂ (fun X ↦ MvPolynomial.eval (ρ X) p) (Points.coords q x) := fun p ↦
    (AnalyticGeometry.analyticAt_eval_mvPolynomial p (ρ (Points.coords q x))).comp hρan
  have hsan : ∀ k, AnalyticAt ℂ (fun X ↦ D.sheetSum P k (ρ X)) (Points.coords q x) := fun k ↦ by
    have h₁ : AnalyticAt ℂ (D.sheetSum P k) (ρ (Points.coords q x)) := by
      rw [hρ]
      exact D.analyticAt_sheetSum hP hP' k (mem_ball_self hr)
    exact h₁.comp hρan
  let L : (Fin m → ℂ) → ℂ := fun X ↦ D.indicator P (ρ X) (MvPolynomial.eval X Θ)
  let M₀ : (Fin m → ℂ) → ℂ := fun X ↦ MvPolynomial.eval (ρ X) D.h ^ 2 *
    ∑ i ∈ Finset.range D.n, MvPolynomial.eval (ρ X) (D.a i) *
      (i * MvPolynomial.eval X Θ ^ (i - 1))
  have hL : AnalyticAt ℂ L (Points.coords q x) := by
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ (hpan (D.a i)).mul ?_
    exact Finset.analyticAt_fun_sum _ fun k _ ↦ (hΘan.pow k).mul (hsan _)
  have hM₀ : AnalyticAt ℂ M₀ (Points.coords q x) := by
    refine ((hpan D.h).pow 2).mul (Finset.analyticAt_fun_sum _ fun i _ ↦ (hpan (D.a i)).mul ?_)
    exact analyticAt_const.mul (hΘan.pow _)
  have hLy : ∀ y : Points ℂ A, L (Points.coords q y) =
      if y ∈ P then M₀ (Points.coords q y) else 0 := fun y ↦ by
    simp only [L, M₀, hρ, hθ]
    exact D.indicator_apply P y
  have hM₀y : ∀ y ∈ D.π ⁻¹' W, M₀ (Points.coords q y) ≠ 0 := fun y hy ↦ by
    simp only [M₀, hρ, hθ]
    exact mul_ne_zero (pow_ne_zero 2 hy) (D.simple y hy)
  have hprod : ∀ᶠ y in 𝓝 x, L (Points.coords q y) *
      (L (Points.coords q y) - M₀ (Points.coords q y)) = 0 := Eventually.of_forall fun y ↦ by
    rw [hLy]
    split_ifs
    · rw [sub_self, mul_zero]
    · rw [zero_mul]
  rcases hqG x L (fun X ↦ L X - M₀ X) hL (hL.sub hM₀) hprod with h | h
  · obtain ⟨y, hyP, hy⟩ := (hPx.and_eventually h).exists
    rw [hLy, ite_eq_left hyP] at hy
    exact hM₀y y hyP.1.2 hy
  · obtain ⟨y, hyQ, hy⟩ := (hQx.and_eventually h).exists
    have hyP : y ∉ P := fun hyP ↦ Set.disjoint_left.mp hPQ hyP hyQ
    rw [hLy, ite_eq_right hyP, zero_sub, neg_eq_zero] at hy
    exact hM₀y y hyQ.1.2 hy

end SGA.SGA1.ExposeXII
