/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.Etale
import SGA.SGA1.ExposeXII.FiniteLimits
import SGA.SGA1.ExposeXII.RiemannHigherRootSpace
import SGA.Foundations.CommAlg.LineChart
import SGA.SGA4.ExposeXI.CurveFibration

/-!
# Good coordinates near a point of a smooth variety

Let `C` be étale over `ℂ[x₁, …, x_{m+1}]` and `z` a point of `C`. Then a Zariski neighbourhood `B` of `z` is a finite
étale covering of `{(a, x) | r_a(x) ≠ 0}` over an open subset `A` of `𝔸ᵐ`, with `r` a family of polynomials without
multiple roots (`exists_goodCoordinates`). Hence `B(ℂ) → A(ℂ)` is a curve fibration.

This plays the part of SGA 4 XI 3.3 (good neighbourhoods) in the proof of XI 4.5. The fibres are coverings of `ℂ`
minus finitely many points, so no compactification is needed.

Proof: near `z`, `C` is an open part of a hypersurface `F = 0`. Project along a general line through the point. The
part of the hypersurface over the complement of the discriminant is finite étale over this complement. Then project
the complement of the discriminant along a second general line.
-/

open CategoryTheory Topology Set TopologicalSpace
open SGA.SGA1.ExposeXII SGA.SGA1.ExposeXII.RiemannHigher
open MvPolynomial (eval pderiv rename C X aeval)

namespace SGA.SGA4.ExposeXI

section Coordinates

variable {N : ℕ} {C₁ : Type} [CommRing C₁] [Algebra ℂ C₁] [Algebra (MvPolynomial (Fin N) ℂ) C₁]
  [IsScalarTower ℂ (MvPolynomial (Fin N) ℂ) C₁]
  (P : StandardEtalePresentation (MvPolynomial (Fin N) ℂ) C₁)

/-- The coordinates on a standard étale algebra over a polynomial ring. -/
noncomputable def coordHom : MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] C₁ :=
  aeval (Fin.cons P.x fun k => algebraMap (MvPolynomial (Fin N) ℂ) C₁ (X k))

/-- The coordinates of a point. -/
noncomputable def coord (ψ : Points ℂ C₁) : Fin (N + 1) → ℂ := fun i => ψ (coordHom P (X i))

omit [IsScalarTower ℂ (MvPolynomial (Fin N) ℂ) C₁] in
theorem apply_coordHom (ψ : Points ℂ C₁) (Q : MvPolynomial (Fin (N + 1)) ℂ) :
    ψ (coordHom P Q) = eval (coord P ψ) Q := by
  have h : (ψ.toAlgHom.comp (coordHom P)) = aeval (coord P ψ) := by
    ext i
    simp [coord]
  have h' := DFunLike.congr_fun h Q
  rw [MvPolynomial.aeval_eq_eval] at h'
  exact h'

/-- A polynomial in one variable over a polynomial ring, as a polynomial in one more variable. -/
noncomputable def ofPoly (f : Polynomial (MvPolynomial (Fin N) ℂ)) : MvPolynomial (Fin (N + 1)) ℂ :=
  f.eval₂ (rename Fin.succ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] _).toRingHom (X 0)

theorem eval_ofPoly (y : Fin (N + 1) → ℂ) (f : Polynomial (MvPolynomial (Fin N) ℂ)) :
    eval y (ofPoly f) = (f.map (eval fun k => y k.succ)).eval (y 0) := by
  rw [ofPoly, Polynomial.hom_eval₂, Polynomial.eval_map]
  congr 1
  · ext k
    · simp
    · simp
  · simp

theorem pderiv_ofPoly (f : Polynomial (MvPolynomial (Fin N) ℂ)) :
    pderiv 0 (ofPoly f) = ofPoly (Polynomial.derivative f) := by
  have h0 : ∀ a : MvPolynomial (Fin N) ℂ, pderiv 0 (rename Fin.succ a : MvPolynomial (Fin (N + 1)) ℂ) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a k ha => simp [ha, MvPolynomial.pderiv_X, Fin.succ_ne_zero]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [ofPoly, Polynomial.eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n a =>
    have h1 : ofPoly (Polynomial.monomial n a) = rename Fin.succ a * X 0 ^ n := by
      simp [ofPoly, Polynomial.eval₂_monomial]
    rw [h1, MvPolynomial.pderiv_mul, h0, Polynomial.derivative_monomial]
    have h2 : ofPoly (Polynomial.monomial (n - 1) (a * (n : MvPolynomial (Fin N) ℂ))) =
        rename Fin.succ a * (n : MvPolynomial (Fin (N + 1)) ℂ) * X 0 ^ (n - 1) := by
      simp [ofPoly, Polynomial.eval₂_monomial]
    rw [h2, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    ring

omit [IsScalarTower ℂ (MvPolynomial (Fin N) ℂ) C₁] in
theorem coord_zero (ψ : Points ℂ C₁) : coord P ψ 0 = ψ P.x := by
  simp [coord, coordHom]

omit [IsScalarTower ℂ (MvPolynomial (Fin N) ℂ) C₁] in
theorem coord_succ (ψ : Points ℂ C₁) (k : Fin N) :
    coord P ψ k.succ = ψ (algebraMap (MvPolynomial (Fin N) ℂ) C₁ (X k)) := by
  simp [coord, coordHom]

/-- The standard line chart `(w, t) ↦ (t, w)`. -/
noncomputable def stdChart (N : ℕ) : MvPolynomial.LineChart N :=
  ⟨0, 0, Pi.single 0 1, by simp⟩

theorem stdChart_pt (w : Fin N → ℂ) (t : ℂ) : (stdChart N).pt (w, t) = Fin.cons t w := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [stdChart, MvPolynomial.LineChart.pt]
  · simp [stdChart, MvPolynomial.LineChart.pt]

theorem coord_eq (ψ : Points ℂ C₁) : coord P ψ = (stdChart N).homeo
    (Points.homeomorphMvPolynomial (Fin N) (Points.standardEtaleCoords P ψ).1,
      (Points.standardEtaleCoords P ψ).2) := by
  rw [MvPolynomial.LineChart.homeo_apply, stdChart_pt]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact coord_zero P ψ
  · rw [coord_succ]
    rfl

theorem isEmbedding_coord : IsEmbedding (coord P) := by
  have h : coord P = (stdChart N).homeo ∘ (Prod.map (Points.homeomorphMvPolynomial (Fin N)) id) ∘
      Points.standardEtaleCoords P := funext fun ψ => coord_eq P ψ
  rw [h]
  exact (stdChart N).homeo.isEmbedding.comp
    (((Points.homeomorphMvPolynomial (Fin N)).isEmbedding.prodMap IsEmbedding.id).comp
      (Points.isEmbedding_standardEtaleCoords P))

theorem mem_range_coord (y : Fin (N + 1) → ℂ) :
    y ∈ range (coord P) ↔ eval y (ofPoly P.f) = 0 ∧ eval y (ofPoly P.g) ≠ 0 := by
  let w : Points ℂ (MvPolynomial (Fin N) ℂ) := (Points.homeomorphMvPolynomial (Fin N)).symm fun k => y k.succ
  have hw : Points.homeomorphMvPolynomial (Fin N) w = fun k => y k.succ := Homeomorph.apply_symm_apply _ _
  have hwe : w.toRingHom = eval fun k => y k.succ := by
    have h1 : w.toAlgHom = aeval fun k => y k.succ := by
      ext k
      rw [MvPolynomial.aeval_X]
      exact congrFun hw k
    have h2 := congrArg (fun f : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ => (f : MvPolynomial (Fin N) ℂ →+* ℂ)) h1
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact h2
  have hcons : Fin.cons (y 0) (fun k => y k.succ) = y := Fin.cons_self_tail y
  have hmem : y ∈ range (coord P) ↔ (w, y 0) ∈ range (Points.standardEtaleCoords (𝕜 := ℂ) P) := by
    constructor
    · rintro ⟨ψ, rfl⟩
      refine ⟨ψ, Prod.ext ?_ (coord_zero P ψ).symm⟩
      apply (Points.homeomorphMvPolynomial (Fin N)).injective
      rw [hw]
      funext k
      exact (coord_succ P ψ k).symm
    · rintro ⟨ψ, hψ⟩
      refine ⟨ψ, ?_⟩
      rw [coord_eq, hψ, MvPolynomial.LineChart.homeo_apply, stdChart_pt, hw, hcons]
  rw [hmem, Points.range_standardEtaleCoords, Points.standardEtaleLocus, mem_ofPred_eq, hwe,
    eval_ofPoly, eval_ofPoly]
  rfl

end Coordinates

/-- The choice of the polynomials: the irreducible factor of `F` through the point, and a squarefree polynomial for
the bad locus. -/
theorem exists_factors {n : ℕ} (F G : MvPolynomial (Fin (n + 1)) ℂ) (p : Fin (n + 1) → ℂ) (hF : eval p F = 0)
    (hG : eval p G ≠ 0) (hd : eval p (pderiv 0 F) ≠ 0) :
    ∃ F₀ F₁ H₀ : MvPolynomial (Fin (n + 1)) ℂ, F = F₀ * F₁ ∧ eval p F₀ = 0 ∧ eval p F₁ ≠ 0 ∧
      eval p H₀ ≠ 0 ∧ (∀ y, eval y H₀ ≠ 0 → eval y G ≠ 0 ∧ eval y F₁ ≠ 0) ∧ Squarefree (F₀ * H₀) ∧
      eval p (pderiv 0 (F₀ * H₀)) ≠ 0 := by
  classical
  let _ : NormalizationMonoid (MvPolynomial (Fin (n + 1)) ℂ) := Classical.arbitrary _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hd
  -- an irreducible factor through the point
  obtain ⟨F₀, hirr, ⟨F₁, hF₁⟩, hF₀⟩ : ∃ F₀, Irreducible F₀ ∧ F₀ ∣ F ∧ eval p F₀ = 0 := by
    obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF0
    have h1 : eval p s.prod * eval p (u : MvPolynomial (Fin (n + 1)) ℂ) = 0 := by rw [← map_mul, hu, hF]
    have h2 : eval p (u : MvPolynomial (Fin (n + 1)) ℂ) ≠ 0 := (u.isUnit.map (eval p)).ne_zero
    have h3 : eval p s.prod = 0 := (mul_eq_zero.1 h1).resolve_right h2
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at h3
    obtain ⟨F₀, hmem, h0⟩ := Multiset.mem_map.1 h3
    exact ⟨F₀, (hs F₀ hmem).irreducible, (Multiset.dvd_prod hmem).trans ⟨u, hu.symm⟩, h0⟩
  have hder : eval p (pderiv 0 F₀) * eval p F₁ ≠ 0 := by
    intro h
    apply hd
    rw [hF₁, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hF₀, zero_mul, add_zero, h]
  have hF₁p : eval p F₁ ≠ 0 := right_ne_zero_of_mul hder
  have hF₀d : eval p (pderiv 0 F₀) ≠ 0 := left_ne_zero_of_mul hder
  let H := G * F₁
  have hHp : eval p H ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hG hF₁p
  have hH0 : H ≠ 0 := by
    intro h
    apply hHp
    rw [h, map_zero]
  let H₀ := UniqueFactorizationMonoid.radical H
  have hH₀p : eval p H₀ ≠ 0 := (MvPolynomial.eval_radical_ne_zero_iff H hH0 p).2 hHp
  refine ⟨F₀, F₁, H₀, hF₁, hF₀, hF₁p, hH₀p, fun y hy => ?_, ?_, ?_⟩
  · have h1 := (MvPolynomial.eval_radical_ne_zero_iff H hH0 y).1 hy
    rw [map_mul] at h1
    exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
  · refine (squarefree_mul_iff.2 ⟨?_, hirr.squarefree, UniqueFactorizationMonoid.squarefree_radical⟩)
    refine (Irreducible.isRelPrime_iff_not_dvd hirr).2 ?_
    rintro ⟨k, hk⟩
    apply hH₀p
    rw [hk, map_mul, hF₀, zero_mul]
  · rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hF₀, zero_mul, add_zero]
    exact mul_ne_zero hF₀d hH₀p

/-! ### The projection to the base -/

section Projection

open MvPolynomial (LineChart)

/-- The polynomials and line charts used for good coordinates near a point. -/
structure GoodData (m : ℕ) where
  /-- The factor of the equation through the point. -/
  F₀ : MvPolynomial (Fin (m + 2)) ℂ
  /-- The other factor. -/
  F₁ : MvPolynomial (Fin (m + 2)) ℂ
  /-- A polynomial for the bad locus. -/
  H₀ : MvPolynomial (Fin (m + 2)) ℂ
  /-- The first projection. -/
  D₁ : LineChart (m + 1)
  regular₁ : D₁.IsRegular (F₀ * H₀)
  /-- The discriminant of the first projection. -/
  Δ : MvPolynomial (Fin (m + 1)) ℂ
  separable₁ : ∀ w, eval w Δ ≠ 0 → ((D₁.hom (F₀ * H₀)).map (eval w)).Separable
  /-- The discriminant without multiple factors. -/
  Δ₀ : MvPolynomial (Fin (m + 1)) ℂ
  zero_iff : ∀ w, eval w Δ₀ ≠ 0 ↔ eval w Δ ≠ 0
  /-- The second projection. -/
  D₂ : LineChart m
  regular₂ : D₂.IsRegular Δ₀
  /-- The discriminant of the second projection. -/
  Δ' : MvPolynomial (Fin m) ℂ
  separable₂ : ∀ w, eval w Δ' ≠ 0 → ((D₂.hom Δ₀).map (eval w)).Separable

theorem exists_goodData {m : ℕ} (F G : MvPolynomial (Fin (m + 2)) ℂ) (p : Fin (m + 2) → ℂ)
    (hF : eval p F = 0) (hG : eval p G ≠ 0) (hd : eval p (pderiv 0 F) ≠ 0) :
    ∃ d : GoodData m, F = d.F₀ * d.F₁ ∧ d.D₁.p = p ∧ d.D₂.p = 0 ∧ eval p d.F₁ ≠ 0 ∧ eval 0 d.Δ ≠ 0 ∧
      eval 0 d.Δ' ≠ 0 ∧ ∀ y, eval y d.H₀ ≠ 0 → eval y G ≠ 0 ∧ eval y d.F₁ ≠ 0 := by
  classical
  let _ : NormalizationMonoid (MvPolynomial (Fin (m + 1)) ℂ) := Classical.arbitrary _
  obtain ⟨F₀, F₁, H₀, hF₀₁, -, hF₁, -, hH₀, hsq, hder⟩ := exists_factors F G p hF hG hd
  obtain ⟨D₁, hD₁, hreg₁, hsep₁⟩ := MvPolynomial.exists_lineChart (F₀ * H₀) hsq p (Or.inr ⟨0, hder⟩)
  obtain ⟨Δ, hΔ, hΔsep⟩ := hreg₁.exists_discriminant hsep₁
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  let Δ₀ := UniqueFactorizationMonoid.radical Δ
  have hΔ₀ : eval 0 Δ₀ ≠ 0 := (MvPolynomial.eval_radical_ne_zero_iff Δ hΔ0 0).2 hΔ
  obtain ⟨D₂, hD₂, hreg₂, hsep₂⟩ := MvPolynomial.exists_lineChart Δ₀
    UniqueFactorizationMonoid.squarefree_radical 0 (Or.inl hΔ₀)
  obtain ⟨Δ', hΔ', hΔ'sep⟩ := hreg₂.exists_discriminant hsep₂
  exact ⟨⟨F₀, F₁, H₀, D₁, hreg₁, Δ, hΔsep, Δ₀, MvPolynomial.eval_radical_ne_zero_iff Δ hΔ0, D₂, hreg₂, Δ',
    hΔ'sep⟩, hF₀₁, hD₁, hD₂, hF₁, hΔ, hΔ', hH₀⟩

namespace GoodData

variable {m : ℕ} (d : GoodData m)

/-- The first projection as polynomials. -/
noncomputable def polyW : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 2)) ℂ :=
  aeval d.D₁.coordW

/-- The composite of the projections as polynomials. -/
noncomputable def polyBase : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 2)) ℂ :=
  d.polyW.comp (aeval d.D₂.coordW)

/-- The first projection. -/
noncomputable def projW (y : Fin (m + 2) → ℂ) : Fin (m + 1) → ℂ := (d.D₁.homeo.symm y).1

/-- The composite of the projections. -/
noncomputable def projBase (y : Fin (m + 2) → ℂ) : Fin m → ℂ := (d.D₂.homeo.symm (d.projW y)).1

/-- The coordinate on the line of the second projection. -/
noncomputable def lineX (y : Fin (m + 2) → ℂ) : ℂ := (d.D₂.homeo.symm (d.projW y)).2

/-- The coordinate on the line of the first projection. -/
noncomputable def lineT (y : Fin (m + 2) → ℂ) : ℂ := (d.D₁.homeo.symm y).2

theorem eval_polyW (y : Fin (m + 2) → ℂ) (Q : MvPolynomial (Fin (m + 1)) ℂ) :
    eval y (d.polyW Q) = eval (d.projW y) Q := by
  have h : ((aeval y : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ).comp d.polyW) = aeval (d.projW y) := by
    ext k
    simp only [AlgHom.comp_apply, polyW, MvPolynomial.aeval_X, MvPolynomial.aeval_eq_eval]
    exact d.D₁.eval_coordW y k
  have h' := DFunLike.congr_fun h Q
  rw [MvPolynomial.aeval_eq_eval] at h'
  exact (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval y) (d.polyW Q)).symm.trans h'

theorem eval_polyBase (y : Fin (m + 2) → ℂ) (Q : MvPolynomial (Fin m) ℂ) :
    eval y (d.polyBase Q) = eval (d.projBase y) Q := by
  rw [polyBase, AlgHom.comp_apply, eval_polyW]
  have h : ((aeval (d.projW y) : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ).comp (aeval d.D₂.coordW)) =
      aeval (d.projBase y) := by
    ext k
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rw [MvPolynomial.aeval_eq_eval]
    exact d.D₂.eval_coordW (d.projW y) k
  have h' := DFunLike.congr_fun h Q
  rw [MvPolynomial.aeval_eq_eval (d.projBase y)] at h'
  exact (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval (d.projW y)) _).symm.trans h'

/-- The point with given coordinates. -/
noncomputable def point (w : Fin m → ℂ) (x t : ℂ) : Fin (m + 2) → ℂ := d.D₁.pt (d.D₂.pt (w, x), t)

theorem projW_point (w : Fin m → ℂ) (x t : ℂ) : d.projW (d.point w x t) = d.D₂.pt (w, x) := by
  rw [projW, point, ← LineChart.homeo_apply, Homeomorph.symm_apply_apply]

theorem projBase_point (w : Fin m → ℂ) (x t : ℂ) : d.projBase (d.point w x t) = w := by
  rw [projBase, projW_point, ← LineChart.homeo_apply, Homeomorph.symm_apply_apply]

theorem lineX_point (w : Fin m → ℂ) (x t : ℂ) : d.lineX (d.point w x t) = x := by
  rw [lineX, projW_point, ← LineChart.homeo_apply, Homeomorph.symm_apply_apply]

theorem lineT_point (w : Fin m → ℂ) (x t : ℂ) : d.lineT (d.point w x t) = t := by
  rw [lineT, point, ← LineChart.homeo_apply, Homeomorph.symm_apply_apply]

theorem point_proj (y : Fin (m + 2) → ℂ) : d.point (d.projBase y) (d.lineX y) (d.lineT y) = y := by
  rw [point, projBase, lineX, Prod.mk.eta, ← LineChart.homeo_apply, ← LineChart.homeo_apply,
    Homeomorph.apply_symm_apply, projW, lineT, Prod.mk.eta, Homeomorph.apply_symm_apply]

theorem pt_projBase (y : Fin (m + 2) → ℂ) : d.D₂.pt (d.projBase y, d.lineX y) = d.projW y := by
  rw [projBase, lineX, Prod.mk.eta, ← LineChart.homeo_apply, Homeomorph.apply_symm_apply]

/-- The regularity of the factor of the equation. -/
theorem regular₀ : d.D₁.IsRegular d.F₀ := d.regular₁.of_dvd ⟨d.H₀, rfl⟩

/-- The ring of the base. -/
abbrev BaseRing : Type := Localization.Away d.Δ'

instance : Algebra.FiniteType ℂ d.BaseRing :=
  have : Algebra.FiniteType (MvPolynomial (Fin m) ℂ) d.BaseRing := inferInstance
  Algebra.FiniteType.trans (R := ℂ) (S := MvPolynomial (Fin m) ℂ) inferInstance this

/-- The coordinates of a point of the base. -/
noncomputable def baseCoord (a : Points ℂ d.BaseRing) : Fin m → ℂ :=
  Points.homeomorphMvPolynomial (Fin m) (Points.proj (MvPolynomial (Fin m) ℂ) d.BaseRing a)

theorem isOpenEmbedding_baseCoord : IsOpenEmbedding d.baseCoord :=
  (Points.homeomorphMvPolynomial (Fin m)).isOpenEmbedding.comp
    (Points.isOpenEmbedding_map_of_isLocalizationAway (K := ℂ) (A := MvPolynomial (Fin m) ℂ)
      (B := d.BaseRing) d.Δ')

theorem apply_algebraMap (a : Points ℂ d.BaseRing) (Q : MvPolynomial (Fin m) ℂ) :
    a (algebraMap (MvPolynomial (Fin m) ℂ) d.BaseRing Q) = eval (d.baseCoord a) Q := by
  have h : (a.toAlgHom.comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) d.BaseRing)) =
      aeval (d.baseCoord a) := by
    ext k
    rw [MvPolynomial.aeval_X]
    rfl
  have h' := DFunLike.congr_fun h Q
  rw [MvPolynomial.aeval_eq_eval] at h'
  exact h'

theorem eval_Δ'_ne_zero (a : Points ℂ d.BaseRing) : eval (d.baseCoord a) d.Δ' ≠ 0 := by
  rw [← apply_algebraMap]
  exact ((IsLocalization.Away.algebraMap_isUnit d.Δ').map a).ne_zero

/-- The family of polynomials over the base whose roots are removed from the line. -/
noncomputable def lineFamily (a : Points ℂ d.BaseRing) : Polynomial ℂ := d.regular₂.family (d.baseCoord a)

/-- The family of polynomials over the punctured lines whose roots are the points of the covering. -/
noncomputable def rootFamily (x : PolyComplement d.lineFamily) : Polynomial ℂ :=
  d.regular₀.family (d.D₂.pt (d.baseCoord x.1.1, x.1.2))

theorem eval_Δ_ne_zero (x : PolyComplement d.lineFamily) :
    eval (d.D₂.pt (d.baseCoord x.1.1, x.1.2)) d.Δ ≠ 0 := by
  rw [← d.zero_iff]
  intro h
  exact x.2 ((d.regular₂.eval_family_eq_zero _ _).2 h)

theorem separable_rootFamily (x : PolyComplement d.lineFamily) : (d.rootFamily x).Separable := by
  refine d.regular₀.separable_family _ ?_
  have h := d.separable₁ _ (d.eval_Δ_ne_zero x)
  rw [map_mul, Polynomial.map_mul] at h
  exact h.of_mul_left

theorem continuous_point : Continuous fun z : RootSpace d.rootFamily =>
    d.point (d.baseCoord z.1.1.1.1) z.1.1.1.2 z.1.2 := by
  have h1 : Continuous fun z : RootSpace d.rootFamily => d.baseCoord z.1.1.1.1 :=
    d.isOpenEmbedding_baseCoord.continuous.comp (by fun_prop)
  have h2 : Continuous fun z : RootSpace d.rootFamily =>
      d.D₂.homeo (d.baseCoord z.1.1.1.1, z.1.1.1.2) :=
    d.D₂.homeo.continuous.comp (h1.prodMk (by fun_prop))
  exact d.D₁.homeo.continuous.comp (h2.prodMk (by fun_prop))

/-- On the covering, the bad polynomial does not vanish. -/
theorem eval_H₀_ne_zero (z : RootSpace d.rootFamily) :
    eval (d.point (d.baseCoord z.1.1.1.1) z.1.1.1.2 z.1.2) d.H₀ ≠ 0 := by
  intro h0
  have hsep := d.separable₁ _ (d.eval_Δ_ne_zero z.1.1)
  rw [map_mul, Polynomial.map_mul] at hsep
  have hco := hsep.isCoprime
  have h1 : ((d.D₁.hom d.F₀).map (eval (d.D₂.pt (d.baseCoord z.1.1.1.1, z.1.1.1.2)))).eval z.1.2 = 0 := by
    rw [LineChart.eval_map_hom]
    exact (d.regular₀.eval_family_eq_zero _ _).1 z.2
  have h2 : ((d.D₁.hom d.H₀).map (eval (d.D₂.pt (d.baseCoord z.1.1.1.1, z.1.1.1.2)))).eval z.1.2 = 0 := by
    rw [LineChart.eval_map_hom]
    exact h0
  obtain ⟨a, b, hab⟩ := hco
  have h3 := congrArg (Polynomial.eval z.1.2) hab
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, h1, h2, mul_zero, mul_zero, add_zero,
    Polynomial.eval_one] at h3
  exact zero_ne_one h3

/-! ### The neighbourhood -/

section Neighbourhood

variable {C₁ : Type} [CommRing C₁] [Algebra ℂ C₁] [Algebra (MvPolynomial (Fin (m + 1)) ℂ) C₁]
  [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C₁]
  (P : StandardEtalePresentation (MvPolynomial (Fin (m + 1)) ℂ) C₁)

/-- The function whose complement of zeros is the neighbourhood. -/
noncomputable def cut : C₁ := coordHom P (d.F₁ * d.polyW d.Δ * d.polyBase d.Δ')

/-- The ring of the neighbourhood. -/
abbrev NbhdRing : Type := Localization.Away (d.cut P)

omit [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C₁] in
theorem apply_cut (ψ : Points ℂ C₁) : ψ (d.cut P) =
    eval (coord P ψ) d.F₁ * eval (d.projW (coord P ψ)) d.Δ * eval (d.projBase (coord P ψ)) d.Δ' := by
  rw [cut, apply_coordHom, map_mul, map_mul, eval_polyW, eval_polyBase]

/-- The map from the ring of the base to the ring of the neighbourhood. -/
noncomputable def baseHom : d.BaseRing →ₐ[ℂ] d.NbhdRing P :=
  IsLocalization.Away.liftAlgHom d.Δ'
    (f := ((IsScalarTower.toAlgHom ℂ C₁ (d.NbhdRing P)).comp (coordHom P)).comp d.polyBase) (by
      have h : IsUnit (algebraMap C₁ (d.NbhdRing P) (d.cut P)) := IsLocalization.Away.algebraMap_isUnit _
      have h2 : d.cut P = coordHom P (d.F₁ * d.polyW d.Δ) * coordHom P (d.polyBase d.Δ') := by
        rw [cut, map_mul]
      have h3 := congrArg (algebraMap C₁ (d.NbhdRing P)) h2
      rw [map_mul] at h3
      rw [h3] at h
      exact isUnit_of_mul_isUnit_right h)

/-- The point of `C₁` below a point of the neighbourhood. -/
noncomputable abbrev below (ψ : Points ℂ (d.NbhdRing P)) : Points ℂ C₁ := Points.proj C₁ (d.NbhdRing P) ψ

omit [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C₁] in
theorem baseCoord_map (ψ : Points ℂ (d.NbhdRing P)) :
    d.baseCoord (Points.map (d.baseHom P) ψ) = d.projBase (coord P (d.below P ψ)) := by
  funext k
  have h1 : d.baseCoord (Points.map (d.baseHom P) ψ) k =
      ψ (d.baseHom P (algebraMap (MvPolynomial (Fin m) ℂ) d.BaseRing (X k))) := rfl
  have h2 : d.baseHom P (algebraMap (MvPolynomial (Fin m) ℂ) d.BaseRing (X k)) =
      algebraMap C₁ (d.NbhdRing P) (coordHom P (d.polyBase (X k))) := by
    rw [baseHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have h3 : ψ (algebraMap C₁ (d.NbhdRing P) (coordHom P (d.polyBase (X k)))) =
      (d.below P ψ) (coordHom P (d.polyBase (X k))) := rfl
  rw [h1, h2, h3, apply_coordHom, eval_polyBase, MvPolynomial.eval_X]

omit [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C₁] in
theorem apply_cut_ne_zero (ψ : Points ℂ (d.NbhdRing P)) : (d.below P ψ) (d.cut P) ≠ 0 := by
  have h : IsUnit (algebraMap C₁ (d.NbhdRing P) (d.cut P)) := IsLocalization.Away.algebraMap_isUnit _
  exact (h.map ψ).ne_zero

omit [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C₁] in
theorem factors_ne_zero (ψ : Points ℂ (d.NbhdRing P)) :
    eval (coord P (d.below P ψ)) d.F₁ ≠ 0 ∧ eval (d.projW (coord P (d.below P ψ))) d.Δ ≠ 0 := by
  have h := d.apply_cut_ne_zero P ψ
  rw [apply_cut] at h
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul (left_ne_zero_of_mul h)⟩

variable (hF : ofPoly P.f = d.F₀ * d.F₁)
  (hH : ∀ y, eval y d.H₀ ≠ 0 → eval y (ofPoly P.g) ≠ 0 ∧ eval y d.F₁ ≠ 0)

/-- The map from the neighbourhood to the family of punctured lines. -/
noncomputable def toLines (ψ : Points ℂ (d.NbhdRing P)) : PolyComplement d.lineFamily :=
  ⟨(Points.map (d.baseHom P) ψ, d.lineX (coord P (d.below P ψ))), by
    have h := (d.factors_ne_zero P ψ).2
    rw [← d.zero_iff] at h
    intro h0
    apply h
    have h1 := (d.regular₂.eval_family_eq_zero _ _).1 h0
    rwa [baseCoord_map, pt_projBase] at h1⟩

include hF in
/-- The map from the neighbourhood to the space of roots. -/
noncomputable def toRoots (ψ : Points ℂ (d.NbhdRing P)) : RootSpace d.rootFamily :=
  ⟨(d.toLines P ψ, d.lineT (coord P (d.below P ψ))), by
    refine (d.regular₀.eval_family_eq_zero _ _).2 ?_
    have h1 : d.D₁.pt (d.D₂.pt (d.baseCoord (d.toLines P ψ).1.1, (d.toLines P ψ).1.2),
        d.lineT (coord P (d.below P ψ))) = coord P (d.below P ψ) := by
      change d.D₁.pt (d.D₂.pt (d.baseCoord (Points.map (d.baseHom P) ψ), d.lineX (coord P (d.below P ψ))),
        d.lineT (coord P (d.below P ψ))) = _
      rw [baseCoord_map]
      exact d.point_proj _
    rw [h1]
    have h2 := ((mem_range_coord P _).1 ⟨d.below P ψ, rfl⟩).1
    rw [hF, map_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right (d.factors_ne_zero P ψ).1⟩

theorem point_toRoots (ψ : Points ℂ (d.NbhdRing P)) :
    d.point (d.baseCoord (d.toRoots P hF ψ).1.1.1.1) (d.toRoots P hF ψ).1.1.1.2 (d.toRoots P hF ψ).1.2 =
      coord P (d.below P ψ) := by
  change d.point (d.baseCoord (Points.map (d.baseHom P) ψ)) (d.lineX (coord P (d.below P ψ)))
    (d.lineT (coord P (d.below P ψ))) = _
  rw [baseCoord_map]
  exact d.point_proj _

omit [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C₁] in
theorem isOpenEmbedding_below : IsOpenEmbedding (d.below P) :=
  Points.isOpenEmbedding_map_of_isLocalizationAway (K := ℂ) (A := C₁) (B := d.NbhdRing P) (d.cut P)

theorem continuous_toRoots : Continuous (d.toRoots P hF) := by
  have hc : Continuous fun ψ => coord P (d.below P ψ) :=
    (isEmbedding_coord P).continuous.comp (d.isOpenEmbedding_below P).continuous
  have hw : Continuous fun ψ => d.D₁.homeo.symm (coord P (d.below P ψ)) :=
    d.D₁.homeo.symm.continuous.comp hc
  have hx : Continuous fun ψ => d.D₂.homeo.symm (d.projW (coord P (d.below P ψ))) :=
    d.D₂.homeo.symm.continuous.comp (continuous_fst.comp hw)
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) ?_) _
  · exact Points.continuous_map _
  · exact continuous_snd.comp hx
  · exact continuous_snd.comp hw

theorem injective_point : Function.Injective fun z : RootSpace d.rootFamily =>
    d.point (d.baseCoord z.1.1.1.1) z.1.1.1.2 z.1.2 := by
  intro z z' h
  have h1 := congrArg d.projBase h
  have h2 := congrArg d.lineX h
  have h3 := congrArg d.lineT h
  simp only [projBase_point, lineX_point, lineT_point] at h1 h2 h3
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (d.isOpenEmbedding_baseCoord.injective h1) h2)) h3)

include hH in
theorem surjective_toRoots : Function.Surjective (d.toRoots P hF) := by
  intro z
  let y := d.point (d.baseCoord z.1.1.1.1) z.1.1.1.2 z.1.2
  obtain ⟨hG, hF₁⟩ := hH y (d.eval_H₀_ne_zero z)
  have hF₀ : eval y d.F₀ = 0 := (d.regular₀.eval_family_eq_zero _ _).1 z.2
  obtain ⟨ψ₁, hψ₁⟩ := (mem_range_coord P y).2 ⟨by rw [hF, map_mul, hF₀, zero_mul], hG⟩
  have hcut : ψ₁ (d.cut P) ≠ 0 := by
    rw [apply_cut, hψ₁, projW_point, projBase_point]
    exact mul_ne_zero (mul_ne_zero hF₁ (d.eval_Δ_ne_zero z.1.1)) (d.eval_Δ'_ne_zero z.1.1.1.1)
  have hmem : ψ₁ ∈ range (d.below P) := by
    have := Points.range_map_of_isLocalizationAway (K := ℂ) (A := C₁) (B := d.NbhdRing P) (d.cut P)
    change ψ₁ ∈ range (Points.map (K := ℂ) (IsScalarTower.toAlgHom ℂ C₁ (d.NbhdRing P)))
    rw [this]
    exact hcut
  obtain ⟨ψ, rfl⟩ := hmem
  refine ⟨ψ, d.injective_point ?_⟩
  dsimp only
  rw [point_toRoots, hψ₁]

/-- The neighbourhood is the space of roots. -/
noncomputable def homeoRoots : Points ℂ (d.NbhdRing P) ≃ₜ RootSpace d.rootFamily := by
  refine IsEmbedding.toHomeomorphOfSurjective (f := d.toRoots P hF) ?_ (d.surjective_toRoots P hF hH)
  refine IsEmbedding.of_comp (d.continuous_toRoots P hF) d.continuous_point ?_
  have h : (fun z : RootSpace d.rootFamily => d.point (d.baseCoord z.1.1.1.1) z.1.1.1.2 z.1.2) ∘
      d.toRoots P hF = coord P ∘ d.below P := funext fun ψ => d.point_toRoots P hF ψ
  rw [h]
  exact (isEmbedding_coord P).comp (d.isOpenEmbedding_below P).isEmbedding

theorem continuous_coeff_rootFamily (i : ℕ) : Continuous fun x => (d.rootFamily x).coeff i := by
  refine (d.regular₀.continuous_coeff i).comp ?_
  refine d.D₂.homeo.continuous.comp (Continuous.prodMk ?_ (by fun_prop))
  exact d.isOpenEmbedding_baseCoord.continuous.comp (by fun_prop)

include hF hH in
/-- The neighbourhood is a curve fibration over the base. -/
theorem isCurveFibration (M : AddCommGrpCat.{1}) [Finite M] : TopCat.SheafH.IsCurveFibration
    (upMap (Points.map (d.baseHom P)) (Points.continuous_map _)) M := by
  have hcov : IsCoveringMap (rootProj d.rootFamily) :=
    isCoveringMap_rootSpace (n := (d.D₁.hom d.F₀).natDegree) (fun c => d.regular₀.monic _)
      (fun c => d.regular₀.natDegree_family _) d.continuous_coeff_rootFamily d.separable_rootFamily
  have hq : IsCoveringMap (rootProj d.rootFamily ∘ d.homeoRoots P hF hH) := fun x =>
    ((hcov x).comp_homeomorph (d.homeoRoots P hF hH)).to_isEvenlyCovered_preimage
  have hfin : ∀ y, ((rootProj d.rootFamily ∘ d.homeoRoots P hF hH) ⁻¹' {y}).Finite := fun y => by
    rw [preimage_comp]
    exact (finite_rootProj_preimage (fun c => (d.regular₀.monic _).ne_zero) y).preimage
      (d.homeoRoots P hF hH).injective.injOn
  have hB : HasContractibleBasis (Points ℂ d.BaseRing) :=
    hasContractibleBasis_of_isLocalHomeomorph d.isOpenEmbedding_baseCoord.isLocalHomeomorph
  refine isCurveFibration_of_covering (r := (d.D₂.hom d.Δ₀).natDegree) hB (fun a => d.regular₂.monic _)
    (fun a => d.regular₂.natDegree_family _) ?_ (fun a => ?_) hq hfin _ _ (fun z => rfl) M
  · intro i
    exact (d.regular₂.continuous_coeff i).comp d.isOpenEmbedding_baseCoord.continuous
  · exact d.regular₂.separable_family _ (d.separable₂ _ (d.eval_Δ'_ne_zero a))

end Neighbourhood

end GoodData

end Projection

instance (m : ℕ) (d : GoodData m) : Algebra.Etale (MvPolynomial (Fin m) ℂ) d.BaseRing :=
  Algebra.Etale.of_isLocalizationAway d.Δ'

/-- Good coordinates near a point `z` of an étale algebra `C` over `ℂ[x₁, …, x_{m+1}]`: a localization of `C` around
`z` is a curve fibration over an open subset of `𝔸ᵐ`. -/
theorem exists_goodCoordinates {m : ℕ} {C : Type} [CommRing C] [Algebra ℂ C]
    [Algebra (MvPolynomial (Fin (m + 1)) ℂ) C] [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) C]
    [Algebra.Etale (MvPolynomial (Fin (m + 1)) ℂ) C] (z : Points ℂ C) :
    ∃ (d : GoodData m) (h₀ : C)
      (P : StandardEtalePresentation (MvPolynomial (Fin (m + 1)) ℂ) (Localization.Away h₀))
      (zB : Points ℂ (d.NbhdRing P)), Points.proj C (d.NbhdRing P) zB = z ∧
      ∀ (M : AddCommGrpCat.{1}) [Finite M], TopCat.SheafH.IsCurveFibration
        (upMap (Points.map (d.baseHom P)) (Points.continuous_map _)) M := by
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let Q := RingHom.ker z.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsEtaleAt R Q := by
    have h := (Algebra.etaleLocus_eq_univ_iff (R := R) (A := C)).mpr inferInstance
    have : (⟨Q, ‹_›⟩ : PrimeSpectrum C) ∈ Algebra.etaleLocus R C := h ▸ mem_univ _
    exact this
  obtain ⟨h₀, hh₀Q, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  let P : StandardEtalePresentation R (Localization.Away h₀) :=
    Classical.choice Algebra.IsStandardEtale.nonempty_standardEtalePresentation
  -- the point of the localization
  have hz : z ∈ range (Points.proj (K := ℂ) C (Localization.Away h₀)) := by
    have := Points.range_map_of_isLocalizationAway (K := ℂ) (A := C) (B := Localization.Away h₀) h₀
    change z ∈ range (Points.map (K := ℂ) (IsScalarTower.toAlgHom ℂ C (Localization.Away h₀)))
    rw [this]
    exact fun h => hh₀Q h
  obtain ⟨z₁, rfl⟩ := hz
  let p := coord P z₁
  obtain ⟨hFp, hGp⟩ := (mem_range_coord P p).1 ⟨z₁, rfl⟩
  have hdp : eval p (pderiv 0 (ofPoly P.f)) ≠ 0 := by
    rw [pderiv_ofPoly, eval_ofPoly]
    rw [eval_ofPoly] at hFp hGp
    obtain ⟨p₁, p₂, n, e⟩ := P.cond
    have h1 := congrArg (fun q => (q.map (eval fun k => p k.succ)).eval (p 0)) e
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, hFp, zero_mul, add_zero] at h1
    intro h2
    rw [h2, zero_mul] at h1
    exact pow_ne_zero n hGp h1.symm
  obtain ⟨d, hF, hD₁, hD₂, hF₁, hΔ, hΔ', hH⟩ := exists_goodData _ _ p hFp hGp hdp
  have hproj : d.projW p = 0 := by
    have h1 : d.D₁.homeo.symm p = 0 := by
      rw [Homeomorph.symm_apply_eq, MvPolynomial.LineChart.homeo_apply, MvPolynomial.LineChart.pt_zero, hD₁]
    rw [GoodData.projW, h1]
    rfl
  have hbase : d.projBase p = 0 := by
    have h1 : d.D₂.homeo.symm 0 = 0 := by
      rw [Homeomorph.symm_apply_eq, MvPolynomial.LineChart.homeo_apply, MvPolynomial.LineChart.pt_zero, hD₂]
    rw [GoodData.projBase, hproj, h1]
    rfl
  have hcut : z₁ (d.cut P) ≠ 0 := by
    rw [GoodData.apply_cut]
    change eval p d.F₁ * eval (d.projW p) d.Δ * eval (d.projBase p) d.Δ' ≠ 0
    rw [hproj, hbase]
    exact mul_ne_zero (mul_ne_zero hF₁ hΔ) hΔ'
  have hz₁ : z₁ ∈ range (d.below P) := by
    have := Points.range_map_of_isLocalizationAway (K := ℂ) (A := Localization.Away h₀) (B := d.NbhdRing P)
      (d.cut P)
    change z₁ ∈ range (Points.map (K := ℂ) (IsScalarTower.toAlgHom ℂ (Localization.Away h₀) (d.NbhdRing P)))
    rw [this]
    exact hcut
  obtain ⟨zB, rfl⟩ := hz₁
  exact ⟨d, h₀, P, zB, rfl, fun M _ => d.isCurveFibration P hF hH M⟩

end SGA.SGA4.ExposeXI
