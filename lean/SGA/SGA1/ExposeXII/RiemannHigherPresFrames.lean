/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherPresCovering
import SGA.SGA1.ExposeXII.RiemannHigherPointedChart

/-!
# A presentation that is right on every fibre is right after a finite covering of the base

Let `D` be a presentation datum over `R` which presents the covering `E` at every point of `R`, and suppose
`R(ℂ)` is strongly locally contractible.

* `PresData.exists_frames`: there is a finite covering `M → R(ℂ)`, surjective, over which the root space of
  `P` and the inverse image of `E` become isomorphic (`exists_frame_iso_polyComplement`).
* `PresData.exists_bijective_of_lift`: if `R → S` is a map of algebras and `S(ℂ) → R(ℂ)` factors through `M`,
  then the root space of `P` and the inverse image of `E` are homeomorphic over `S(ℂ)`.

This is step 1 (g) of the induction for XII.5.1 in higher dimension
(`SGA.SGA1.ExposeXII.RiemannHigher`).
-/
noncomputable section

open Polynomial Topology Set CategoryTheory TopCat.FiniteCovering

namespace SGA.SGA1.ExposeXII.RiemannHigher

/-- A value of `x` larger than all the roots of a monic polynomial. -/
def bigValue (n : ℕ) (p : ℂ[X]) : ℝ := 1 + ∑ l ∈ Finset.range n, ‖p.coeff l‖

lemma eval_bigValue_ne_zero {p : ℂ[X]} (hp : p.Monic) {n : ℕ} (hn : p.natDegree = n) :
    p.eval (bigValue n p : ℂ) ≠ 0 := by
  intro h0
  set x : ℝ := bigValue n p with hx
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [hp.natDegree_eq_zero.mp hn, eval_one] at h0
    exact one_ne_zero h0
  rw [hp.as_sum, hn, eval_add, eval_pow, eval_X, eval_finsetSum] at h0
  have h1 : ((x : ℂ)) ^ n = -∑ l ∈ Finset.range n, p.coeff l * (x : ℂ) ^ l := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [eval_mul, eval_C, eval_pow, eval_X] using h0
  have h2 : x ^ n ≤ ∑ l ∈ Finset.range n, ‖p.coeff l‖ * x ^ (n - 1) := by
    calc x ^ n = ‖(x : ℂ) ^ n‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hx1)]
      _ = ‖∑ l ∈ Finset.range n, p.coeff l * (x : ℂ) ^ l‖ := by rw [h1, norm_neg]
      _ ≤ ∑ l ∈ Finset.range n, ‖p.coeff l * (x : ℂ) ^ l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range n, ‖p.coeff l‖ * x ^ (n - 1) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hx1)]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 ?_) (norm_nonneg _)
          have := Finset.mem_range.mp hl
          omega
  rw [← Finset.sum_mul] at h2
  have h3 : ∑ l ∈ Finset.range n, ‖p.coeff l‖ = x - 1 := by rw [hx, bigValue]; ring
  rw [h3] at h2
  have h4 : 0 < x ^ (n - 1) := pow_pos (zero_lt_one.trans_le hx1) _
  have h5 : x ^ n = x * x ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  nlinarith

namespace PresData

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : A[X]} {R : Type} [CommRing R] [Algebra ℂ R]
  [Algebra A R] [IsScalarTower ℂ A R] (D : PresData r R)
  (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r))))

omit [Algebra ℂ A] [IsScalarTower ℂ A R] in
/-- The fibres of the root space of `P` have `deg P` points. -/
lemma card_rootProj_fibre (c : D.Base) :
    Nat.card (rootProj D.rootPoly ⁻¹' {c}) = D.P.natDegree := by
  classical
  let e : (rootProj D.rootPoly ⁻¹' {c} : Set (RootSpace D.rootPoly)) ≃ (D.rootPoly c).rootSet ℂ :=
    { toFun y := ⟨y.1.1.2, by
        have h₁ : y.1.1.1 = c := y.2
        have h₂ := y.1.2
        rw [mem_rootSet, aeval_def, Algebra.algebraMap_self, eval₂_id]
        refine ⟨(D.monic_rootPoly c).ne_zero, ?_⟩
        exact (congrArg (fun c' : D.Base ↦ (D.rootPoly c').eval y.1.1.2) h₁).symm.trans h₂⟩
      invFun y := ⟨⟨(c, y.1), by
        have := (mem_rootSet.mp y.2).2
        rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this⟩, rfl⟩
      left_inv y := Subtype.ext (Subtype.ext (Prod.ext (y.2 : y.1.1.1 = c).symm rfl))
      right_inv y := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (D.separable_rootPoly c) (IsAlgClosed.splits _), D.natDegree_rootPoly]

/-- **Step 1 (g)**: over a finite covering `M` of the base, the root space of `P` and the inverse image of
`E` become isomorphic, if the datum presents `E` at every point. -/
theorem exists_frames [StronglyLocallyContractibleSpace (Points ℂ R)]
    (hD : ∀ z : Points ℂ R, FibreMatch r E (Points.proj A R z) (D.G.map z.toRingHom)
      (D.P.map (mapRingHom z.toRingHom))) :
    ∃ M : TopCat.FiniteCovering (TopCat.of (Points ℂ R)), Function.Surjective M.obj.hom ∧
      ∃ Φ : {q : M.obj.left × RootSpace D.rootPoly //
          M.obj.hom q.1 = (rootProj D.rootPoly q.2).1.1} →
        {q : M.obj.left × D.PullSpace E // M.obj.hom q.1 = q.2.fst.1.1},
        Continuous Φ ∧ Function.Bijective Φ ∧
          ∀ q, (Φ q).1.1 = q.1.1 ∧ (Φ q).1.2.fst = rootProj D.rootPoly q.1.2 := by
  have hcoeff : ∀ i, Continuous fun z : Points ℂ R ↦ (D.G.map z.toRingHom).coeff i := fun i ↦ by
    simpa [coeff_map] using Points.continuous_apply (D.G.coeff i)
  have hfin₂ : ∀ x : D.Base,
      ((Function.Pullback.fst : D.PullSpace E → D.Base) ⁻¹' {x}).Finite := fun x ↦ by
    refine Set.Finite.of_finite_image (f := fun e : D.PullSpace E ↦ e.1.2)
      ((E.property.2 (D.basePoint x)).subset ?_) ?_
    · rintro _ ⟨e, he, rfl⟩
      have h₁ : D.basePoint e.1.1 = E.obj.hom e.1.2 := e.2
      have h₂ : e.1.1 = x := he
      exact h₁.symm.trans (congrArg D.basePoint h₂)
    · intro e he e' he' h
      exact Subtype.ext (Prod.ext (he.trans he'.symm) h)
  obtain ⟨M, _, pM, hM, hMfin, hMsurj, Φ, hΦ, hΦb, hΦq⟩ :=
    exists_frame_iso_polyComplement (B := Points ℂ R) (G := fun z ↦ D.G.map z.toRingHom)
      (r := D.G.natDegree) (fun _ ↦ D.monic_G.map _) (fun _ ↦ D.monic_G.natDegree_map _) hcoeff
      D.separable_G_map
      (t₀ := fun z ↦ (bigValue D.G.natDegree (D.G.map z.toRingHom) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_const.add
        (continuous_finsetSum _ fun l _ ↦ (hcoeff l).norm)))
      (fun z ↦ eval_bigValue_ne_zero (D.monic_G.map _) (D.monic_G.natDegree_map _))
      D.isCoveringMap_rootProj (D.isCoveringMap_pullSpace E) D.finite_rootProj_preimage hfin₂
      (fun z ↦ (D.fibreIso_iff E z).mpr (hD z)) D.P.natDegree (fun z ↦ D.card_rootProj_fibre _)
  exact ⟨⟨Over.mk (TopCat.ofHom ⟨pM, hM.continuous⟩), hM, hMfin⟩, hMsurj, Φ, hΦ, hΦb, hΦq⟩

variable {S : Type} [CommRing S] [Algebra ℂ S] [Algebra A S] [IsScalarTower ℂ A S] [Algebra R S]
  [IsScalarTower A R S] [IsScalarTower ℂ R S]

/-- **Step 1 (g), continued**: if `S(ℂ) → R(ℂ)` factors through `M`, the root space of `P` and the inverse
image of `E` are homeomorphic over `S(ℂ)`. -/
theorem exists_bijective_of_lift (M : TopCat.FiniteCovering (TopCat.of (Points ℂ R)))
    (Φ : {q : M.obj.left × RootSpace D.rootPoly //
          M.obj.hom q.1 = (rootProj D.rootPoly q.2).1.1} →
        {q : M.obj.left × D.PullSpace E // M.obj.hom q.1 = q.2.fst.1.1})
    (hΦ : Continuous Φ) (hΦb : Function.Bijective Φ)
    (hΦq : ∀ q, (Φ q).1.1 = q.1.1 ∧ (Φ q).1.2.fst = rootProj D.rootPoly q.1.2)
    (σ : Points ℂ S → M.obj.left) (hσ : Continuous σ)
    (hσM : ∀ s, M.obj.hom (σ s) = Points.proj R S s) :
    ∃ Θ : RootSpace (D.map (IsScalarTower.toAlgHom A R S)).rootPoly →
        (D.map (IsScalarTower.toAlgHom A R S)).PullSpace E,
      Continuous Θ ∧ Function.Bijective Θ ∧
        ∀ y, (Θ y).fst = rootProj (D.map (IsScalarTower.toAlgHom A R S)).rootPoly y := by
  set D' := D.map (IsScalarTower.toAlgHom A R S) with hD'
  have hG : ∀ s : Points ℂ S, D'.G.map s.toRingHom = D.G.map (Points.proj R S s).toRingHom :=
    fun s ↦ by
      rw [hD']
      change (D.G.map _).map _ = _
      rw [Polynomial.map_map]
      rfl
  have hP : ∀ s : Points ℂ S, D'.P.map (mapRingHom s.toRingHom) =
      D.P.map (mapRingHom (Points.proj R S s).toRingHom) := fun s ↦ by
    rw [hD']
    change (D.P.map _).map _ = _
    rw [Polynomial.map_map, mapRingHom_comp]
    rfl
  -- the map on bases
  let β : D'.Base → D.Base := fun c ↦ ⟨(Points.proj R S c.1.1, c.1.2), by
    have h := c.2
    change (D'.G.map c.1.1.toRingHom).eval c.1.2 ≠ 0 at h
    rw [hG] at h
    exact h⟩
  have hβ : Continuous β := Continuous.subtype_mk
    (((Points.continuous_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  have hβr : ∀ c, D'.rootPoly c = D.rootPoly (β c) := fun c ↦ by
    change fibrePoly _ _ = fibrePoly _ _
    rw [hP]
  have hβb : ∀ c, D'.basePoint c = D.basePoint (β c) := fun c ↦ by
    refine (polyAwayHomeomorph r).injective ?_
    rw [polyAwayHomeomorph_basePoint, polyAwayHomeomorph_basePoint]
    refine Subtype.ext (Prod.ext (Points.ext fun a ↦ ?_) rfl)
    change c.1.1 (algebraMap A S a) = c.1.1 (algebraMap R S (algebraMap A R a))
    rw [← IsScalarTower.algebraMap_apply]
  -- a point of the root space over `S`, as a point of the source of `Φ`
  let q₁ : RootSpace D'.rootPoly → {q : M.obj.left × RootSpace D.rootPoly //
      M.obj.hom q.1 = (rootProj D.rootPoly q.2).1.1} := fun y ↦
    ⟨(σ y.1.1.1.1, ⟨(β y.1.1, y.1.2), by
      have := y.2
      rw [hβr] at this
      exact this⟩), hσM _⟩
  have hq₁ : Continuous q₁ := by
    refine Continuous.subtype_mk (Continuous.prodMk (hσ.comp ?_)
      (Continuous.subtype_mk (Continuous.prodMk (hβ.comp ?_) ?_) _)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
  have hbase : ∀ y, (Φ (q₁ y)).1.2.1.1 = β y.1.1 := fun y ↦ (hΦq (q₁ y)).2
  let Θ : RootSpace D'.rootPoly → D'.PullSpace E := fun y ↦
    ⟨(y.1.1, (Φ (q₁ y)).1.2.1.2), by
      rw [hβb, ← hbase]
      exact (Φ (q₁ y)).1.2.2⟩
  refine ⟨Θ, ?_, ⟨?_, ?_⟩, fun y ↦ rfl⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    exact continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp (hΦ.comp hq₁))))
  · intro y y' h
    have h₁ : y.1.1 = y'.1.1 := congrArg (fun z : D'.PullSpace E ↦ z.1.1) h
    have h₂ : (Φ (q₁ y)).1.2.1.2 = (Φ (q₁ y')).1.2.1.2 :=
      congrArg (fun z : D'.PullSpace E ↦ z.1.2) h
    have h₃ : Φ (q₁ y) = Φ (q₁ y') := by
      refine Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ h₂)))
      · rw [(hΦq _).1, (hΦq _).1]
        exact congrArg (fun c : D'.Base ↦ σ c.1.1) h₁
      · rw [hbase, hbase, h₁]
    have h₄ : q₁ y = q₁ y' := hΦb.1 h₃
    exact Subtype.ext (Prod.ext h₁ (congrArg (fun q : {q : M.obj.left × RootSpace D.rootPoly //
      M.obj.hom q.1 = (rootProj D.rootPoly q.2).1.1} ↦ q.1.2.1.2) h₄))
  · rintro ⟨⟨c, e⟩, hce⟩
    have hce' : D'.basePoint c = E.obj.hom e := hce
    let w : {q : M.obj.left × D.PullSpace E // M.obj.hom q.1 = q.2.fst.1.1} :=
      ⟨(σ c.1.1, ⟨(β c, e), by rw [← hβb]; exact hce'⟩), hσM _⟩
    obtain ⟨⟨⟨m, ρ⟩, hmρ⟩, hw⟩ := hΦb.2 w
    have hm : m = σ c.1.1 := by
      have := (hΦq ⟨(m, ρ), hmρ⟩).1
      rw [hw] at this
      exact this.symm
    have hρ : ρ.1.1 = β c := by
      have := (hΦq ⟨(m, ρ), hmρ⟩).2
      rw [hw] at this
      exact this.symm
    let y : RootSpace D'.rootPoly := ⟨(c, ρ.1.2), by
      rw [hβr, ← hρ]
      exact ρ.2⟩
    have hy : q₁ y = ⟨(m, ρ), hmρ⟩ :=
      Subtype.ext (Prod.ext hm.symm (Subtype.ext (Prod.ext hρ.symm rfl)))
    refine ⟨y, Subtype.ext (Prod.ext rfl ?_)⟩
    change (Φ (q₁ y)).1.2.1.2 = e
    rw [hy, hw]

end PresData

end SGA.SGA1.ExposeXII.RiemannHigher
