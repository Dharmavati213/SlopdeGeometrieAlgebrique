/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapSpreading

/-!
# From germs over a point to sections near the point

Let `q : Y → X` be a closed map with a coherent direct image. An element of the product of the local rings over a point `x₀` comes from a section
near `x₀` (`exists_fiberGerm_eq`). If it is a root of a monic polynomial with coefficients in `𝒪_{X,x₀}`, then so is the section near `x₀`
(`exists_monic_lift`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{0}} {q : Y ⟶ X}

/-- An element of the product of the local rings over a point comes from a section near the point. -/
lemma exists_fiberGerm_eq {x₀ : X} (hcoh : IsDirectImageCoherentAt q x₀) {W : Opens X} (hx₀ : x₀ ∈ W)
    (u : ∀ y : q.base ⁻¹' {x₀}, Y.presheaf.stalk y.1) :
    ∃ (W' : Opens X) (_ : W' ≤ W) (hx : x₀ ∈ W') (F : Y.presheaf.obj (op ((Opens.map q.base).obj W'))), fiberGerm q hx F = u := by
  obtain ⟨W₁, hW₁, hx₁, ι, _, v, hv⟩ := hcoh.1.exists_le W hx₀
  obtain ⟨c, rfl⟩ := hv x₀ hx₁ u
  choose O hO hxO a ha using fun i ↦ X.presheaf.exists_le_germ_eq (c i) hx₁
  let W' : Opens X := W₁ ⊓ ⨅ i, O i
  have hx' : x₀ ∈ W' := ⟨hx₁, mem_iInf_opens hxO⟩
  have hW'O (i : ι) : W' ≤ O i := inf_le_right.trans (iInf_le O i)
  have hW'₁ : W' ≤ W₁ := inf_le_left
  refine ⟨W', hW'₁.trans hW₁, hx', ∑ i, (show Y.presheaf.obj (op ((Opens.map q.base).obj W')) from
    q.c.app (op W') (X.presheaf.map (homOfLE (hW'O i)).op (a i))) * Y.presheaf.map ((Opens.map q.base).map (homOfLE hW'₁)).op (v i), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, fiberGerm_map, ← fiberHom_germ]
  congr 2
  exact (X.presheaf.germ_res_apply (homOfLE (hW'O i)) x₀ hx' (a i)).trans (ha i)

/-- A root of a monic polynomial over the germs comes from a root of a monic polynomial over the sections near the point. -/
theorem exists_monic_lift (hq : IsClosedMap q.base) {x₀ : X} {W : Opens X} (hx₀ : x₀ ∈ W)
    {F : Y.presheaf.obj (op ((Opens.map q.base).obj W))} {P : (X.presheaf.obj (op W))[X]}
    (h0 : (P.map (X.presheaf.germ W x₀ hx₀).hom).eval₂ (fiberHom q x₀) (fiberGerm q hx₀ F) = 0) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : X) (hx : x ∈ W'),
      (P.map (X.presheaf.germ W x (h hx)).hom).eval₂ (fiberHom q x) (fiberGerm q (h hx) F) = 0 := by
  let E : Y.presheaf.obj (op ((Opens.map q.base).obj W)) := P.eval₂ (q.c.app (op W)).hom F
  have hE (x : X) (hx : x ∈ W) : fiberGerm q hx E = (P.map (X.presheaf.germ W x hx).hom).eval₂ (fiberHom q x) (fiberGerm q hx F) := by
    rw [hom_eval₂, eval₂_map]
    congr 1
    exact RingHom.ext fun s ↦ (fiberHom_germ q hx s).symm
  obtain ⟨O, g, hxO, hg⟩ := exists_map_eq_of_fiberGerm_eq hq hx₀ E 0 (by rw [hE, h0, map_zero])
  refine ⟨O, g.le, hxO, fun x hx ↦ ?_⟩
  have h1 := congrArg (fiberGerm q hx) hg
  rw [map_zero, map_zero] at h1
  rw [← hE]
  exact (fiberGerm_map q g.le hx E).symm.trans h1

/-- A monic polynomial over the germs comes from a monic polynomial over the sections near the point. -/
lemma exists_monic_map_germ {x₀ : X} {W : Opens X} (hx₀ : x₀ ∈ W) (p : (X.presheaf.stalk x₀)[X]) (hp : p.Monic) :
    ∃ (W' : Opens X) (_ : W' ≤ W) (hx : x₀ ∈ W') (P : (X.presheaf.obj (op W'))[X]), P.Monic ∧ P.natDegree = p.natDegree ∧
      P.map (X.presheaf.germ W' x₀ hx).hom = p := by
  choose O hO hxO a ha using fun i : Fin p.natDegree ↦ X.presheaf.exists_le_germ_eq (p.coeff i) hx₀
  let W' : Opens X := W ⊓ ⨅ i, O i
  have hx' : x₀ ∈ W' := ⟨hx₀, mem_iInf_opens hxO⟩
  have hW'O (i) : W' ≤ O i := inf_le_right.trans (iInf_le O i)
  let γ := (X.presheaf.germ W' x₀ hx').hom
  have hnt : Nontrivial (X.presheaf.obj (op W')) := γ.domain_nontrivial
  let b (i : Fin p.natDegree) : X.presheaf.obj (op W') := X.presheaf.map (homOfLE (hW'O i)).op (a i)
  have hb (i) : γ (b i) = p.coeff i := (X.presheaf.germ_res_apply (homOfLE (hW'O i)) x₀ hx' (a i)).trans (ha i)
  have hdeg : (∑ i : Fin p.natDegree, C (b i) * Polynomial.X ^ (i : ℕ)).degree < (p.natDegree : WithBot ℕ) :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ ↦
      (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2))
  refine ⟨W', inf_le_left, hx', Polynomial.X ^ p.natDegree + ∑ i, C (b i) * Polynomial.X ^ (i : ℕ), monic_X_pow_add hdeg, ?_, ?_⟩
  · refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg), degree_X_pow]
  · change (Polynomial.X ^ p.natDegree + ∑ i, C (b i) * Polynomial.X ^ (i : ℕ)).map γ = p
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hb]
    conv_rhs => rw [hp.as_sum, Finset.sum_range]

/-- **Everything comes from sections near the point**: an element `u` over `x₀`, a monic polynomial `p` over the germs with `p(u) = 0`, and a
germ `g`. The equation holds on the whole neighbourhood. -/
theorem exists_lift (hq : IsClosedMap q.base) {x₀ : X} (hcoh : IsDirectImageCoherentAt q x₀) {W : Opens X} (hx₀ : x₀ ∈ W)
    (u : ∀ y : q.base ⁻¹' {x₀}, Y.presheaf.stalk y.1) (p : (X.presheaf.stalk x₀)[X]) (hp : p.Monic) (hpu : p.eval₂ (fiberHom q x₀) u = 0)
    (g : X.presheaf.stalk x₀) :
    ∃ (W' : Opens X) (_ : W' ≤ W) (hx : x₀ ∈ W') (F : Y.presheaf.obj (op ((Opens.map q.base).obj W'))) (P : (X.presheaf.obj (op W'))[X])
      (Δ : X.presheaf.obj (op W')), P.Monic ∧ P.natDegree = p.natDegree ∧ P.map (X.presheaf.germ W' x₀ hx).hom = p ∧
      fiberGerm q hx F = u ∧ X.presheaf.germ W' x₀ hx Δ = g ∧
      ∀ (x : X) (hx : x ∈ W'), (P.map (X.presheaf.germ W' x hx).hom).eval₂ (fiberHom q x) (fiberGerm q hx F) = 0 := by
  obtain ⟨W₁, h₁, hx₁, P₁, hP₁, hPd, hPp⟩ := exists_monic_map_germ hx₀ p hp
  obtain ⟨W₂, h₂, hx₂, F₂, hF₂⟩ := exists_fiberGerm_eq hcoh hx₁ u
  obtain ⟨W₃, h₃, hx₃, Δ₃, hΔ₃⟩ := X.presheaf.exists_le_germ_eq g hx₂
  let r : X.presheaf.obj (op W₁) →+* X.presheaf.obj (op W₃) := (X.presheaf.map (homOfLE (h₃.trans h₂)).op).hom
  have hr (x : X) (hx : x ∈ W₃) : (X.presheaf.germ W₃ x hx).hom.comp r = (X.presheaf.germ W₁ x (h₂ (h₃ hx))).hom :=
    RingHom.ext fun s ↦ X.presheaf.germ_res_apply (homOfLE (h₃.trans h₂)) x hx s
  let F₃ : Y.presheaf.obj (op ((Opens.map q.base).obj W₃)) := Y.presheaf.map ((Opens.map q.base).map (homOfLE h₃)).op F₂
  have hF₃ : fiberGerm q hx₃ F₃ = u := (fiberGerm_map q h₃ hx₃ F₂).trans hF₂
  obtain ⟨W₄, h₄, hx₄, hroot⟩ := exists_monic_lift hq hx₃ (F := F₃) (P := P₁.map r) (by
    rw [Polynomial.map_map, hr, hPp, hF₃]
    exact hpu)
  let r' : X.presheaf.obj (op W₃) →+* X.presheaf.obj (op W₄) := (X.presheaf.map (homOfLE h₄).op).hom
  have hr' (x : X) (hx : x ∈ W₄) : (X.presheaf.germ W₄ x hx).hom.comp r' = (X.presheaf.germ W₃ x (h₄ hx)).hom :=
    RingHom.ext fun s ↦ X.presheaf.germ_res_apply (homOfLE h₄) x hx s
  have hnt : Nontrivial (X.presheaf.obj (op W₄)) := (X.presheaf.germ W₄ x₀ hx₄).hom.domain_nontrivial
  refine ⟨W₄, h₄.trans (h₃.trans (h₂.trans h₁)), hx₄, Y.presheaf.map ((Opens.map q.base).map (homOfLE h₄)).op F₃, (P₁.map r).map r',
    X.presheaf.map (homOfLE h₄).op Δ₃, (hP₁.map r).map r', ?_, ?_, (fiberGerm_map q h₄ hx₄ F₃).trans hF₃, ?_, fun x hx ↦ ?_⟩
  · rw [Polynomial.map_map, hP₁.natDegree_map, hPd]
  · rw [Polynomial.map_map, hr', Polynomial.map_map, hr, hPp]
  · exact (X.presheaf.germ_res_apply (homOfLE h₄) x₀ hx₄ Δ₃).trans hΔ₃
  · rw [Polynomial.map_map, hr', fiberGerm_map]
    exact hroot x hx

/-- A product of two sections, near a point. -/
lemma exists_le_forall_fiberGerm_eq (hq : IsClosedMap q.base) {x₀ : X} {W : Opens X} (hx₀ : x₀ ∈ W)
    (s t : Y.presheaf.obj (op ((Opens.map q.base).obj W))) (h : fiberGerm q hx₀ s = fiberGerm q hx₀ t) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : X) (hx : x ∈ W'), fiberGerm q (h hx) s = fiberGerm q (h hx) t := by
  obtain ⟨O, g, hxO, hg⟩ := exists_map_eq_of_fiberGerm_eq hq hx₀ s t h
  refine ⟨O, g.le, hxO, fun x hx ↦ ?_⟩
  exact (fiberGerm_map q g.le hx s).symm.trans ((congrArg (fiberGerm q hx) hg).trans (fiberGerm_map q g.le hx t))

end AlgebraicGeometry.LocallyRingedSpace
