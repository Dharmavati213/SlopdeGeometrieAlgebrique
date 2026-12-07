/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveChartAlgebra
import SGA.SGA1.ExposeXII.GAGAAffineSpaceCohomology

/-!
# SGA 1, Exposé XII, 4.3 on `ℙⁿ`: the charts `φ⁻¹(D₊(xᵢ)) ≅ ℂⁿ`

Let `ℙ = ℙ(σ)_ℂ = Proj ℂ[xᵢ : i ∈ σ]` and `φ : ℙ^an → ℙ` (`AnalyticGluing.toScheme`). The
standard chart `D₊(xᵢ)` is affine space with coordinates `xⱼ / xᵢ` (`chartEquiv`), so we get an
open immersion `chartMorphism i : ℂ^{σ ∖ i} → ℙ^an` onto `φ⁻¹(D₊(xᵢ))`
(`AnalyticGluing.affineChart`, `exists_chartMorphism_base_eq`), which on sections is the
evaluation of analytic functions (`AnalyticGluing.affineChart_c_app_apply`) and is bijective over
the `φ⁻¹(V)`, `V ⊆ D₊(xᵢ)` (`AnalyticGluing.bijective_affineChart_c_app`). We prove:

* the point `w` of the chart lies over `D₊(xⱼ)` iff `wⱼ ≠ 0`
  (`toScheme_chartMorphism_base_mem_stdCover_iff`), hence over `D₊(x_I)` (`i ∈ I`) iff `wⱼ ≠ 0`
  for `j ∈ I ∖ {i}` (`toScheme_chartMorphism_base_mem_basicOpen_prodX_iff`);
* the point of the torus `p ∈ (ℂ*)^σ` (`torusPt p`, attached to the `ℂ`-point `torusPoint p` of
  `D₊(∏ⱼ xⱼ)`) is the point `(pⱼ / pᵢ)_{j ≠ i}` of the chart (`chartMorphism_base_chartCoords`);
* a holomorphic function vanishing at the points with nonzero coordinates vanishes
  (`eq_zero_of_forall_ne_zero`).
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry
  MvPolynomial

namespace SGA.SGA1.ExposeXII

namespace ProjectiveChart

open AnalyticGluing AffineAnalytification projectiveSpace IndexedProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra SchemePoints.sectionsAlgebra
  AnalyticGluing.finitePresentation_sections

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- `chartEquiv i`, with target the sections over the affine open `stdChart i`. -/
abbrev chartEquiv' (i : σ) :
    MvPolynomial {j // j ≠ i} ℂ ≃ₐ[ℂ]
      Γ(Proj (homogeneousSubmodule σ ℂ), (stdChart i : (Proj (homogeneousSubmodule σ ℂ)).Opens)) :=
  chartEquiv i

/-- The chart `ℂ^{σ ∖ i} → ℙ(σ)^an` of the standard affine open `D₊(xᵢ)`, with coordinates
`xⱼ / xᵢ`. -/
abbrev chartMorphism (i : σ) :
    modelSpace ℂ ({j // j ≠ i} → ℂ) ⟶ analyticSpace (Proj (homogeneousSubmodule σ ℂ)) :=
  affineChart (stdChart i) (chartEquiv' i)

/-! ### Points of the charts -/

lemma toScheme_chartMorphism_base_mem_stdCover (i : σ) (w : {j // j ≠ i} → ℂ) :
    (toScheme _).base ((chartMorphism i).base w) ∈ stdCover σ ℂ i :=
  toScheme_affineChart_base_mem (stdChart i) (chartEquiv' i) w

/-- The point `w` of the chart of `D₊(xᵢ)` lies over `D₊(xⱼ)` iff `wⱼ ≠ 0`. -/
lemma toScheme_chartMorphism_base_mem_stdCover_iff (i : σ) (w : {j // j ≠ i} → ℂ)
    (k : {j // j ≠ i}) :
    (toScheme _).base ((chartMorphism i).base w) ∈ stdCover σ ℂ k.1 ↔ w k ≠ 0 := by
  have hi := toScheme_chartMorphism_base_mem_stdCover i w
  have e : (toScheme _).base ((chartMorphism i).base w) ∈ stdCover σ ℂ k.1 ↔
      (toScheme _).base ((chartMorphism i).base w) ∈
        (Proj (homogeneousSubmodule σ ℂ)).basicOpen (chartEquiv' i (X k)) := by
    rw [show (Proj (homogeneousSubmodule σ ℂ)).basicOpen (chartEquiv' i (X k)) =
      stdCover σ ℂ i ⊓ stdCover σ ℂ k.1 from basicOpen_chartEquiv_X i k]
    exact ⟨fun h ↦ ⟨hi, h⟩, fun h ↦ h.2⟩
  rw [e, toScheme_affineChart_base_mem_basicOpen_iff, AlgEquiv.symm_apply_apply, eval_X]

omit [Fintype σ] [DecidableEq σ] in
lemma mem_basicOpen_prodX_iff (x : Proj (homogeneousSubmodule σ ℂ)) (I : Finset σ) :
    x ∈ Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I) ↔
      ∀ k ∈ I, x ∈ stdCover σ ℂ k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [prodX]
  | insert a I ha ih =>
    rw [prodX, Finset.prod_insert ha, Proj.basicOpen_mul, ← prodX, Opens.mem_inf, ih]
    simp

omit [Fintype σ] [DecidableEq σ] in
lemma basicOpen_prodX_le_stdCover {I : Finset σ} {i : σ} (hi : i ∈ I) :
    Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I) ≤ stdCover σ ℂ i :=
  fun x hx ↦ (mem_basicOpen_prodX_iff x I).mp hx i hi

/-- The point `w` of the chart of `D₊(xᵢ)` lies over `D₊(x_I)` iff `wⱼ ≠ 0` for
`j ∈ I ∖ {i}`. -/
lemma toScheme_chartMorphism_base_mem_basicOpen_prodX_iff (i : σ) (I : Finset σ)
    (w : {j // j ≠ i} → ℂ) :
    (toScheme _).base ((chartMorphism i).base w) ∈
        Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I) ↔
      ∀ k : {j // j ≠ i}, k.1 ∈ I → w k ≠ 0 := by
  rw [mem_basicOpen_prodX_iff]
  refine ⟨fun h k hk ↦ (toScheme_chartMorphism_base_mem_stdCover_iff i w k).mp (h k.1 hk),
    fun h k hk ↦ ?_⟩
  by_cases hki : k = i
  · subst hki
    exact toScheme_chartMorphism_base_mem_stdCover k w
  · exact (toScheme_chartMorphism_base_mem_stdCover_iff i w ⟨k, hki⟩).mpr (h ⟨k, hki⟩ hk)

/-- Every point of `ℙ^an` over `D₊(xᵢ)` is in the chart of `D₊(xᵢ)`. -/
lemma exists_chartMorphism_base_eq (i : σ) (x : analyticSpace (Proj (homogeneousSubmodule σ ℂ)))
    (hx : (toScheme _).base x ∈ stdCover σ ℂ i) : ∃ w, (chartMorphism i).base w = x :=
  exists_affineChart_base_eq _ _ x hx

/-! ### Points of the torus -/

variable [Nonempty σ]

/-- `torusPoint p`, as a point of the sections over the affine open `torusChart`. -/
abbrev torusPoint' (p : coordTorus σ) :
    Points ℂ Γ(Proj (homogeneousSubmodule σ ℂ),
      ((torusChart : (Proj (homogeneousSubmodule σ ℂ)).affineOpens) :
        (Proj (homogeneousSubmodule σ ℂ)).Opens)) :=
  torusPoint p

/-- The point of `ℙ(σ)^an` at a point `p` of the torus `(ℂ*)^σ`: the `ℂ`-point `torusPoint p` of
the torus `D₊(∏ⱼ xⱼ)`. -/
abbrev torusPt (p : coordTorus σ) : analyticSpace (Proj (homogeneousSubmodule σ ℂ)) :=
  chartPoint torusChart (torusPoint' p)

lemma toScheme_torusPt_mem (p : coordTorus σ) : (toScheme _).base (torusPt p) ∈ torus σ ℂ :=
  toScheme_chartPoint_mem torusChart (torusPoint' p)

lemma map_torusPoint' (i : σ) (p : coordTorus σ) :
    Points.map (SchemePoints.resAlgHom (show ((torusChart :
      (Proj (homogeneousSubmodule σ ℂ)).affineOpens) : (Proj (homogeneousSubmodule σ ℂ)).Opens) ≤
        (stdChart i : (Proj (homogeneousSubmodule σ ℂ)).Opens) from torus_le_stdCover i))
      (torusPoint' p) = affineSpacePoint (chartEquiv' i) (chartCoords i p) :=
  map_torusPoint i p

/-- The point `p` of the torus is the point `(pⱼ / pᵢ)_{j ≠ i}` of the chart of `D₊(xᵢ)`. -/
lemma chartMorphism_base_chartCoords (i : σ) (p : coordTorus σ) :
    (chartMorphism i).base (chartCoords i p) = torusPt p := by
  refine (affineChart_base_eq_chartPoint_iff _ _ _ _).mpr ?_
  rw [← map_torusPoint']
  exact SchemePoints.chart_map (isAffineOpen (stdChart i)) (isAffineOpen torusChart) _ _

omit [Fintype σ] [Nonempty σ] in
/-- The point of `ℂ^σ` with coordinates `(wⱼ)_{j ≠ i}` and `1` at `i`. -/
def insertOne (i : σ) (w : {j // j ≠ i} → ℂ) : σ → ℂ :=
  fun k ↦ if h : k = i then 1 else w ⟨k, h⟩

omit [Fintype σ] [Nonempty σ] in
lemma insertOne_mem_coordCone {i : σ} {I : Finset σ} {w : {j // j ≠ i} → ℂ}
    (hw : ∀ k : {j // j ≠ i}, k.1 ∈ I → w k ≠ 0) : insertOne i w ∈ coordCone I := by
  intro k hk
  by_cases h : k = i
  · simp [insertOne, h]
  · simpa [insertOne, h] using hw ⟨k, h⟩ hk

omit [Fintype σ] [Nonempty σ] in
lemma insertOne_mem_coordTorus {i : σ} {w : {j // j ≠ i} → ℂ} (hw : ∀ k, w k ≠ 0) :
    insertOne i w ∈ coordTorus σ := by
  intro k
  by_cases h : k = i
  · simp [insertOne, h]
  · simpa [insertOne, h] using hw ⟨k, h⟩

omit [Fintype σ] [Nonempty σ] in
lemma chartCoords_insertOne (i : σ) (w : {j // j ≠ i} → ℂ) (hw : ∀ k, w k ≠ 0) :
    chartCoords i ⟨insertOne i w, insertOne_mem_coordTorus hw⟩ = w := by
  funext k
  simp [chartCoords, insertOne, k.2]

omit [Fintype σ] [Nonempty σ] in
lemma insertOne_chartCoords (i : σ) (p : coordTorus σ) :
    insertOne i (chartCoords i p) = ((p : σ → ℂ) i)⁻¹ • (p : σ → ℂ) := by
  funext k
  by_cases h : k = i
  · subst h
    simp [insertOne, p.2 k]
  · simp [insertOne, chartCoords, h, div_eq_inv_mul]

omit [Fintype σ] [DecidableEq σ] [Nonempty σ] in
/-- A holomorphic function on an open subset of `ℂ^τ` vanishing at the points with all
coordinates nonzero vanishes. -/
lemma eq_zero_of_forall_ne_zero {τ : Type} [Fintype τ] {W : Opens (TopCat.of (τ → ℂ))}
    (g : analyticSections ℂ W) (hg : ∀ w : W, (∀ k, (w : τ → ℂ) k ≠ 0) → g.1 w = 0) : g = 0 := by
  have hD : Dense (Set.univ.pi fun _ : τ ↦ ({0}ᶜ : Set ℂ)) :=
    dense_pi _ fun _ _ ↦ dense_compl_singleton 0
  have hcont : ContinuousOn (extendByZero g.1) (W : Set (τ → ℂ)) := fun w hw ↦
    (g.2 ⟨w, hw⟩).continuousAt.continuousWithinAt
  have heq : Set.EqOn (extendByZero g.1) 0
      ((W : Set (τ → ℂ)) ∩ Set.univ.pi fun _ : τ ↦ ({0}ᶜ : Set ℂ)) := fun w hw ↦ by
    rw [extendByZero_of_mem _ hw.1]
    exact hg ⟨w, hw.1⟩ fun k ↦ hw.2 k (Set.mem_univ k)
  have h := heq.of_subset_closure hcont continuousOn_const Set.inter_subset_left
    (hD.open_subset_closure_inter W.2)
  apply Subtype.ext
  funext w
  have := h w.2
  rwa [extendByZero_coe] at this

end ProjectiveChart

end SGA.SGA1.ExposeXII
