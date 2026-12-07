/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveChartSections

/-!
# SGA 1, Exposé XII, 4.3 on `ℙⁿ`: the analytic input

We construct `projectiveSpaceChartData n : ProjectiveSpaceChartData n`, the analytic input of
Serre's GAGA on `ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]` (SGA 1 XII.4.3; Serre, GAGA, no. 12–15), with
`φ : (ℙⁿ)^an → ℙⁿ` the canonical morphism (`AnalyticGluing.toScheme`):

* `torusEval V hV`: the values of an analytic function on `φ⁻¹(V)` (`V` containing the torus
  `D₊(x₀ ⋯ xₙ)`) at the points `p ∈ (ℂ*)^{n+1}` of the torus (`AnalyticGluing.value` at
  `torusPt p`); they are compatible with restriction (`torusEval_map`) and, on algebraic
  functions, they are the values of the Laurent polynomial of the function
  (`torusEval_toScheme`);
* for `V ⊆ D₊(xᵢ)`, an analytic function on `φ⁻¹(V)` is determined by these values
  (`torusEval_injective`): in the chart `φ⁻¹(D₊(xᵢ)) ≅ ℂⁿ` it is a holomorphic function, which
  vanishes if it vanishes on the dense set of points with nonzero coordinates;
* the functions on the torus so obtained from `φ⁻¹(D₊(x_I))` are the restrictions of the
  holomorphic functions on the cone `{z | zᵢ ≠ 0, i ∈ I}` homogeneous of degree `0`
  (`range_torusEval`): `F(z) = f((zⱼ / zᵢ)_{j ≠ i})` for `i ∈ I`;
* Theorem B for `𝒪` on `φ⁻¹(D₊(x_I)) ≅ ℂᵃ × (ℂ*)ᵇ` (`subsingleton_H'_basicOpen_prodX`), from
  `AnalyticGeometry.H'_holomorphicAbSheaf_pi_subsingleton` transported along the chart.

The statements are proved for `ℙ(σ) = Proj ℂ[xᵢ : i ∈ σ]`, `σ` finite and nonempty.
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry
  MvPolynomial

namespace SGA.SGA1.ExposeXII

namespace ProjectiveChart

open AnalyticGluing AffineAnalytification projectiveSpace IndexedProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra SchemePoints.sectionsAlgebra
  AnalyticGluing.finitePresentation_sections

/-- Values at equal points agree. -/
lemma _root_.SGA.SGA1.ExposeXII.AnalyticGluing.value_eq_of_eq {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [IsSeparated (X ↘ Spec (.of ℂ))] {W : Opens (analyticSpace X)}
    (s : (analyticSpace X).presheaf.obj (op W)) {x y : analyticSpace X} (h : x = y) (hx : x ∈ W)
    (hy : y ∈ W) : value s x hx = value s y hy := by
  subst h
  rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]

lemma torusPt_mem {V : (Proj (homogeneousSubmodule σ ℂ)).Opens} (hV : torus σ ℂ ≤ V)
    (p : coordTorus σ) :
    torusPt p ∈ (Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V :=
  hV (toScheme_torusPt_mem p)

/-- The values on the torus `(ℂ*)^σ` of an analytic function on `φ⁻¹(V)`, for `V` containing the
torus `D₊(∏ⱼ xⱼ)`. -/
def torusEval (V : (Proj (homogeneousSubmodule σ ℂ)).Opens) (hV : torus σ ℂ ≤ V) :
    (analyticSpace (Proj (homogeneousSubmodule σ ℂ))).presheaf.obj
        (op ((Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V)) →+*
      (coordTorus σ → ℂ) :=
  RingHom.pi fun p ↦ valueHom _ (torusPt p) (torusPt_mem hV p)

lemma torusEval_apply (V : (Proj (homogeneousSubmodule σ ℂ)).Opens) (hV : torus σ ℂ ≤ V)
    (s : (analyticSpace (Proj (homogeneousSubmodule σ ℂ))).presheaf.obj
      (op ((Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V)))
    (p : coordTorus σ) : torusEval V hV s p = value s (torusPt p) (torusPt_mem hV p) := rfl

/-- The values on the torus are compatible with restriction. -/
lemma torusEval_map (V V' : (Proj (homogeneousSubmodule σ ℂ)).Opens) (hV : torus σ ℂ ≤ V)
    (hV' : torus σ ℂ ≤ V') (h : V' ≤ V)
    (s : (analyticSpace (Proj (homogeneousSubmodule σ ℂ))).presheaf.obj
      (op ((Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V))) :
    torusEval V' hV' ((analyticSpace (Proj (homogeneousSubmodule σ ℂ))).presheaf.map
      (homOfLE ((Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).monotone h)).op s) =
      torusEval V hV s :=
  funext fun p ↦ value_res _ s (torusPt p) (torusPt_mem hV' p)

/-- **XII.1.1** on the torus: the values of an algebraic function are those of its Laurent
polynomial. -/
lemma torusEval_toScheme (V : (Proj (homogeneousSubmodule σ ℂ)).Opens) (hV : torus σ ℂ ≤ V)
    (a : Γ(Proj (homogeneousSubmodule σ ℂ), V)) :
    torusEval V hV ((toScheme (Proj (homogeneousSubmodule σ ℂ))).c.app (op V) a) =
      laurentEval σ (sectionToLaurent σ ℂ V hV a) := by
  funext p
  exact (value_toScheme_chartPoint torusChart hV a (torusPoint' p) (torusPt_mem hV p)).trans
    (sectionToLaurent_map hV le_rfl hV a ▸ rfl)

/-- The value at `torusPt p` of an analytic function on `φ⁻¹(V)`, `V ⊆ D₊(xᵢ)`, is the value at
`(pⱼ / pᵢ)_{j ≠ i}` of the corresponding holomorphic function on the chart. -/
lemma torusEval_eq_chart (i : σ) {V : (Proj (homogeneousSubmodule σ ℂ)).Opens}
    (hV : torus σ ℂ ≤ V)
    (s : (analyticSpace (Proj (homogeneousSubmodule σ ℂ))).presheaf.obj
      (op ((Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V)))
    (p : coordTorus σ)
    (hp : (chartMorphism i).base (chartCoords i p) ∈
      (Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V) :
    torusEval V hV s p = ((chartMorphism i).c.app _ s).1 ⟨chartCoords i p, hp⟩ := by
  rw [affineChart_c_app_apply, torusEval_apply]
  exact value_eq_of_eq s (chartMorphism_base_chartCoords i p).symm _ _

/-- An analytic function on `φ⁻¹(V)`, `V ⊆ D₊(xᵢ)`, is determined by its values on the torus. -/
theorem torusEval_injective (V : (Proj (homogeneousSubmodule σ ℂ)).Opens) (hV : torus σ ℂ ≤ V)
    (i : σ) (hVi : V ≤ stdCover σ ℂ i) : Function.Injective (torusEval V hV) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have hb := bijective_affineChart_c_app (stdChart i) (chartEquiv' i) hVi
  apply hb.1
  rw [map_zero]
  refine eq_zero_of_forall_ne_zero _ fun w hw ↦ ?_
  have hp : insertOne i w.1 ∈ coordTorus σ := insertOne_mem_coordTorus hw
  have hp' : (chartMorphism i).base (chartCoords i ⟨_, hp⟩) ∈
      (Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj V := by
    rw [chartCoords_insertOne i w.1 hw]
    exact w.2
  have e : w = ⟨chartCoords i ⟨_, hp⟩, hp'⟩ := Subtype.ext (chartCoords_insertOne i w.1 hw).symm
  rw [e, ← torusEval_eq_chart i hV s _ hp', hs]
  rfl

omit [Nonempty σ] in
lemma analyticAt_insertOne (i : σ) (w : {j // j ≠ i} → ℂ) :
    AnalyticAt ℂ (insertOne i) w := by
  refine AnalyticAt.pi fun k ↦ ?_
  by_cases h : k = i
  · simp only [insertOne, h, dite_true]
    exact analyticAt_const
  · simp only [insertOne, h, dite_false]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : {j // j ≠ i} ↦ ℂ)
      ⟨k, h⟩).analyticAt w

omit [Nonempty σ] in
lemma analyticAt_chartCoords (i : σ) {z : σ → ℂ} (hz : z i ≠ 0) :
    AnalyticAt ℂ (fun z : σ → ℂ ↦ fun k : {j // j ≠ i} ↦ z k.1 / z i) z := by
  refine AnalyticAt.pi fun k ↦ ?_
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) k.1).analyticAt z).div
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i).analyticAt z) hz

/-- The analytic functions on `φ⁻¹(D₊(x_I))` are the holomorphic functions on the cone
`{z | zᵢ ≠ 0, i ∈ I}` homogeneous of degree `0`. -/
theorem range_torusEval (V : (Proj (homogeneousSubmodule σ ℂ)).Opens) (hV : torus σ ℂ ≤ V)
    (I : Finset σ) (hI : I.Nonempty) (hVI : V = Proj.basicOpen _ (prodX σ ℂ I)) :
    Set.range (torusEval V hV) = homogeneousAnalytic σ 0 I := by
  subst hVI
  obtain ⟨i, hi⟩ := hI
  have hVi := basicOpen_prodX_le_stdCover (σ := σ) hi
  have hb := bijective_affineChart_c_app (stdChart i) (chartEquiv' i) hVi
  have hmem := toScheme_chartMorphism_base_mem_basicOpen_prodX_iff i I
  ext h
  constructor
  · rintro ⟨s, rfl⟩
    set g : analyticSections ℂ _ := (chartMorphism i).c.app _ s with hg
    refine ⟨fun z ↦ extendByZero g.1 (fun k : {j // j ≠ i} ↦ z k.1 / z i), fun z hz ↦ ?_,
      fun c hc z hz ↦ ?_, fun p ↦ ?_⟩
    · have hzi : z i ≠ 0 := hz i hi
      have hw : (fun k : {j // j ≠ i} ↦ z k.1 / z i) ∈
          (Opens.map (chartMorphism i).base).obj ((Opens.map (toScheme _).base).obj
            (Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I))) :=
        (hmem _).mpr fun k hk ↦ div_ne_zero (hz k.1 hk) hzi
      exact AnalyticAt.comp (g := extendByZero g.1) (g.2 ⟨_, hw⟩) (analyticAt_chartCoords i hzi)
    · simp only [zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul]
      congr 1
      funext k
      exact mul_div_mul_left _ _ hc
    · have hp : (chartMorphism i).base (chartCoords i p) ∈
          (Opens.map (toScheme _).base).obj
            (Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I)) := by
        rw [chartMorphism_base_chartCoords]
        exact torusPt_mem hV p
      rw [torusEval_eq_chart i hV s p hp, ← hg]
      exact (extendByZero_coe g.1 ⟨chartCoords i p, hp⟩).symm
  · rintro ⟨F, hF, hFd, hFh⟩
    let W : Opens (TopCat.of ({j // j ≠ i} → ℂ)) := (Opens.map (chartMorphism i).base).obj
      ((Opens.map (toScheme _).base).obj
        (Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I)))
    let G : analyticSections ℂ W := ⟨fun w ↦ F (insertOne i w.1),
      isAnalyticOn_restrict W.2 fun w hw ↦ AnalyticAt.comp (g := F)
        (hF _ (insertOne_mem_coordCone ((hmem w).mp hw))) (analyticAt_insertOne i w)⟩
    obtain ⟨s, hs⟩ := hb.2 G
    refine ⟨s, funext fun p ↦ ?_⟩
    have hp : (chartMorphism i).base (chartCoords i p) ∈
        (Opens.map (toScheme _).base).obj
          (Proj.basicOpen (homogeneousSubmodule σ ℂ) (prodX σ ℂ I)) := by
      rw [chartMorphism_base_chartCoords]
      exact torusPt_mem hV p
    rw [torusEval_eq_chart i hV s p hp]
    change ((chartMorphism i).c.app _ s : analyticSections ℂ W).1 ⟨chartCoords i p, hp⟩ = h p
    rw [hs]
    change F (insertOne i (chartCoords i p)) = h p
    rw [insertOne_chartCoords, hFd _ (inv_ne_zero (p.2 i)) _
      (coordTorus_subset_coordCone I p.2), zpow_zero, one_mul, hFh]

omit [Fintype σ] [DecidableEq σ] [Nonempty σ] in
/-- **Theorem B for `𝒪` on `φ⁻¹(D₊(x_I))`**: `Hᵠ(φ⁻¹(D₊(x_I)), 𝒪_{ℙ^an}) = 0` for `q > 0`,
`φ⁻¹(D₊(x_I))` being `ℂᵃ × (ℂ*)ᵇ` in the chart of `D₊(xᵢ)`, `i ∈ I`. -/
theorem subsingleton_H'_basicOpen_prodX [Finite σ] (I : Finset σ) (hI : I.Nonempty) (q : ℕ) :
    Subsingleton ((LocallyRingedSpace.Modules.toAbSheaf
      (X := analyticSpace (Proj (homogeneousSubmodule σ ℂ))) (SheafOfModules.unit _)).H' (q + 1)
        ((Opens.map (toScheme (Proj (homogeneousSubmodule σ ℂ))).base).obj
          (Proj.basicOpen _ (prodX σ ℂ I)))) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨i, hi⟩ := hI
  refine subsingleton_H'_unit_of_isOpenImmersion (chartMorphism i)
    (fun k ↦ if k.1 ∈ I then .punctured else .plane) _ ?_ q
  ext x
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := exists_chartMorphism_base_eq i x (basicOpen_prodX_le_stdCover hi hx)
    refine ⟨w, fun k _ ↦ ?_, rfl⟩
    by_cases hk : k.1 ∈ I
    · simpa [hk, FactorKind.domain] using
        (toScheme_chartMorphism_base_mem_basicOpen_prodX_iff i I w).mp hx k hk
    · simp [hk, FactorKind.domain]
  · rintro ⟨w, hw, rfl⟩
    refine (toScheme_chartMorphism_base_mem_basicOpen_prodX_iff i I w).mpr fun k hk ↦ ?_
    simpa [hk, FactorKind.domain] using hw k (Set.mem_univ k)

end ProjectiveChart

/-- XII.4.3 on `ℙⁿ`, the analytic input of Serre's GAGA: values of analytic functions on the
torus `(ℂ*)^{n+1}`, the analytic functions on `φ⁻¹(D₊(x_I))` as the holomorphic functions on the
cone `{z | zᵢ ≠ 0, i ∈ I}` homogeneous of degree `0`, and Theorem B for `𝒪` on the
`φ⁻¹(D₊(x_I))`. -/
def projectiveSpaceChartData (n : ℕ) : ProjectiveSpaceChartData n where
  eval V hV := ProjectiveChart.torusEval V hV
  eval_map V V' hV hV' h s := ProjectiveChart.torusEval_map V V' hV hV' h s
  eval_injective V hV i hVi := ProjectiveChart.torusEval_injective V hV i hVi
  eval_toScheme V hV a := ProjectiveChart.torusEval_toScheme V hV a
  range_eval V hV I hI hVI := ProjectiveChart.range_torusEval V hV I hI hVI
  subsingleton_H' I hI q := ProjectiveChart.subsingleton_H'_basicOpen_prodX I hI q

end SGA.SGA1.ExposeXII
