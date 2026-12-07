/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGALinear
import SGA.SGA1.ExposeXII.ProjectiveSpace
import SGA.SGA1.ExposeXII.AnalyticGluingPoints

/-!
# SGA 1, Exposé XII, 4.4: points of `X^an` and linear forms

Serre's proof of essential surjectivity (GAGA, no. 16; SGA 1 XII.4.4) argues by induction on the
number of independent linear forms `∑ⱼ cⱼ xⱼ` vanishing on the support of a coherent analytic
sheaf on `X^an ⊆ (ℙⁿ)^an`. This file provides the point model: for a closed immersion
`i : X ⟶ ℙⁿ_ℂ` over `ℂ` and `x ∈ X^an`,

* `AnalyticGluing.linearVanishing i x ⊆ ℂⁿ⁺¹`, the linear forms vanishing at `x`, i.e. the `c` with
  `φ(x) ∉ X_{ℓ_c}` for the section `ℓ_c = linearSection i c` of `L_X = i^* 𝒪(1)`
  (`AnalyticGluing.mem_linearVanishing_iff`), is a hyperplane
  (`AnalyticGluing.finrank_linearVanishing`) which determines `x`
  (`AnalyticGluing.eq_of_linearVanishing_eq`); hence `n` independent forms vanish at most at one
  point (`AnalyticGluing.eq_of_le_linearVanishing`), and fewer than `n` can be completed by a form
  vanishing at a given point (`AnalyticGluing.exists_mem_linearVanishing_notMem`).

On `ℙⁿ(ℂ)`: a point in the chart `D₊(xₖ)` with coordinates `vⱼ = (xⱼ/xₖ)(p)` lies in `D₊(∑ cⱼ xⱼ)`
iff `∑ⱼ cⱼ vⱼ ≠ 0` (`ProjectivePoints.pt_chart_mem_basicOpen_linearForm_iff`), and a `ℂ`-point of
`ℙⁿ` is determined by the linear forms not vanishing at it
(`ProjectivePoints.eq_of_forall_mem_basicOpen_linearForm_iff`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.IndexedProjectiveSpace
open Stacks.LinearSubspace (linearForm linearForm_apply linearForm_single)

namespace SGA.SGA1.ExposeXII

namespace ProjectivePoints

attribute [local instance] awayAlgebra SchemePoints.specOver

variable {n : ℕ}

/-- On `D₊(xₖ)`, `(∑ⱼ cⱼ xⱼ) / xₖ = ∑ⱼ cⱼ (xⱼ / xₖ)`. -/
lemma isLocalizationElem_linearForm (k : Fin (n + 1)) (c : Fin (n + 1) → ℂ) :
    Away.isLocalizationElem (X_mem_grading k) (linearForm_mem c) =
      ∑ j, awayC (X k) (c j) * coord (K := ℂ) k j := by
  apply (awayEquiv k (rfl : (X k : MvPolynomial (Fin (n + 1)) ℂ) = X k)).injective
  simp only [map_sum, map_mul, awayEquiv_awayC, coord, awayX]
  rw [awayEquiv_mk]
  simp only [awayEquiv_mk, pow_one, linearForm_apply, map_sum, map_mul, dehomogenize_C]

/-- A `ℂ`-point `χ` of `D₊(xₖ)` sends `(∑ⱼ cⱼ xⱼ) / xₖ` to `∑ⱼ cⱼ χ(xⱼ / xₖ)`. -/
lemma apply_isLocalizationElem_linearForm (k : Fin (n + 1))
    (χ : Points ℂ (Away (grading (Fin (n + 1)) ℂ) (X k))) (c : Fin (n + 1) → ℂ) :
    χ (Away.isLocalizationElem (X_mem_grading k) (linearForm_mem c)) =
      Fintype.linearCombination ℂ (fun j ↦ χ (coord k j)) c := by
  rw [isLocalizationElem_linearForm, map_sum, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, smul_eq_mul]
  congr 1
  exact χ.apply_algebraMap (c j)

/-- A point of the chart `D₊(xₖ)` lies in `D₊(a)`, for `a` of degree `1`, iff it does not vanish
on `a / xₖ`. -/
lemma pt_chart_mem_basicOpen_iff (k : Fin (n + 1))
    (χ : Points ℂ (Away (grading (Fin (n + 1)) ℂ) (X k))) {a : MvPolynomial (Fin (n + 1)) ℂ}
    (ha : a ∈ grading (Fin (n + 1)) ℂ 1) :
    (chart k χ).pt ∈ Proj.basicOpen (grading (Fin (n + 1)) ℂ) a ↔
      χ (Away.isLocalizationElem (X_mem_grading k) ha) ≠ 0 := by
  change (SchemePoints.specPoint _ χ).pt ∈ awayι k ⁻¹ᵁ Proj.basicOpen _ a ↔ _
  rw [awayι, Proj.awayι_preimage_basicOpen _ _ one_pos ha one_pos]
  change _ ∉ Ideal.comap χ.toRingHom (IsLocalRing.maximalIdeal ℂ) ↔ _
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
    isUnit_iff_ne_zero]
  rfl

/-- A point of the chart `D₊(xₖ)` with coordinates `vⱼ = χ(xⱼ / xₖ)` lies in `D₊(∑ⱼ cⱼ xⱼ)` iff
`∑ⱼ cⱼ vⱼ ≠ 0`. -/
lemma pt_chart_mem_basicOpen_linearForm_iff (k : Fin (n + 1))
    (χ : Points ℂ (Away (grading (Fin (n + 1)) ℂ) (X k))) (c : Fin (n + 1) → ℂ) :
    (chart k χ).pt ∈ Proj.basicOpen (grading (Fin (n + 1)) ℂ) (linearForm c) ↔
      Fintype.linearCombination ℂ (fun j ↦ χ (coord k j)) c ≠ 0 := by
  rw [pt_chart_mem_basicOpen_iff k χ (linearForm_mem c), apply_isLocalizationElem_linearForm]

/-- The coordinates `vⱼ = χ(xⱼ / xₖ)` of a point of the chart `D₊(xₖ)` have `vₖ = 1`. -/
lemma apply_coord_self (k : Fin (n + 1)) (χ : Points ℂ (Away (grading (Fin (n + 1)) ℂ) (X k))) :
    χ (coord k k) = 1 := by
  rw [coord_self, map_one]

/-- A `ℂ`-point of `ℙⁿ` is determined by the linear forms which do not vanish at it. -/
theorem eq_of_forall_mem_basicOpen_linearForm_iff
    {P Q : SchemePoints ℂ (Proj (grading (Fin (n + 1)) ℂ))}
    (h : ∀ c : Fin (n + 1) → ℂ, P.pt ∈ Proj.basicOpen _ (linearForm c) ↔
      Q.pt ∈ Proj.basicOpen _ (linearForm c)) : P = Q := by
  classical
  obtain ⟨k, χ, rfl⟩ := exists_chart_eq P
  have hk : (chart k χ).pt ∈ Proj.basicOpen (grading (Fin (n + 1)) ℂ) (X k) := by
    rw [← Proj.opensRange_awayι _ _ (X_mem_grading k) one_pos]
    exact ⟨_, rfl⟩
  have hQ : Q.pt ∈ Proj.basicOpen (grading (Fin (n + 1)) ℂ) (X k) := by
    have := (h (Pi.single k 1)).mp (by rwa [linearForm_single])
    rwa [linearForm_single] at this
  rw [← Proj.opensRange_awayι _ _ (X_mem_grading k) one_pos] at hQ
  obtain ⟨q, rfl⟩ := SchemePoints.exists_map_eq_of_isOpenImmersion (awayι k) Q hQ
  obtain ⟨χ', rfl⟩ := SchemePoints.exists_specPoint_eq _ q
  change chart k χ = chart k χ'
  change ∀ c, _ ↔ (chart k χ').pt ∈ _ at h
  suffices χ = χ' by rw [this]
  have hcoord : ∀ j, χ (coord k j) = χ' (coord k j) := by
    intro j
    let c : Fin (n + 1) → ℂ := Pi.single j 1 - χ (coord k j) • Pi.single k 1
    have h1 : (chart k χ).pt ∉ Proj.basicOpen _ (linearForm c) := by
      rw [pt_chart_mem_basicOpen_linearForm_iff, not_not, map_sub, map_smul,
        Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
        apply_coord_self]
      simp only [smul_eq_mul, one_mul, mul_one, sub_self]
    have h2 := mt (h c).mpr h1
    rw [pt_chart_mem_basicOpen_linearForm_iff, not_not, map_sub, map_smul,
      Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
      apply_coord_self] at h2
    simp only [smul_eq_mul, one_mul, mul_one, sub_eq_zero] at h2
    exact h2.symm
  have e : χ.toAlgHom.comp (aeval (coord (K := ℂ) k)) =
      χ'.toAlgHom.comp (aeval (coord (K := ℂ) k)) :=
    MvPolynomial.algHom_ext fun j ↦ by simpa using hcoord j
  ext y
  obtain ⟨p, rfl⟩ := surjective_aeval_coord k y
  exact congr($e p)

end ProjectivePoints

namespace AnalyticGluing

attribute [local instance] MvPolynomial.gradedAlgebra ProjectivePoints.awayAlgebra

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] {n : ℕ}
  (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) [i.IsOver (Spec (.of ℂ))]

/-- The `ℂ`-point `i(x)` of `ℙⁿ`, for `x ∈ X^an`. -/
def projectivePoint (x : analyticSpace X) :
    SchemePoints ℂ (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) :=
  SchemePoints.map i (toPoints X x)

lemma pt_projectivePoint (x : analyticSpace X) :
    (projectivePoint i x).pt = i.base ((toScheme X).base x) := by
  rw [projectivePoint, SchemePoints.pt_map, pt_toPoints]

lemma exists_chart_eq_projectivePoint (x : analyticSpace X) :
    ∃ k χ, ProjectivePoints.chart k χ = projectivePoint i x :=
  ProjectivePoints.exists_chart_eq _

/-- Homogeneous coordinates `v ∈ ℂⁿ⁺¹ ∖ {0}` of `i(x) ∈ ℙⁿ(ℂ)`, for `x ∈ X^an`: `vⱼ = (xⱼ/xₖ)(i(x))`
in a chosen chart `D₊(xₖ)` containing `i(x)`. -/
def homCoords (x : analyticSpace X) : Fin (n + 1) → ℂ :=
  fun j ↦ (exists_chart_eq_projectivePoint i x).choose_spec.choose
    (ProjectivePoints.coord (exists_chart_eq_projectivePoint i x).choose j)

lemma exists_homCoords_eq (x : analyticSpace X) :
    ∃ k χ, (ProjectivePoints.chart k χ).pt = i.base ((toScheme X).base x) ∧
      homCoords i x = fun j ↦ χ (ProjectivePoints.coord k j) :=
  ⟨_, _, (congrArg SchemePoints.pt
    (exists_chart_eq_projectivePoint i x).choose_spec.choose_spec).trans
      (pt_projectivePoint i x), rfl⟩

/-- `i(x)` lies in `D₊(∑ⱼ cⱼ xⱼ)` iff `∑ⱼ cⱼ vⱼ ≠ 0`, for the homogeneous coordinates `v` of
`i(x)`. -/
lemma mem_basicOpen_linearForm_iff (x : analyticSpace X) (c : Fin (n + 1) → ℂ) :
    i.base ((toScheme X).base x) ∈
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (linearForm c) ↔
      Fintype.linearCombination ℂ (homCoords i x) c ≠ 0 := by
  obtain ⟨k, χ, hpt, hv⟩ := exists_homCoords_eq i x
  have h := ProjectivePoints.pt_chart_mem_basicOpen_linearForm_iff k χ c
  rw [hpt] at h
  rw [hv]
  exact h

/-- The linear forms vanishing at `x ∈ X^an` (Serre, GAGA, no. 16): the `c ∈ ℂⁿ⁺¹` with
`∑ⱼ cⱼ vⱼ = 0`, for homogeneous coordinates `v` of `i(x) ∈ ℙⁿ(ℂ)`. -/
def linearVanishing (x : analyticSpace X) : Submodule ℂ (Fin (n + 1) → ℂ) :=
  LinearMap.ker (Fintype.linearCombination ℂ (homCoords i x))

/-- `c` lies in `linearVanishing i x` iff the section `ℓ_c` of `L_X` vanishes at `φ(x)`. -/
theorem mem_linearVanishing_iff (x : analyticSpace X) (c : Fin (n + 1) → ℂ) :
    c ∈ linearVanishing i x ↔
      (toScheme X).base x ∉ (twistBundleOf i).nonvanishingLocus (linearSection i c) := by
  rw [linearVanishing, LinearMap.mem_ker, mem_nonvanishingLocus_linearSection_iff,
    mem_basicOpen_linearForm_iff, not_not]

/-- The linear forms vanishing at `x ∈ X^an` form a hyperplane of `ℂⁿ⁺¹`. -/
theorem finrank_linearVanishing (x : analyticSpace X) :
    Module.finrank ℂ (linearVanishing i x) = n := by
  classical
  obtain ⟨k, χ, -, hv⟩ := exists_homCoords_eq i x
  let f := Fintype.linearCombination ℂ (homCoords i x)
  have hf : Function.Surjective f := fun a ↦ ⟨Pi.single k a, by
    rw [Fintype.linearCombination_apply_single, hv]
    simp only [ProjectivePoints.apply_coord_self, smul_eq_mul, mul_one]⟩
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  change Module.finrank ℂ (LinearMap.ker f) = n
  omega

/-- A point of `X^an` is determined by the linear forms vanishing at it. -/
theorem eq_of_linearVanishing_eq [IsClosedImmersion i] {x y : analyticSpace X}
    (h : linearVanishing i x = linearVanishing i y) : x = y := by
  have hc : ∀ c : Fin (n + 1) → ℂ,
      (projectivePoint i x).pt ∈ Proj.basicOpen _ (linearForm c) ↔
        (projectivePoint i y).pt ∈ Proj.basicOpen _ (linearForm c) := by
    intro c
    have := congrArg (c ∈ ·) h
    simp only [eq_iff_iff, linearVanishing, LinearMap.mem_ker] at this
    rw [pt_projectivePoint, pt_projectivePoint, mem_basicOpen_linearForm_iff,
      mem_basicOpen_linearForm_iff]
    exact not_congr this
  have hP := ProjectivePoints.eq_of_forall_mem_basicOpen_linearForm_iff hc
  have hpt : i.base ((toScheme X).base x) = i.base ((toScheme X).base y) :=
    (pt_projectivePoint i x).symm.trans ((congrArg SchemePoints.pt hP).trans
      (pt_projectivePoint i y))
  exact injective_toScheme_base (i.isClosedEmbedding.injective hpt)

/-- At most `n` independent linear forms vanish at a point of `X^an`. -/
theorem finrank_le_of_le_linearVanishing {V : Submodule ℂ (Fin (n + 1) → ℂ)} {x : analyticSpace X}
    (hV : V ≤ linearVanishing i x) : Module.finrank ℂ V ≤ n :=
  (Submodule.finrank_mono hV).trans (finrank_linearVanishing i x).le

/-- If fewer than `n` independent linear forms vanish at `x ∈ X^an`, some further linear form
vanishing at `x` is independent of them (Serre, GAGA, no. 16). -/
theorem exists_mem_linearVanishing_notMem {V : Submodule ℂ (Fin (n + 1) → ℂ)}
    (x : analyticSpace X) (hV : Module.finrank ℂ V < n) :
    ∃ c ∈ linearVanishing i x, c ∉ V := by
  by_contra! h
  have := Submodule.finrank_mono (show linearVanishing i x ≤ V from h)
  rw [finrank_linearVanishing] at this
  omega

/-- `n` independent linear forms vanish at most at one point of `X^an`. -/
theorem eq_of_le_linearVanishing [IsClosedImmersion i] {V : Submodule ℂ (Fin (n + 1) → ℂ)}
    (hV : Module.finrank ℂ V = n) {x y : analyticSpace X} (hx : V ≤ linearVanishing i x)
    (hy : V ≤ linearVanishing i y) : x = y := by
  have ex := Submodule.eq_of_le_of_finrank_eq hx (by rw [hV, finrank_linearVanishing])
  have ey := Submodule.eq_of_le_of_finrank_eq hy (by rw [hV, finrank_linearVanishing])
  exact eq_of_linearVanishing_eq i (ex.symm.trans ey)

end AnalyticGluing

end SGA.SGA1.ExposeXII
