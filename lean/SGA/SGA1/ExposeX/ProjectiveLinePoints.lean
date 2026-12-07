/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import SGA.Foundations.Formal.AmpleLiftProj
import SGA.Foundations.Topology.SurfaceTurns
import SGA.SGA1.ExposeXII.ProjectiveSpace
import SGA.SGA1.ExposeXII.Separated

/-!
# The complex points of the projective line

`ℙ¹(ℂ)`, the space of complex points of `Proj ℂ[x₀, x₁]`, is homeomorphic to the Riemann sphere
`OnePoint ℂ` (`projectiveLineHomeomorph`): the point with coordinate `z = x₁ / x₀` goes to `z`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.IndexedProjectiveSpace
  AlgebraicGeometry.AmpleLift MvPolynomial HomogeneousLocalization Topology
  OnePoint Complex

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXII ExposeXII.ProjectivePoints

attribute [local instance] projOver awayAlgebra SchemePoints.specOver

/-- The projective line over `ℂ`, as `Proj ℂ[x₀, x₁]`. -/
abbrev P1 : Scheme.{0} := Proj (grading Two.{0} ℂ)

/-- The point of the chart `D₊(xᵢ)` where the other coordinate is `z`. -/
def linePt (i : Two.{0}) (z : ℂ) : Points ℂ (Away (grading Two.{0} ℂ) (X i)) :=
  Points.ofAlgHom
    { ((aeval (R := ℂ) (fun _ : {j // j ≠ i} ↦ z)).toRingHom.comp
        (awayEquiv (R := ℂ) i (rfl : (X i : MvPolynomial Two.{0} ℂ) = X i)).toRingHom) with
      commutes' := fun c ↦ by
        change aeval (R := ℂ) (fun _ : {j // j ≠ i} ↦ z) (awayEquiv i rfl (awayC (X i) c)) = c
        rw [awayEquiv_awayC]
        simp }

lemma linePt_apply (i : Two.{0}) (z : ℂ) (y : Away (grading Two.{0} ℂ) (X i)) :
    linePt i z y = aeval (R := ℂ) (fun _ : {j // j ≠ i} ↦ z) (awayEquiv i rfl y) := rfl

lemma continuous_linePt (i : Two.{0}) : Continuous (linePt i) := by
  refine Points.continuous_iff.mpr fun y ↦ ?_
  simp only [linePt_apply]
  have h (q : MvPolynomial {j : Two.{0} // j ≠ i} ℂ) :
      Continuous fun z : ℂ ↦ aeval (R := ℂ) (fun _ : {j // j ≠ i} ↦ z) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      simp only [map_mul, aeval_X]
      exact hp.mul continuous_id
  exact h _

lemma linePt_coord {i j : Two.{0}} (hij : j ≠ i) (z : ℂ) : linePt i z (coord i j) = z := by
  have h : awayEquiv (R := ℂ) i (rfl : (X i : MvPolynomial Two.{0} ℂ) = X i) (coord i j) =
      X ⟨j, hij⟩ := by
    rw [awayEquiv_apply, ProjectivePoints.coord, awayX, awayDehomogenize_mk, dehomogenize_X_of_ne i hij]
  rw [linePt_apply, h, aeval_X]

/-- There are only two indices. -/
lemma eq_of_ne {i j j' : Two.{0}} (h : j ≠ i) (h' : j' ≠ i) : j = j' := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  obtain ⟨j'⟩ := j'
  rw [Ne, ULift.up.injEq] at h h'
  congr 1
  omega

/-- A point of a chart is determined by its coordinate. -/
lemma eq_linePt {i j : Two.{0}} (hij : j ≠ i) (χ : Points ℂ (Away (grading Two.{0} ℂ) (X i))) :
    χ = linePt i (χ (coord i j)) := by
  refine DFunLike.ext _ _ fun y ↦ ?_
  obtain ⟨q, rfl⟩ := surjective_aeval_coord (K := ℂ) i y
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes]
    exact (AlgHom.commutes χ a).trans (AlgHom.commutes (linePt i (χ (coord i j))) a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p l hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X]
    congr 1
    by_cases hl : l = i
    · subst hl
      rw [coord_self, map_one, map_one]
    · rw [eq_of_ne hl hij, linePt_coord hij]

/-- The point of `ℙ¹(ℂ)` with coordinate `z` in the chart `D₊(xᵢ)`. -/
def line (i : Two.{0}) (z : ℂ) : SchemePoints ℂ P1 := chart i (linePt i z)

lemma continuous_line (i : Two.{0}) : Continuous (line i) :=
  (continuous_chart i).comp (continuous_linePt i)

/-- A point of the chart `D₊(xᵢ)` with nonzero coordinate `xₖ / xᵢ` lies in the chart `D₊(xₖ)`. -/
lemma exists_chart_eq_chart {i k : Two.{0}} (χ : Points ℂ (Away (grading Two.{0} ℂ) (X i)))
    (hk0 : χ (coord i k) ≠ 0) :
    ∃ ψ : Points ℂ (Away (grading Two.{0} ℂ) (X k)), chart k ψ = chart i χ ∧
      χ (coord i k) * ψ (coord k i) = 1 := by
  have hXi : (X i : MvPolynomial Two.{0} ℂ) ∈ grading Two.{0} ℂ 1 := X_mem_grading i
  have hXk : (X k : MvPolynomial Two.{0} ℂ) ∈ grading Two.{0} ℂ 1 := X_mem_grading k
  let φik := awayMap (grading Two.{0} ℂ) hXk (rfl : X i * X k = X i * X k)
  let φki := awayMap (grading Two.{0} ℂ) hXi (mul_comm (X i) (X k))
  let := φik.toAlgebra
  have := Away.isLocalization_mul hXi hXk (rfl : X i * X k = X i * X k) one_ne_zero
  have helem : Away.isLocalizationElem hXi hXk = coord (K := ℂ) i k := by
    ext
    simp [ProjectivePoints.coord, awayX, Away.val_mk]
  have hu : IsUnit (χ.toRingHom (Away.isLocalizationElem hXi hXk)) := by
    rw [helem]
    exact hk0.isUnit
  let χ' : Away (grading Two.{0} ℂ) (X i * X k) →+* ℂ := IsLocalization.Away.lift _ hu
  have hχ' : χ'.comp φik = χ.toRingHom := IsLocalization.Away.lift_comp _ hu
  have hC (c : ℂ) : φki (awayC (X k) c) = φik (awayC (X i) c) := by
    simp only [φki, φik, awayC, RingHom.comp_apply, awayMap_fromZeroRingHom]
  let ψ : Points ℂ (Away (grading Two.{0} ℂ) (X k)) := Points.ofAlgHom
    { χ'.comp φki with
      commutes' := fun c ↦ by
        change χ' (φki (awayC (X k) c)) = c
        rw [hC, ← RingHom.comp_apply, hχ']
        exact χ.apply_algebraMap c }
  have hchart : chart k ψ = chart i χ := by
    apply SchemePoints.ext
    change Spec.map (CommRingCat.ofHom (χ'.comp φki)) ≫ awayι k =
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ awayι i
    rw [← hχ', CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc, awayι, awayι, Proj.SpecMap_awayMap_awayι,
      Proj.SpecMap_awayMap_awayι]
  refine ⟨ψ, hchart, ?_⟩
  have hrel := congrArg χ' (awayMap_coord (K := ℂ) i k i)
  rw [map_mul] at hrel
  have e (a) : χ' (φik a) = χ a := congr($hχ' a)
  change χ' (φik (coord i i)) = χ' (φik (coord i k)) * χ' (φki (coord k i)) at hrel
  rw [e, e, coord_self, map_one] at hrel
  exact hrel.symm

/-- Change of chart. -/
lemma line_eq_line {i j : Two.{0}} (hij : j ≠ i) {z : ℂ} (hz : z ≠ 0) :
    line i z = line j z⁻¹ := by
  obtain ⟨ψ, hψ, hmul⟩ := exists_chart_eq_chart (i := i) (k := j) (linePt i z)
    (by rwa [linePt_coord hij])
  rw [linePt_coord hij] at hmul
  have h1 : ψ (coord j i) = z⁻¹ := (eq_inv_of_mul_eq_one_right hmul)
  rw [eq_linePt hij.symm ψ, h1] at hψ
  exact hψ.symm

/-- The point of `ℙ¹(ℂ)` at infinity in the chart `D₊(x₀)`, `x₀ = 0`. -/
def lineMap (z : OnePoint ℂ) : SchemePoints ℂ P1 :=
  OnePoint.elim z (line Two.one 0) (line Two.zero)

lemma ne_one_zero : (Two.one : Two.{0}) ≠ Two.zero := by
  intro h
  exact absurd (congrArg ULift.down h) (by decide)

lemma lineMap_sphereInv (w : ℂ) : lineMap (sphereInv w) = line Two.one w := by
  by_cases hw : w = 0
  · subst hw
    simp [sphereInv, lineMap]
  · have h1 : sphereInv w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by simp [sphereInv, hw]
    rw [h1]
    change line Two.zero w⁻¹ = _
    rw [line_eq_line ne_one_zero (inv_ne_zero hw), inv_inv]

lemma continuous_lineMap : Continuous lineMap := by
  rw [continuous_iff_continuousAt]
  intro z
  induction z using OnePoint.rec with
  | infty =>
    -- near infinity, use the other chart
    have h1 : Continuous fun w : ↥(Metric.ball (0 : ℂ) (1 : ℝ)⁻¹) ↦ lineMap (sphereInv w) := by
      simp only [lineMap_sphereInv]
      exact (continuous_line _).comp continuous_subtype_val
    have h2 : Continuous fun z : inftyNhd 1 ↦ lineMap z := by
      have h3 : (fun z : inftyNhd 1 ↦ lineMap z) =
          (fun w : ↥(Metric.ball (0 : ℂ) (1 : ℝ)⁻¹) ↦ lineMap (sphereInv w)) ∘
            (inftyChart 1 one_pos) := by
        funext z
        have h4 := congrArg Subtype.val ((inftyChart 1 one_pos).symm_apply_apply z)
        exact congrArg lineMap h4.symm
      rw [h3]
      exact h1.comp (inftyChart 1 one_pos).continuous
    exact (continuousOn_iff_continuous_domRestrict.mpr h2).continuousAt
      ((isOpen_inftyNhd 1).mem_nhds (infty_mem_inftyNhd 1))
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact (continuous_line Two.zero).continuousAt

lemma chart_injective (i : Two.{0}) :
    Function.Injective (ProjectivePoints.chart (K := ℂ) (σ := Two.{0}) i) := by
  intro χ χ' h
  have h1 := congrArg Subtype.val (SchemePoints.map_injective (awayι i) h)
  have h2 : CommRingCat.ofHom χ.toRingHom = CommRingCat.ofHom χ'.toRingHom := Spec.map_injective h1
  exact DFunLike.ext _ _ fun y ↦ congrArg (fun φ ↦ φ.hom y) h2

lemma line_injective {i j : Two.{0}} (hij : j ≠ i) : Function.Injective (line i) := by
  intro z z' h
  have h1 := chart_injective i h
  rw [← linePt_coord hij z, h1, linePt_coord hij]

/-- The origins of the two charts are different points. -/
lemma line_zero_ne {i j : Two.{0}} (hij : j ≠ i) : line i 0 ≠ line j 0 := by
  intro h
  -- the origin of the chart `i` is not in the chart `j`
  have h1 : (line i 0).pt ∈ Proj.basicOpen (grading Two.{0} ℂ) (X j) := by
    rw [h, ← Proj.opensRange_awayι _ _ (X_mem_grading j) one_pos]
    exact ⟨_, rfl⟩
  let x : Spec (.of (Away (grading Two.{0} ℂ) (X i))) :=
    Spec.map (CommRingCat.ofHom (linePt i 0).toRingHom) (IsLocalRing.closedPoint ℂ)
  have h2 : x ∈ awayι (K := ℂ) i ⁻¹ᵁ Proj.basicOpen (grading Two.{0} ℂ) (X j) := h1
  rw [awayι, Proj.awayι_preimage_basicOpen _ (X_mem_grading i) one_pos (X_mem_grading j)
    one_pos] at h2
  have helem : Away.isLocalizationElem (X_mem_grading i) (X_mem_grading j) =
      ProjectivePoints.coord (K := ℂ) i j := by
    ext
    simp [ProjectivePoints.coord, awayX, Away.val_mk]
  rw [helem] at h2
  refine h2 ?_
  change linePt i 0 (ProjectivePoints.coord i j) ∈ IsLocalRing.maximalIdeal ℂ
  rw [linePt_coord hij]
  exact zero_mem _

lemma injective_lineMap : Function.Injective lineMap := by
  have key (z : ℂ) : line Two.one 0 ≠ line Two.zero z := by
    intro h
    by_cases hz : z = 0
    · subst hz
      exact line_zero_ne ne_one_zero.symm h
    · rw [line_eq_line ne_one_zero hz] at h
      exact inv_ne_zero hz (line_injective ne_one_zero.symm h).symm
  intro z z' h
  induction z using OnePoint.rec with
  | infty =>
    induction z' using OnePoint.rec with
    | infty => rfl
    | coe z' => exact absurd h (key z')
  | coe z =>
    induction z' using OnePoint.rec with
    | infty => exact absurd h.symm (key z)
    | coe z' => exact congrArg _ (line_injective ne_one_zero h)

lemma surjective_lineMap : Function.Surjective lineMap := by
  intro q
  obtain ⟨i, χ, rfl⟩ := exists_chart_eq q
  by_cases hi : i = Two.zero
  · subst hi
    refine ⟨((χ (coord Two.zero Two.one) : ℂ) : OnePoint ℂ), ?_⟩
    exact congrArg (chart Two.zero) (eq_linePt ne_one_zero χ).symm
  · have hi1 : i = Two.one := eq_of_ne hi ne_one_zero
    subst hi1
    refine ⟨sphereInv (χ (coord Two.one Two.zero)), ?_⟩
    rw [lineMap_sphereInv]
    exact congrArg (chart Two.one) (eq_linePt ne_one_zero.symm χ).symm

/-- `ℙ¹_ℂ → Spec ℂ` is separated and locally of finite type. -/
instance : T2Space (SchemePoints ℂ P1) := by
  have : IsSeparated (P1 ↘ Spec (.of ℂ)) := inferInstanceAs (IsSeparated (projToSpec Two.{0} ℂ))
  exact SchemePoints.t2Space ℂ P1

/-- **The Riemann sphere**: `ℙ¹(ℂ)` is homeomorphic to `OnePoint ℂ`, by the coordinate `x₁ / x₀`. -/
def projectiveLineHomeomorph : OnePoint ℂ ≃ₜ SchemePoints ℂ P1 :=
  (Equiv.ofBijective lineMap ⟨injective_lineMap, surjective_lineMap⟩).toHomeomorphOfIsInducing
    (continuous_lineMap.isClosedEmbedding injective_lineMap).isInducing

end SGA.SGA1.ExposeX
