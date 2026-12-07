/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.ProjectiveSpaceSpec
import SGA.SGA1.ExposeVIII.HironakaSmooth
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageBaseChange

/-!
# SGA 1, Exposé VIII.7.10: the symmetry of the projective space that exchanges the two conics

Hironaka's threefold is made from two conics `C` and `D` in the projective space `ℙ³`, which meet in two points `P` and `Q`.
The map `[x₀ : x₁ : x₂ : x₃] ↦ [x₁ : x₀ : x₃ : x₂]` exchanges `P` and `Q`, and it exchanges `C` and `D`.

* `swapMap`: this map; `swapMap_comp_swapMap`: its square is the identity.
* `comap_idealSheafD_swapMap`, `comap_idealSheafC_swapMap`: it exchanges `C` and `D`.
* `chartP_comp_swapMap`: it exchanges the charts around `P` and `Q`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart
open HomogeneousLocalization (Away)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (homogeneousIdealSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SGA.SGA1.ExposeVIII

variable (k : Type u) [Field k]

/-- The permutation `0 ↔ 1`, `2 ↔ 3`. -/
def swapIndex : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

lemma swapIndex_swapIndex (i : Fin 4) : swapIndex (swapIndex i) = i := by
  revert i
  decide

/-- The substitution `X₀ ↔ X₁`, `X₂ ↔ X₃`. -/
noncomputable def swapHom : homogeneousSubmodule (Fin 4) k →+*ᵍ homogeneousSubmodule (Fin 4) k where
  toRingHom := (rename swapIndex).toRingHom
  map_mem hx := (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 hx).rename_isHomogeneous)

@[simp]
lemma swapHom_apply (p : MvPolynomial (Fin 4) k) : swapHom k p = rename swapIndex p := rfl

lemma irrelevant_le_map_swapHom : HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 4) k) ≤
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 4) k)).map (swapHom k) :=
  AlgebraicGeometry.IndexedProjectiveSpace.irrelevant_le_map_rename (R := k) swapIndex

/-- The map `[x₀ : x₁ : x₂ : x₃] ↦ [x₁ : x₀ : x₃ : x₂]` of the projective space. -/
noncomputable def swapMap : projectiveThreeSpace k ⟶ projectiveThreeSpace k :=
  Proj.map (swapHom k) (irrelevant_le_map_swapHom k)

lemma swapHom_comp_swapHom : (swapHom k).comp (swapHom k) = GradedRingHom.id _ :=
  GradedRingHom.ext fun p ↦ by
    have h : (swapIndex ∘ swapIndex : Fin 4 → Fin 4) = id := by decide
    simp [rename_rename, h]

lemma swapMap_comp_swapMap : swapMap k ≫ swapMap k = 𝟙 _ := by
  rw [swapMap, ← Proj.map_comp (swapHom k) (swapHom k) (irrelevant_le_map_swapHom k) (irrelevant_le_map_swapHom k)]
  convert Proj.map_id (𝒜 := homogeneousSubmodule (Fin 4) k) using 2
  exact swapHom_comp_swapHom k

instance : IsIso (swapMap k) := ⟨swapMap k, swapMap_comp_swapMap k, swapMap_comp_swapMap k⟩

/-- The standard charts, with their coordinates permuted, cover the projective space. -/
lemma iUnion_range_awayι_swap : ⋃ i : Fin 4, Set.range
    (Proj.awayι (homogeneousSubmodule (Fin 4) k) (swapHom k (X i)) ((swapHom k).2 (X_mem_one k i)) one_pos).base =
      Set.univ := by
  have h1 : ⨆ i : Fin 4, Proj.basicOpen (homogeneousSubmodule (Fin 4) k) (X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin 4) k) (fun i ↦ (X i : MvPolynomial (Fin 4) k))
      (AlgebraicGeometry.IndexedProjectiveSpace.irrelevant_le_span_X (Fin 4) k)
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ (⨆ i : Fin 4, Proj.basicOpen (homogeneousSubmodule (Fin 4) k) (X i)) := by
    rw [h1]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  refine Set.mem_iUnion.2 ⟨swapIndex i, ?_⟩
  have h2 : swapHom k (X (swapIndex i)) = X i := by
    rw [swapHom_apply, rename_X, swapIndex_swapIndex]
  have h4 : x ∈ (Proj.awayι (homogeneousSubmodule (Fin 4) k) (swapHom k (X (swapIndex i)))
      ((swapHom k).2 (X_mem_one k (swapIndex i))) one_pos).opensRange := by
    rw [Proj.opensRange_awayι, h2]
    exact hi
  exact h4

/-- The inverse image of the ideal sheaf of `v` under the swap is the ideal sheaf of the substituted polynomials. -/
lemma comap_swapMap_homogeneousIdealSheaf (𝔞 𝔟 : HomogeneousIdeal (homogeneousSubmodule (Fin 4) k)) {ι : Type*} [Finite ι]
    (v w : ι → MvPolynomial (Fin 4) k) (m : ι → ℕ) (hv : ∀ j, v j ∈ homogeneousSubmodule (Fin 4) k (m j • 1))
    (hw : ∀ j, w j ∈ homogeneousSubmodule (Fin 4) k (m j • 1)) (h𝔞 : 𝔞.toIdeal = Ideal.span (Set.range v))
    (h𝔟 : 𝔟.toIdeal = Ideal.span (Set.range w)) (hvw : ∀ j, rename swapIndex (v j) = w j) :
    (homogeneousIdealSheaf (homogeneousSubmodule (Fin 4) k) 𝔞).comap (swapMap k) =
      homogeneousIdealSheaf (homogeneousSubmodule (Fin 4) k) 𝔟 := by
  refine Stacks.GenericFlatness.idealSheafData_eq_of_comap_eq
    (fun i : Fin 4 ↦ Proj.awayι (homogeneousSubmodule (Fin 4) k) (swapHom k (X i)) ((swapHom k).2 (X_mem_one k i)) one_pos)
    (fun i ↦ inferInstance) (iUnion_range_awayι_swap k) fun i ↦ ?_
  have hmap : Proj.awayι (homogeneousSubmodule (Fin 4) k) (swapHom k (X i)) ((swapHom k).2 (X_mem_one k i)) one_pos ≫
      swapMap k = Spec.map (CommRingCat.ofHom (Away.map (swapHom k) (X i))) ≫
        Proj.awayι (homogeneousSubmodule (Fin 4) k) (X i) (X_mem_one k i) one_pos :=
    Proj.awayι_comp_map (swapHom k) (irrelevant_le_map_swapHom k) one_pos (X i) (X_mem_one k i)
  rw [← Scheme.IdealSheafData.comap_comp, hmap,
    comap_chart_homogeneousIdealSheaf _ 𝔞 (X_mem_one k i) one_pos v m hv h𝔞,
    comap_awayι_homogeneousIdealSheaf _ 𝔟 (f := swapHom k (X i)) ((swapHom k).2 (X_mem_one k i)) one_pos w m hw h𝔟]
  congr 3
  funext j
  rw [Away.map_mk]
  congr 1
  exact hvw j

/-- The swap exchanges the two conics. -/
theorem comap_idealSheafD_swapMap : (idealSheafD k).comap (swapMap k) = idealSheafC k :=
  comap_swapMap_homogeneousIdealSheaf k _ _ (generatorsD k) (generatorsC k) generatorDegrees (generatorsD_mem k)
    (generatorsC_mem k) (conicIdealD_eq_span_range k) (conicIdealC_eq_span_range k) fun j ↦ by
      fin_cases j <;> simp [generatorsC, generatorsD, swapIndex, Equiv.swap_apply_def, mul_comm]

/-- The swap exchanges the two conics. -/
theorem comap_idealSheafC_swapMap : (idealSheafC k).comap (swapMap k) = idealSheafD k :=
  comap_swapMap_homogeneousIdealSheaf k _ _ (generatorsC k) (generatorsD k) generatorDegrees (generatorsC_mem k)
    (generatorsD_mem k) (conicIdealC_eq_span_range k) (conicIdealD_eq_span_range k) fun j ↦ by
      fin_cases j <;> simp [generatorsC, generatorsD, swapIndex, Equiv.swap_apply_def, mul_comm]

/-- The coordinates of the chart around `P`. -/
noncomputable def coordP : MvPolynomial (Fin 4) k →+* ModelRing k :=
  (ofChartP k).toRingHom.comp (Stacks.AlgebraicGeometry.ProjPolyChart.setOneHom k 3 0)

/-- The coordinates of the chart around `Q`. -/
noncomputable def coordQ : MvPolynomial (Fin 4) k →+* ModelRing k :=
  (ofChartQ k).toRingHom.comp (Stacks.AlgebraicGeometry.ProjPolyChart.setOneHom k 3 1)

lemma coordP_X_zero : coordP k (X 0) = 1 := by simp [coordP, Stacks.AlgebraicGeometry.ProjPolyChart.setOneHom]

lemma coordQ_X_one : coordQ k (X 1) = 1 := by simp [coordQ, Stacks.AlgebraicGeometry.ProjPolyChart.setOneHom]

lemma isUnit_coordP : IsUnit (coordP k (X 0)) := by rw [coordP_X_zero]; exact isUnit_one

lemma isUnit_coordQ : IsUnit (coordQ k (X 1)) := by rw [coordQ_X_one]; exact isUnit_one

/-- The chart around `P`, given by its coordinates. -/
lemma chartP_eq_point : chartP k = Stacks.ProjPoint.point (homogeneousSubmodule (Fin 4) k) (coordP k) (X 0)
    (X_mem_one k 0) one_pos (isUnit_coordP k) := by
  rw [chartP, Stacks.ProjPoint.point]
  congr 3
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 4) k) (X_mem_one k 0) x
  have hunit : (isUnit_coordP k).unit = 1 := Units.ext (coordP_X_zero k)
  rw [Stacks.ProjPoint.awayEval_mk, hunit, inv_one, one_pow, Units.val_one, mul_one]
  exact chartRingEquivP_symm_mk k n a ha

/-- The chart around `Q`, given by its coordinates. -/
lemma chartQ_eq_point : chartQ k = Stacks.ProjPoint.point (homogeneousSubmodule (Fin 4) k) (coordQ k) (X 1)
    (X_mem_one k 1) one_pos (isUnit_coordQ k) := by
  rw [chartQ, Stacks.ProjPoint.point]
  congr 3
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 4) k) (X_mem_one k 1) x
  have hunit : (isUnit_coordQ k).unit = 1 := Units.ext (coordQ_X_one k)
  rw [Stacks.ProjPoint.awayEval_mk, hunit, inv_one, one_pow, Units.val_one, mul_one]
  exact chartRingEquivQ_symm_mk k n a ha

lemma coordP_comp_swapHom : (coordP k).comp (swapHom k : homogeneousSubmodule (Fin 4) k →+*ᵍ
    homogeneousSubmodule (Fin 4) k).toRingHom = coordQ k := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
  · simp [coordP, coordQ, swapHom, Stacks.AlgebraicGeometry.ProjPolyChart.setOneHom]
  · fin_cases i <;> simp [coordP, coordQ, swapHom, swapIndex, Equiv.swap_apply_def, ofChartP, ofChartQ,
      Stacks.AlgebraicGeometry.ProjPolyChart.setOneHom]

/-- The swap exchanges the charts around `P` and `Q`. -/
theorem chartP_comp_swapMap : chartP k ≫ swapMap k = chartQ k := by
  have hX : swapHom k (X 1) = X 0 := by rw [swapHom_apply, rename_X]; congr 1
  have hu : IsUnit (coordP k (swapHom k (X 1))) := by rw [hX]; exact isUnit_coordP k
  have hu' : IsUnit (((coordP k).comp (swapHom k).toRingHom) (X 1)) := hu
  have h₁ : chartP k = Stacks.ProjPoint.point (homogeneousSubmodule (Fin 4) k) (coordP k) (swapHom k (X 1))
      ((swapHom k).2 (X_mem_one k 1)) one_pos hu := by
    rw [chartP_eq_point]
    exact Stacks.ProjPoint.point_congr _ _ hX.symm _ _ _ _ _
  have h₂ : (Stacks.ProjPoint.awayEval (homogeneousSubmodule (Fin 4) k) (coordP k) (swapHom k (X 1)) hu).comp
      (Away.map (swapHom k) (X 1)) =
        Stacks.ProjPoint.awayEval (homogeneousSubmodule (Fin 4) k) ((coordP k).comp (swapHom k).toRingHom) (X 1) hu' := by
    ext x
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin 4) k) (X_mem_one k 1) x
    rw [RingHom.comp_apply, Away.map_mk, Stacks.ProjPoint.awayEval_mk, Stacks.ProjPoint.awayEval_mk]
    rfl
  have h₃ : chartP k ≫ swapMap k = Stacks.ProjPoint.point (homogeneousSubmodule (Fin 4) k)
      ((coordP k).comp (swapHom k).toRingHom) (X 1) (X_mem_one k 1) one_pos hu' := by
    rw [h₁, Stacks.ProjPoint.point, Category.assoc]
    refine (congrArg (Spec.map _ ≫ ·) (Proj.awayι_comp_map (swapHom k) (irrelevant_le_map_swapHom k) one_pos (X 1)
      (X_mem_one k 1))).trans ?_
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h₂, Stacks.ProjPoint.point]
  rw [h₃, chartQ_eq_point]
  exact Stacks.ProjPoint.point_congr_ringHom _ (coordP_comp_swapHom k) _ _ _ _ _

/-- The swap exchanges the charts around `P` and `Q`. -/
theorem chartQ_comp_swapMap : chartQ k ≫ swapMap k = chartP k := by
  rw [← chartP_comp_swapMap, Category.assoc, swapMap_comp_swapMap, Category.comp_id]

lemma swapMap_pointP : swapMap k (pointP k) = pointQ k := by
  rw [← chartP_origin, ← chartQ_origin, ← chartP_comp_swapMap]
  rfl

lemma swapMap_pointQ : swapMap k (pointQ k) = pointP k := by
  rw [← chartP_origin, ← chartQ_origin, ← chartQ_comp_swapMap]
  rfl

end SGA.SGA1.ExposeVIII
