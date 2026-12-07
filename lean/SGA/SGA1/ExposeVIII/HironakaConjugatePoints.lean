/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/Examples/HironakaNotProjective.lean
-- They were changed for this repository.
import SGA.SGA1.ExposeVIII.HironakaSymmetry
import SGA.SGA1.ExposeX.NormalCompleteLocalBase
import SGA.SGA1.ExposeXI.AbelianVarietyRigidity
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ProjectiveLineEulerBound
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SeparatedAffineComplement
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Picard.DivisorSheafDegree
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# SGA 1, Exposé VIII.7.10: two conjugate points of Hironaka's threefold lie in no common affine open subset

Let `V` be Hironaka's threefold, with its symmetry `s`. There is a projective line `L` in `V` with this property: the degrees
of a line bundle of `V` on `L` and on `s(L)` add up to `0` (`exists_curve`).

Let `x` be a point of `L`. Suppose that an affine open subset `U` contains `x` and `s(x)`. The complement of `U` is a Cartier
divisor, because `V` is regular. Its degrees on `L` and on `s(L)` are not negative, and their sum is `0`. So the divisor does
not meet `L`, and `L` lies in the affine scheme `U`. This is absurd (`not_exists_isAffineOpen`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart
open scoped Stacks.AlgebraicGeometry.AmpleLimit

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SGA.SGA1.ExposeVIII

variable (k : Type u) [Field k]

section Line

variable {k} {L V : Scheme.{u}} (g : L ⟶ Spec (.of k)) (e : L ≅ Proj (polyGrading k 1)) (he : e.hom ≫ projToSpecCoeff k 1 = g)
  (j : L ⟶ V) (D : V.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]

include he in
/-- Let `D` be a Cartier divisor of `V`, and `L` a projective line in `V` that does not lie in `D`. The Euler characteristic of
the line bundle of `D` on `L` is at least `1`. If it is `1`, then `D` does not meet `L`. -/
theorem one_le_eulerSum_and_disjoint (x : L) (hx : j x ∉ D.support) :
    1 ≤ eulerSum k g ((Scheme.Modules.pullback j).obj (Stacks.Divisors.invertibleSheaf' D)) ∧
      (eulerSum k g ((Scheme.Modules.pullback j).obj (Stacks.Divisors.invertibleSheaf' D)) = 1 →
        ∀ y : L, j y ∉ D.support) := by
  have hprop : IsProper g := isProper_of_iso_projectiveLine g e he
  have hcurve : IsCurve k g := isCurve_of_iso_projectiveLine g e he
  have hdim : topologicalKrullDim L ≤ 1 := (topologicalKrullDim_of_iso_projectiveLine e).le
  have hdef : Stacks.Divisors.IsPullbackDefined j D := by
    refine Stacks.Divisors.isPullbackDefined_of_isReduced j D inferInstance fun ξ hξ h ↦ ?_
    have hξ' : ξ = genericPoint L := by rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hξ
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at h
    have hcl : IsClosed (j ⁻¹' (D.support : Set V)) := D.support.isClosed.preimage j.continuous
    have hsub : closure {genericPoint L} ⊆ j ⁻¹' (D.support : Set V) :=
      hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 (hξ' ▸ h))
    rw [genericPoint_closure] at hsub
    exact hx (hsub (Set.mem_univ x))
  have hdef' : Stacks.Divisors.IsEffectiveCartierDivisor (D.comap j) := hdef
  have hinv : SheafOfModules.IsInvertible L.presheaf L.ringCatSheaf.2 (Stacks.Divisors.divisorSheaf (D.comap j)) :=
    Stacks.Divisors.isInvertible_divisorSheaf (D.comap j)
  have h₁ : eulerSum k g ((Scheme.Modules.pullback j).obj (Stacks.Divisors.invertibleSheaf' D)) =
      eulerSum k g (Stacks.Divisors.divisorSheaf (D.comap j)) :=
    eulerSum_congr k g (Stacks.Divisors.invertibleSheafPullbackIso j D)
  obtain ⟨d, hd, hdeg⟩ := exists_isFiniteLocallyFreeOfRank_divisorSubscheme_eq_invertibleCurveDegree k g hdim (D.comap j)
  have h₂ := eulerSum_eq_invertibleCurveDegree_add_eulerSum_unit k g hdim (Stacks.Divisors.divisorSheaf (D.comap j))
  rw [eulerSum_unit_of_iso_projectiveLine g e he, ← hdeg] at h₂
  rw [h₁, h₂]
  refine ⟨by omega, fun h y hy ↦ ?_⟩
  obtain rfl : d = 0 := by omega
  have hempty : IsEmpty (D.comap j).subscheme := Stacks.Morphisms.isEmpty_of_isFiniteLocallyFreeOfRank_zero
    ((D.comap j).subschemeι ≫ g)
  have hy' : y ∈ (D.comap j).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι] at hy'
  obtain ⟨z, -⟩ := hy'
  exact hempty.false z

end Line

/-- VIII.7.10: there is a projective line `L` in Hironaka's threefold with this property: for every line bundle of the threefold,
the Euler characteristics on `L` and on the image of `L` by the symmetry add up to `2`. So the degrees add up to `0`. -/
theorem exists_curve : ∃ (L : Scheme.{u}) (g : L ⟶ Spec (.of k)) (e : L ≅ Proj (polyGrading k 1))
    (_ : e.hom ≫ projToSpecCoeff k 1 = g) (j : L ⟶ hironakaThreefold k) (s : Spec (.of k) ⟶ L), s ≫ g = 𝟙 _ ∧
      Function.Injective j ∧ j ≫ hironakaMorphism k ≫ threeSpaceToSpec k = g ∧
      ∀ (H : (hironakaThreefold k).Modules)
        [SheafOfModules.IsInvertible (hironakaThreefold k).presheaf (hironakaThreefold k).ringCatSheaf.2 H],
        eulerSum k g ((Scheme.Modules.pullback j).obj H) +
          eulerSum k g ((Scheme.Modules.pullback (j ≫ swapThreefold k)).obj H) = 2 := by
  obtain ⟨ZO, qO, gO, sqO, IA, IB, hIAB, hpt, eA, heA, famI, famJ⟩ := Stacks.Examples.HironakaLocalModel.modelFacts k
  have sqP := sqO.paste_horiz (isPullback_towerToVP k).flip
  have hgO : IsProper gO := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsProper) sqP (isProper_hironakaMorphism k)
  -- the fibre over the point `P` is a closed subscheme
  have hpoint : IsClosedImmersion (modelKPoint k 0) := by
    have hsec : modelKPoint k 0 ≫ modelToSpec k = 𝟙 _ := by
      rw [modelKPoint, modelToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have e : (MvPolynomial.eval (0 : Fin 3 → k)).comp (algebraMap k (ModelRing k)) = RingHom.id k := by
        ext x
        simp
      rw [e]
      exact Spec.map_id _
    have : IsClosedImmersion (modelKPoint k 0 ≫ modelToSpec k) := by rw [hsec]; infer_instance
    exact IsClosedImmersion.of_comp (modelKPoint k 0) (modelToSpec k)
  have hqO : IsClosedImmersion qO :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sqO.flip hpoint
  have hVP : IsOpenImmersion (towerToVP k) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_towerToVP k) inferInstance
  refine ⟨IA.subscheme, IA.subschemeι ≫ gO, eA, heA, IA.subschemeι ≫ qO ≫ towerToVP k,
    inv ((IA ⊔ IB).subschemeι ≫ gO) ≫ Scheme.IdealSheafData.inclusion le_sup_left, ?_, ?_, ?_, fun H _ ↦ ?_⟩
  · rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι_assoc, IsIso.inv_hom_id]
  · have h : (IA.subschemeι ≫ qO ≫ towerToVP k : IA.subscheme → hironakaThreefold k) =
        towerToVP k ∘ qO ∘ IA.subschemeι := rfl
    rw [h]
    exact (towerToVP k).isOpenEmbedding.injective.comp (qO.isClosedEmbedding.injective.comp
      IA.subschemeι.isClosedEmbedding.injective)
  · have h1 : qO ≫ modelTower k = gO ≫ modelKPoint k 0 := sqO.w
    have h2 : modelKPoint k 0 ≫ modelToSpec k = 𝟙 _ := by
      rw [modelKPoint, modelToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have e : (MvPolynomial.eval (0 : Fin 3 → k)).comp (algebraMap k (ModelRing k)) = RingHom.id k := by
        ext x
        simp
      rw [e]
      exact Spec.map_id _
    have h3 : qO ≫ modelTower k ≫ modelToSpec k = gO := by
      rw [← Category.assoc, h1, Category.assoc, h2, Category.comp_id]
    simp only [Category.assoc]
    rw [← (isPullback_towerToVP k).w_assoc, chartP_threeSpaceToSpec]
    exact congrArg (IA.subschemeι ≫ ·) h3
  have e₁ : (IA.subschemeι ≫ qO ≫ towerToVP k) ≫ swapThreefold k = IA.subschemeι ≫ qO ≫ towerToVQ k := by
    simp only [Category.assoc, towerToVP_comp_swapThreefold]
  rw [e₁, eulerSum_pullback_comp, eulerSum_pullback_comp, eulerSum_pullback_pullback_comp, eulerSum_pullback_pullback_comp]
  -- the restrictions of `H` to the two copies of the model
  have hP : SheafOfModules.IsInvertible (modelSpace k).presheaf (modelSpace k).ringCatSheaf.2
      ((Scheme.Modules.pullback (towerToVP k)).obj H) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  have hQ : SheafOfModules.IsInvertible (modelSpace k).presheaf (modelSpace k).ringCatSheaf.2
      ((Scheme.Modules.pullback (towerToVQ k)).obj H) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  have : SheafOfModules.IsInvertible ZO.presheaf ZO.ringCatSheaf.2
      ((Scheme.Modules.pullback qO).obj ((Scheme.Modules.pullback (towerToVP k)).obj H)) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  have : SheafOfModules.IsInvertible ZO.presheaf ZO.ringCatSheaf.2
      ((Scheme.Modules.pullback qO).obj ((Scheme.Modules.pullback (towerToVQ k)).obj H)) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  have nP := EulerSumUnionTwist.eulerSum_add_one_of_inf_eq_bot_of_isIso_sup k gO
    ((Scheme.Modules.pullback qO).obj ((Scheme.Modules.pullback (towerToVP k)).obj H)) IA IB hIAB hpt
  have nQ := EulerSumUnionTwist.eulerSum_add_one_of_inf_eq_bot_of_isIso_sup k gO
    ((Scheme.Modules.pullback qO).obj ((Scheme.Modules.pullback (towerToVQ k)).obj H)) IA IB hIAB hpt
  have bP := eulerSum_pullback_comp k IB.subschemeι qO (IB.subschemeι ≫ gO)
    ((Scheme.Modules.pullback (towerToVP k)).obj H)
  have bQ := eulerSum_pullback_comp k IB.subschemeι qO (IB.subschemeι ≫ gO)
    ((Scheme.Modules.pullback (towerToVQ k)).obj H)
  have s₁ := IsPullback.of_hasPullback (modelTower k) (modelKPoint k ![0, 0, 1])
  have s₂ := IsPullback.of_hasPullback (modelTower k) (modelKPoint k ![1, 1, 0])
  have c₁ := famI ((Scheme.Modules.pullback (towerToVP k)).obj H) ![0, 0, 1] (by simp) (by simp) _ _ s₁
  have c₂ := famJ ((Scheme.Modules.pullback (towerToVQ k)).obj H) ![1, 1, 0] (by simp) (by simp) (by simp) _ _ s₂
  have c₃ := eulerSum_fibre_chartP_eq_chartQ k (modelKPoint_chartP_eq_chartQ_c₀ k) H _ _ s₁ _ _ s₂
  have d₁ := famJ ((Scheme.Modules.pullback (towerToVP k)).obj H) ![1, 1, 0] (by simp) (by simp) (by simp) _ _ s₂
  have d₂ := famI ((Scheme.Modules.pullback (towerToVQ k)).obj H) ![0, 0, 1] (by simp) (by simp) _ _ s₁
  have d₃ := eulerSum_fibre_chartP_eq_chartQ k (modelKPoint_chartP_eq_chartQ_d₀ k) H _ _ s₂ _ _ s₁
  omega

/-- VIII.7.10: there is a projective line `L` in Hironaka's threefold `V` such that no affine open subset of `V` contains a point
of `L` and its image by the symmetry of `V`. -/
theorem exists_line_not_exists_isAffineOpen : ∃ (L : Scheme.{u}) (g : L ⟶ Spec (.of k)) (e : L ≅ Proj (polyGrading k 1))
    (_ : e.hom ≫ projToSpecCoeff k 1 = g) (j : L ⟶ hironakaThreefold k) (s : Spec (.of k) ⟶ L), s ≫ g = 𝟙 _ ∧
      j ≫ hironakaMorphism k ≫ threeSpaceToSpec k = g ∧
      ∀ x : L, ¬ ∃ U : (hironakaThreefold k).Opens, IsAffineOpen U ∧ j x ∈ U ∧ swapThreefold k (j x) ∈ U := by
  obtain ⟨L, g, e, he, j, s, hs, hinj, hj, hsum⟩ := exists_curve k
  refine ⟨L, g, e, he, j, s, hs, hj, fun x ⟨U, hU, hx, hx'⟩ ↦ ?_⟩
  have hprop : IsProper (hironakaMorphism k) := isProper_hironakaMorphism k
  have hsm : Smooth (hironakaMorphism k ≫ threeSpaceToSpec k) := smooth_hironakaThreefold k
  have hprop' : IsProper (hironakaMorphism k ≫ threeSpaceToSpec k) := by
    have : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
    infer_instance
  have hnoeth : IsLocallyNoetherian (hironakaThreefold k) :=
    LocallyOfFiniteType.isLocallyNoetherian (hironakaMorphism k ≫ threeSpaceToSpec k)
  have hcomp : CompactSpace (hironakaThreefold k) :=
    QuasiCompact.compactSpace_of_compactSpace (hironakaMorphism k ≫ threeSpaceToSpec k)
  have hN : IsNoetherian (hironakaThreefold k) := { }
  have hsep : Scheme.IsSeparated (hironakaThreefold k) :=
    ⟨by
      rw [← terminal.comp_from (hironakaMorphism k ≫ threeSpaceToSpec k)]
      infer_instance⟩
  have hreg : ExposeX.IsRegularScheme (hironakaThreefold k) :=
    ExposeX.isRegularScheme_of_smooth k (hironakaMorphism k ≫ threeSpaceToSpec k)
  obtain ⟨D, hD, hUD⟩ := exists_effectiveCartierDivisor_compl_affineOpen_of_preirreducible (hironakaThreefold k) U hU
    ⟨_, hx⟩ fun y ↦ by
      have := hreg y
      exact IsRegularLocalRing.uniqueFactorizationMonoid _
  have hmem (y : hironakaThreefold k) : y ∈ U ↔ y ∉ D.support := by
    have h1 : y ∈ (U : Set (hironakaThreefold k)) ↔ y ∈ ((D.support : Set (hironakaThreefold k))ᶜ) := by rw [hUD]
    exact h1
  have hinv : SheafOfModules.IsInvertible (hironakaThreefold k).presheaf (hironakaThreefold k).ringCatSheaf.2
      (Stacks.Divisors.divisorSheaf D) := Stacks.Divisors.isInvertible_divisorSheaf D
  obtain ⟨a₁, a₂⟩ := one_le_eulerSum_and_disjoint g e he j D x ((hmem _).1 hx)
  obtain ⟨b₁, -⟩ := one_le_eulerSum_and_disjoint g e he (j ≫ swapThreefold k) D x ((hmem _).1 hx')
  have h2 := hsum (Stacks.Divisors.divisorSheaf D)
  have h3 : ∀ y : L, j y ∈ U := fun y ↦ (hmem _).2 (a₂ (by
    have b₁' : 1 ≤ eulerSum k g ((Scheme.Modules.pullback (j ≫ swapThreefold k)).obj (Stacks.Divisors.divisorSheaf D)) := b₁
    have a₁' : 1 ≤ eulerSum k g ((Scheme.Modules.pullback j).obj (Stacks.Divisors.divisorSheaf D)) := a₁
    have h4 : eulerSum k g ((Scheme.Modules.pullback j).obj (Stacks.Divisors.divisorSheaf D)) = 1 := by omega
    exact h4) y)
  -- the line lies in an affine scheme, so it is a point
  have hcurve : IsCurve k g := isCurve_of_iso_projectiveLine g e he
  have hpropL : IsProper g := isProper_of_iso_projectiveLine g e he
  have hrange : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h3 y
  have hUaff : IsAffine U.toScheme := hU
  let j' : L ⟶ U.toScheme := IsOpenImmersion.lift U.ι j hrange
  have hj' : j' ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hsub : Subsingleton L := ⟨fun y z ↦ hinj (by
    have h4 : j' y = j' z := ExposeXI.apply_eq_apply_of_isAffine g j' y z
    rw [← hj']
    exact congrArg U.ι h4)⟩
  have hdim := topologicalKrullDim_of_iso_projectiveLine e
  have hne : Nonempty L := ⟨x⟩
  have hdisc : DiscreteTopology L := ⟨Subsingleton.elim _ _⟩
  rw [topologicalKrullDim_eq_zero_of_discreteTopology_nonempty] at hdim
  exact absurd hdim (by decide)

end SGA.SGA1.ExposeVIII
