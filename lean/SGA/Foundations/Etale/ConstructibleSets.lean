/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/TorsionSheavesCurves/ConstructibleBigSiteIndependence.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleEmbedding.Sets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GlobalStratification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.InverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstructibleBigSiteIndependence

/-!
# Constructible étale sheaves of sets

Stacks defines a constructible étale sheaf of sets on `X` by means of one chosen big étale site
(`Stacks.EtaleCohomology.IsConstructibleEtaleSetSheaf`). Here:

* `Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_iff_of_contains`: any big étale site which
  contains `X` gives the same notion;
* `Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_inverseImage`: inverse images of
  constructible sheaves are constructible;
* `Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_iff_stratification`: if `X` is quasi-compact
  and quasi-separated, `F` is constructible if and only if `X` is cut into finitely many pieces on
  which `F` is locally constant with finite values.

The first two proofs are those of Stacks for abelian sheaves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

/-- Sheafification of presheaves of sets in the universe of the objects of the site. (Instance
search does not find this by itself when that universe is `u + 1`.) -/
theorem CategoryTheory.hasSheafify_type_succ {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J (Type (u + 1)) :=
  instHasSheafifyType.{u, u + 1} J

attribute [local instance 10000] CategoryTheory.hasSheafify_type_succ

namespace Stacks.EtaleCohomology

/-- Let `p : T → X` be a morphism in a big étale site, and `F` an étale sheaf of sets on `X`. The
inverse image of `F` on the bounded étale site of `T` is locally constant with finite values if and
only if the inverse image of `F` on mathlib's étale site of `T` is. -/
theorem isFiniteLocallyConstant_sheafPullback_sheafEquiv_set_iff (B : BigEtaleSite.{u})
    {X T : B.Scheme} (p : T ⟶ X) (F : Sheaf X.obj.smallEtaleTopology (Type (u + 1))) :
    ConstantSheaf.IsFiniteLocallyConstant (SmallEtale.topology B T.obj T.property)
        (((AlgebraicGeometry.smallEtaleBaseChange B p).sheafPullback (Type (u + 1))
          (SmallEtale.topology B X.obj X.property)
          (SmallEtale.topology B T.obj T.property)).obj
            ((SmallEtale.sheafEquiv B X.obj X.property (Type (u + 1))).inverse.obj F)) ↔
      ConstantSheaf.IsFiniteLocallyConstant T.obj.smallEtaleTopology
        ((smallEtaleInverseImage.{u, 0} (B.inclusion.map p)).obj F) := by
  let e := (SmallEtale.restrictionPullbackBaseChangeIso B (Type (u + 1)) p
    (smallEtaleInverseImageAdjunction.{u, 0} (B.inclusion.map p))
    (Functor.sheafAdjunctionContinuous _ _ _ _)).app F
  rw [SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite B T.obj T.property]
  exact ⟨fun h ↦ ConstantSheaf.isFiniteLocallyConstant_congr _ e (hF := h),
    fun h ↦ ConstantSheaf.isFiniteLocallyConstant_congr _ e.symm (hF := h)⟩

/-- A constructible sheaf of sets on one big étale site is constructible on any other. -/
theorem isConstructibleSetSheaf_of_contains {B B' : BigEtaleSite.{u}} {X : Scheme.{u}}
    (hX : B.Contains X) (hX' : B'.Contains X) (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (h : IsConstructibleSetSheaf B (B.obj X hX)
      ((SmallEtale.sheafEquiv B X hX (Type (u + 1))).inverse.obj F)) :
    IsConstructibleSetSheaf B' (B'.obj X hX')
      ((SmallEtale.sheafEquiv B' X hX' (Type (u + 1))).inverse.obj F) := by
  intro U
  obtain ⟨s, hs⟩ := h U
  have hmono : ∀ i, Mono (B.inclusion.map (s.inclusion i)) := fun i ↦ by
    have := s.isImmersion i
    infer_instance
  let piece : Fin s.n → B'.Scheme := fun i ↦ ⟨(s.piece i).obj,
    have := hmono i
    Scheme.size_lt_of_mono_of_isStrongPrelimit B'.cutoff_isStrongPrelimit
      (B.inclusion.map (s.inclusion i)) hX'⟩
  let s' : ConstructibleStratification B' (B'.obj X hX') U.1 :=
    { n := s.n
      piece := piece
      inclusion := fun i ↦ ObjectProperty.homMk (B.inclusion.map (s.inclusion i))
      isImmersion := s.isImmersion
      contained := s.contained
      constructible := s.constructible
      pairwise_disjoint := s.pairwise_disjoint
      covers := s.covers }
  refine ⟨s', fun i ↦ ?_⟩
  exact (isFiniteLocallyConstant_sheafPullback_sheafEquiv_set_iff B' (s'.inclusion i) F).2
    ((isFiniteLocallyConstant_sheafPullback_sheafEquiv_set_iff B (s.inclusion i) F).1 (hs i))

/-- "Constructible" can be tested on any big étale site which contains `X`. -/
theorem isConstructibleEtaleSetSheaf_iff_of_contains (B : BigEtaleSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔ IsConstructibleSetSheaf B (B.obj X hX)
      ((SmallEtale.sheafEquiv B X hX (Type (u + 1))).inverse.obj F) :=
  ⟨isConstructibleSetSheaf_of_contains _ hX F, isConstructibleSetSheaf_of_contains hX _ F⟩

/-- The same for two schemes in a fixed big étale site. -/
theorem isConstructibleSetSheaf_inverseImage (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)
    (F : Sheaf Y.obj.smallEtaleTopology (Type (u + 1)))
    (hF : IsConstructibleSetSheaf B Y
      ((SmallEtale.sheafEquiv B Y.obj Y.property (Type (u + 1))).inverse.obj F)) :
    IsConstructibleSetSheaf B X
      ((SmallEtale.sheafEquiv B X.obj X.property (Type (u + 1))).inverse.obj
        ((smallEtaleInverseImage.{u, 0} (B.inclusion.map f)).obj F)) := by
  have h := isConstructibleFiniteSheaf_pullback B f _ hF
  let e := (SmallEtale.restrictionPullbackBaseChangeIso B (Type (u + 1)) f
    (smallEtaleInverseImageAdjunction.{u, 0} (B.inclusion.map f))
    (Functor.sheafAdjunctionContinuous _ _ _ _)).app F
  intro U
  obtain ⟨s, hs⟩ := h U
  exact ⟨s, fun i ↦ ConstantSheaf.isFiniteLocallyConstant_congr _
    (((AlgebraicGeometry.smallEtaleBaseChange B (s.inclusion i)).sheafPullback
      (Type (u + 1)) (SmallEtale.topology B X.obj X.property)
      (SmallEtale.topology B (s.piece i).obj (s.piece i).property)).mapIso e) (hF := hs i)⟩

/-- The inverse image of a constructible étale sheaf of sets is constructible (Stacks 095G). -/
theorem isConstructibleEtaleSetSheaf_inverseImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology (Type (u + 1))) (hF : IsConstructibleEtaleSetSheaf F) :
    IsConstructibleEtaleSetSheaf ((smallEtaleInverseImage.{u, 0} f).obj F) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({X, Y} : Set Scheme.{u})
  have hX : B.Contains X := hB X (by simp)
  have hY : B.Contains Y := hB Y (by simp)
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hY] at hF
  rw [isConstructibleEtaleSetSheaf_iff_of_contains B hX]
  exact isConstructibleSetSheaf_inverseImage B
    (ObjectProperty.homMk f : B.obj X hX ⟶ B.obj Y hY) F hF

/-- Let `X` be quasi-compact and quasi-separated. An étale sheaf of sets `F` on `X` is constructible
if and only if `X` is the disjoint union of finitely many constructible subsets `j_i(T_i)`, where
`j_i : T_i → X` are immersions, such that all `j_i^* F` are locally constant with finite values
(Stacks 095E, 09YR). -/
theorem isConstructibleEtaleSetSheaf_iff_stratification {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔
      ∃ (n : ℕ) (T : Fin n → Scheme.{u}) (j : ∀ i, T i ⟶ X),
        (∀ i, IsImmersion (j i)) ∧ (∀ i, Topology.IsConstructible (Set.range (j i).base)) ∧
        (∀ i i', i ≠ i' → Disjoint (Set.range (j i).base) (Set.range (j i').base)) ∧
        ⋃ i, Set.range (j i).base = Set.univ ∧
        ∀ i, ConstantSheaf.IsFiniteLocallyConstant (T i).smallEtaleTopology
          ((smallEtaleInverseImage.{u, 0} (j i)).obj F) := by
  have hcons : ∀ W : Set X, Topology.IsConstructible ((⊤ : X.Opens).ι.base ⁻¹' W) ↔
      Topology.IsConstructible W := by
    intro W
    have hr : Set.range (⊤ : X.Opens).ι.base = Set.univ := by simp
    refine Topology.isConstructible_preimage_iff_of_isOpenEmbedding
      (⊤ : X.Opens).ι.isOpenEmbedding ?_ ?_
    · rw [hr]
      exact .univ
    · rw [hr]
      exact Set.subset_univ _
  constructor
  · intro hF
    let B := BigEtaleSite.containing X
    have hX : B.Contains X := BigEtaleSite.contains_containing X
    have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
    have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
    rw [isConstructibleEtaleSetSheaf_iff_of_contains B hX] at hF
    obtain ⟨s, hs⟩ := (isConstructibleFiniteSheaf_iff_exists_stratification B (B.obj X hX) _).1 hF
    exact ⟨s.n, fun i ↦ (s.piece i).obj, fun i ↦ B.inclusion.map (s.inclusion i), s.isImmersion,
      fun i ↦ (hcons _).1 (s.constructible i), s.pairwise_disjoint, s.covers.symm,
      fun i ↦ (isFiniteLocallyConstant_sheafPullback_sheafEquiv_set_iff B (s.inclusion i) F).1
        (hs i)⟩
  · rintro ⟨n, T, j, hj, hc, hd, hcov, hF⟩
    let B := BigEtaleSite.containing X
    have hX : B.Contains X := BigEtaleSite.contains_containing X
    have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
    have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
    rw [isConstructibleEtaleSetSheaf_iff_of_contains B hX]
    have hT : ∀ i, B.Contains (T i) := fun i ↦
      have : Mono (j i) := by
        have := hj i
        infer_instance
      Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit (j i) hX
    let s : ConstructibleStratification B (B.obj X hX) ⊤ :=
      { n := n
        piece := fun i ↦ B.obj (T i) (hT i)
        inclusion := fun i ↦ ObjectProperty.homMk (j i)
        isImmersion := hj
        contained := fun i ↦ Set.subset_univ _
        constructible := fun i ↦ (hcons _).2 (hc i)
        pairwise_disjoint := hd
        covers := hcov.symm }
    exact (isConstructibleFiniteSheaf_iff_exists_stratification B (B.obj X hX) _).2
      ⟨s, fun i ↦ (isFiniteLocallyConstant_sheafPullback_sheafEquiv_set_iff B
        (s.inclusion i) F).2 (hF i)⟩

end Stacks.EtaleCohomology
