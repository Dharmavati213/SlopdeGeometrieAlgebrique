/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.HironakaConjugatePoints
import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.FibreAmple
import StacksFrontier.AlgebraicGeometry.ProjAmple.Basic

/-!
# SGA 1, Exposé VIII.7.10: a point of Hironaka's threefold over `P`, and its image by the symmetry

Let `V ⟶ ℙ³` be Hironaka's threefold, with its symmetry `s`. Over the complement of `Q`, the map `V ⟶ ℙ³` is projective. So two
points of `V` that do not lie over `Q` have a common affine neighbourhood (`exists_isAffineOpen_of_ne_pointQ`).

`HironakaConjugatePoints` gives a point `v` such that no affine open subset contains `v` and `s(v)`. So `v` or `s(v)` lies over
`Q`. The symmetry exchanges `P` and `Q`. So there is such a point `v` over `P` (`exists_point_over_pointP`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart

namespace SGA.SGA1.ExposeVIII

variable (k : Type u) [Field k]

/-- Two points of `ℙ³` other than `Q` have a common affine open neighbourhood that does not contain `Q`. -/
lemma exists_isAffineOpen_le_opensAwayQ (w w' : projectiveThreeSpace k) (hw : w ∈ opensAwayQ k) (hw' : w' ∈ opensAwayQ k) :
    ∃ U : (projectiveThreeSpace k).Opens, IsAffineOpen U ∧ w ∈ U ∧ w' ∈ U ∧ U ≤ opensAwayQ k := by
  obtain ⟨L, hL, hamp⟩ := Stacks.ProjAmple.exists_isAmple_proj_polyGrading k 3
  have : Stacks.Ample.IsInvertibleModule (projectiveThreeSpace k) L := hL
  have hamp' : Stacks.Ample.IsAmple (projectiveThreeSpace k) L :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple (projectiveThreeSpace k) L).2 hamp
  obtain ⟨U, hU, hE, hle⟩ := Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_le_of_ample L hamp'
    (E := {w, w'}) (Set.toFinite _) (opensAwayQ k) (by
      rintro x (rfl | rfl)
      · exact hw
      · exact hw')
  exact ⟨U, hU, hE (Or.inl rfl), hE (Or.inr rfl), hle⟩

/-- Two points of Hironaka's threefold that do not lie over `Q` have a common affine neighbourhood. -/
theorem exists_isAffineOpen_of_ne_pointQ (v v' : hironakaThreefold k) (hv : hironakaMorphism k v ∈ opensAwayQ k)
    (hv' : hironakaMorphism k v' ∈ opensAwayQ k) :
    ∃ U : (hironakaThreefold k).Opens, IsAffineOpen U ∧ v ∈ U ∧ v' ∈ U := by
  obtain ⟨M, hM, hwM, hwM', hle⟩ := exists_isAffineOpen_le_opensAwayQ k _ _ hv hv'
  -- the map `V ⟶ ℙ³` is projective over `M`
  obtain ⟨c, hc⟩ : ∃ c : M.toScheme ⟶ (opensAwayQ k).toScheme, c ≫ (opensAwayQ k).ι = M.ι :=
    ⟨(projectiveThreeSpace k).homOfLE hle, Scheme.homOfLE_ι _ _⟩
  have h₁ : IsPullback (pullback.fst c (towerAwayQ k)) (pullback.snd c (towerAwayQ k) ≫ ιAwayQ k) M.ι
      (hironakaMorphism k) := by
    rw [← hc]
    exact (IsPullback.of_hasPullback c (towerAwayQ k)).paste_vert (isPullback_awayQ k)
  have hproj : IsProjective (pullback.fst c (towerAwayQ k)) := IsProjective.pullback_fst c (isProjective_towerAwayQ k)
  obtain ⟨H, hH, hamp⟩ := hproj.isQuasiProjective.exists_isRelativelyAmple
  have hMaff : IsAffine M.toScheme := hM
  have : Stacks.Ample.IsInvertibleModule (pullback c (towerAwayQ k)) H := hH
  have hamp' : Stacks.Ample.IsAmple (pullback c (towerAwayQ k)) H :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple _ H).2
      (Scheme.Modules.isAmple_of_isRelativelyAmple (pullback.fst c (towerAwayQ k)) H hamp)
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback h₁ ⟨_, hwM⟩ v rfl
  obtain ⟨z', -, hz'⟩ := Scheme.exists_preimage_of_isPullback h₁ ⟨_, hwM'⟩ v' rfl
  obtain ⟨U, hU, hE⟩ := Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample H hamp'
    (E := {z, z'}) (Set.toFinite _)
  have hopen : IsOpenImmersion (pullback.snd c (towerAwayQ k) ≫ ιAwayQ k) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₁ inferInstance
  exact ⟨(pullback.snd c (towerAwayQ k) ≫ ιAwayQ k) ''ᵁ U, hU.image_of_isOpenImmersion _,
    ⟨z, hE (Or.inl rfl), hz⟩, ⟨z', hE (Or.inr rfl), hz'⟩⟩

/-- VIII.7.10: there is a point `v` of Hironaka's threefold over `P`, such that no affine open subset contains `v` and its image by
the symmetry. -/
theorem exists_point_over_pointP : ∃ v : hironakaThreefold k, hironakaMorphism k v = pointP k ∧
    ¬ ∃ U : (hironakaThreefold k).Opens, IsAffineOpen U ∧ v ∈ U ∧ swapThreefold k v ∈ U := by
  obtain ⟨L, g, e, he, j, s, hs, hj, hnot⟩ := exists_line_not_exists_isAffineOpen k
  let v : hironakaThreefold k := j (s (IsLocalRing.closedPoint k))
  have hv : ¬ ∃ U : (hironakaThreefold k).Opens, IsAffineOpen U ∧ v ∈ U ∧ swapThreefold k v ∈ U := hnot _
  have hswap (z : hironakaThreefold k) : hironakaMorphism k (swapThreefold k z) = swapMap k (hironakaMorphism k z) :=
    congr($(swapThreefold_comp k) z)
  have hss (z : hironakaThreefold k) : swapThreefold k (swapThreefold k z) = z :=
    congr($(swapThreefold_comp_swapThreefold k) z)
  by_cases h₁ : hironakaMorphism k v = pointQ k
  · refine ⟨swapThreefold k v, by rw [hswap, h₁, swapMap_pointQ], fun ⟨U, hU, hU₁, hU₂⟩ ↦ hv ⟨U, hU, ?_, hU₁⟩⟩
    rwa [hss] at hU₂
  · by_cases h₂ : hironakaMorphism k (swapThreefold k v) = pointQ k
    · refine ⟨v, swapMap_injective k ?_, hv⟩
      rw [← hswap, h₂, swapMap_pointP]
    · exact absurd (exists_isAffineOpen_of_ne_pointQ k v (swapThreefold k v) h₁ h₂) hv

end SGA.SGA1.ExposeVIII
