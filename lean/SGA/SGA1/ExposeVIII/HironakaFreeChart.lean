/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.KrullDimension.Polynomial
import SGA.Foundations.Dimension.FiniteType
import SGA.SGA1.ExposeI.Permanence
import SGA.SGA1.ExposeVIII.FreeInvolution
import SGA.SGA1.ExposeVIII.HironakaPointPairs
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Scheme.SpecStalkHeight

/-!
# SGA 1, Exposé VIII.7.10: an affine part of `ℙ³` where the symmetry is free

The symmetry `[x₀ : x₁ : x₂ : x₃] ↦ [x₁ : x₀ : x₃ : x₂]` of `ℙ³` exchanges the points `P` and `Q`.

* `exists_isAffine_free_pointP`: there is a stable affine open neighbourhood of `P` and `Q` where the symmetry is free.
* `isRegularLocalRing_stalk_pointP`, `ringKrullDim_stalk_pointP`: the local ring of `ℙ³` at `P` is regular, of dimension `3`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart

namespace SGA.SGA1.ExposeVIII

variable (k : Type u) [Field k]

/-- The points `P` and `Q` have a common affine open neighbourhood. -/
lemma exists_isAffineOpen_pointP_pointQ : ∃ U : (projectiveThreeSpace k).Opens, IsAffineOpen U ∧ pointP k ∈ U ∧ pointQ k ∈ U := by
  obtain ⟨L, hL, hamp⟩ := Stacks.ProjAmple.exists_isAmple_proj_polyGrading k 3
  have : Stacks.Ample.IsInvertibleModule (projectiveThreeSpace k) L := hL
  have hamp' : Stacks.Ample.IsAmple (projectiveThreeSpace k) L :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple (projectiveThreeSpace k) L).2 hamp
  obtain ⟨U, hU, hE⟩ := Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L hamp'
    (E := {pointP k, pointQ k}) (Set.toFinite _)
  exact ⟨U, hU, hE (Or.inl rfl), hE (Or.inr rfl)⟩

instance isSeparated_projectiveThreeSpace : (projectiveThreeSpace k).IsSeparated :=
  ⟨by
    have : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
    rw [← terminal.comp_from (threeSpaceToSpec k)]
    infer_instance⟩

/-- VIII.7.10: an affine open neighbourhood of `P` and `Q`, stable under the symmetry of `ℙ³`, with a function `u` such that
`s(u) - u` is invertible. -/
theorem exists_isAffine_free_pointP : ∃ (W₁ : Scheme.{u}) (j : W₁ ⟶ projectiveThreeSpace k) (s₁ : W₁ ⟶ W₁) (x : W₁),
    IsAffine W₁ ∧ IsOpenImmersion j ∧ s₁ ≫ j = j ≫ swapMap k ∧ s₁ ≫ s₁ = 𝟙 W₁ ∧ j x = pointP k ∧
      ∃ v : Γ(W₁, ⊤), IsUnit (s₁.appTop v - v) := by
  obtain ⟨U, hU, hP, hQ⟩ := exists_isAffineOpen_pointP_pointQ k
  let W : (projectiveThreeSpace k).Opens := U ⊓ swapMap k ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.inf (hU.preimage_of_isIso (swapMap k))
  have hWaff : IsAffine W.toScheme := hW
  have hss (z : projectiveThreeSpace k) : swapMap k (swapMap k z) = z := congr($(swapMap_comp_swapMap k) z)
  have hPW : pointP k ∈ W := ⟨hP, by
    change swapMap k (pointP k) ∈ U
    rwa [swapMap_pointP]⟩
  have hrange : Set.range (W.ι ≫ swapMap k) ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨z.2.2, ?_⟩
    change swapMap k (swapMap k z.1) ∈ U
    rw [hss]
    exact z.2.1
  let s : W.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι (W.ι ≫ swapMap k) hrange
  have hs : s ≫ W.ι = W.ι ≫ swapMap k := IsOpenImmersion.lift_fac _ _ _
  have hs' : s ≫ s = 𝟙 W.toScheme := by
    rw [← cancel_mono W.ι, Category.assoc, hs, ← Category.assoc, hs, Category.assoc, swapMap_comp_swapMap,
      Category.comp_id, Category.id_comp]
  let P : W.toScheme := ⟨pointP k, hPW⟩
  have hPcl : IsClosed {P} := by
    have h : IsClosed (W.ι ⁻¹' {pointP k}) := (isClosed_singleton_pointP k).preimage W.ι.continuous
    have e : W.ι ⁻¹' {pointP k} = {P} := by
      ext z
      exact (Subtype.ext_iff (a1 := z) (a2 := P)).symm
    rwa [e] at h
  have hne : s P ≠ P := by
    intro h
    have e₁ : W.ι (s P) = swapMap k (pointP k) := congr($hs P)
    rw [h, swapMap_pointP] at e₁
    exact pointP_ne_pointQ k e₁
  obtain ⟨W₁, j, s₁, x, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_isAffine_free hs' P hPcl hne
  refine ⟨W₁, j ≫ W.ι, s₁, x, h₁, inferInstance, ?_, h₄, ?_, h₆⟩
  · rw [← Category.assoc, h₃, Category.assoc, hs, Category.assoc]
  · exact congrArg W.ι h₅

instance isLocallyNoetherian_projectiveThreeSpace : IsLocallyNoetherian (projectiveThreeSpace k) :=
  have : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  LocallyOfFiniteType.isLocallyNoetherian (threeSpaceToSpec k)

/-- The local ring of `ℙ³` at `P` is regular. -/
lemma isRegularLocalRing_stalk_pointP : IsRegularLocalRing ((projectiveThreeSpace k).presheaf.stalk (pointP k)) := by
  have : Smooth (threeSpaceToSpec k) := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 3
  exact ExposeX.isRegularScheme_of_smooth k (threeSpaceToSpec k) (pointP k)

/-- The local ring of `ℙ³` at `P` has dimension `3`. -/
lemma ringKrullDim_stalk_pointP : ringKrullDim ((projectiveThreeSpace k).presheaf.stalk (pointP k)) = 3 := by
  have h₁ := AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale (chartP k) (origin k)
  rw [chartP_origin] at h₁
  rw [← h₁]
  have hcl : IsClosed {origin k} := by
    have h : IsClosed (chartP k ⁻¹' {pointP k}) := (isClosed_singleton_pointP k).preimage (chartP k).continuous
    have e : chartP k ⁻¹' {pointP k} = {origin k} := by
      ext z
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, ← chartP_origin,
        (chartP k).isOpenEmbedding.injective.eq_iff]
    rwa [e] at h
  have hmax : (PrimeSpectrum.asIdeal (R := ModelRing k) (origin k)).IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := ModelRing k) (origin k)).1 hcl
  have h₂ : ringKrullDim ((Spec (.of (ModelRing k))).presheaf.stalk (origin k)) =
      (PrimeSpectrum.asIdeal (R := ModelRing k) (origin k)).height :=
    AlgebraicGeometry.ringKrullDim_stalk_spec (.of (ModelRing k)) (origin k)
  have h₃ : ((PrimeSpectrum.asIdeal (R := ModelRing k) (origin k)).height : WithBot ℕ∞) = ringKrullDim (ModelRing k) :=
    Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k _
  rw [h₂, h₃, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  rfl

end SGA.SGA1.ExposeVIII
