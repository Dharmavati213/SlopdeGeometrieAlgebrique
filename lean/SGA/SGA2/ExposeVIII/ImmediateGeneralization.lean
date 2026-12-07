/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Stalk
import StacksFrontier.RingTheory.JacobsonPuncturedSpectrum.Basic
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PuncturedSpectrum.ComplementTopology

/-!
# SGA 2, Exposé VIII, 2.5: points of a dense open "following" a point of the complement

SGA 2 VIII.2.5: let `X` be locally noetherian, `Y ⊆ X` closed with dense complement `U`. Every
`y ∈ Y` has a generization `x ∈ U` which it *follows*: `y ∈ {x}‾` and `dim 𝒪_{{x}‾, y} = 1`.

SGA's proof picks `x ∈ U` over `y` with `dim 𝒪_{{x}‾, y}` minimal and observes that `{x}` is then
open in `Spec 𝒪_{{x}‾, y}`. Here the minimality argument is replaced by the Jacobson property
of punctured spectra ([Stacks, Tag 02IM]): the preimage of `U` in the punctured spectrum of
`𝒪_{X,y}` is a nonempty open, hence contains a closed point of the punctured spectrum, which
maps to an immediate generization of `y` in `U`. The dimension statement is then
`Stacks.Chow.ringKrullDim_pointClosureStalk_eq_one_of_isImmediateSpecialization`.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeVIII

variable {X : Scheme.{u}}

/-- SGA 2 VIII.2.5, in the form of an immediate specialization: if `X` is locally noetherian and
`U ⊆ X` is a dense open, every `y ∉ U` is an immediate specialization of some `x ∈ U`. -/
theorem exists_isImmediateSpecialization_of_dense [IsLocallyNoetherian X] (U : X.Opens)
    (hU : Dense (U : Set X)) {y : X} (hy : y ∉ U) :
    ∃ x ∈ U, IsImmediateSpecialization x y := by
  obtain ⟨x₀, hx₀U, hx₀y⟩ := Stacks.PuncturedSpectrum.exists_mem_open_specializes_of_mem_closure
    X U (hU.closure_eq ▸ Set.mem_univ y)
  let f := X.fromSpecStalk y
  have hemb : Topology.IsEmbedding f.base := f.isEmbedding
  have hfm : f (closedPoint (X.presheaf.stalk y)) = y := Scheme.fromSpecStalk_closedPoint
  obtain ⟨s₀, hs₀⟩ : x₀ ∈ Set.range f := by rw [Scheme.range_fromSpecStalk]; exact hx₀y
  let P : Set (PrimeSpectrum (X.presheaf.stalk y)) := {closedPoint (X.presheaf.stalk y)}ᶜ
  let W : Set P := {p | f p.1 ∈ U}
  have hWopen : IsOpen W := (U.isOpen.preimage f.continuous).preimage continuous_subtype_val
  have hs₀P : s₀ ∈ P := fun h => hy (by rw [← hfm, ← (Set.mem_singleton_iff.mp h), hs₀]; exact hx₀U)
  obtain ⟨q, hqW, hqcl⟩ := nonempty_inter_closedPoints (X := P) ⟨⟨s₀, hs₀P⟩, by
    change f s₀ ∈ U; rw [hs₀]; exact hx₀U⟩ hWopen.isLocallyClosed
  refine ⟨f q.1, hqW, ?_, fun h => hy (h ▸ hqW), fun z hqz hzy => ?_⟩
  · have h := (IsLocalRing.specializes_closedPoint q.1).map f.continuous
    rwa [hfm] at h
  · obtain ⟨s, rfl⟩ : z ∈ Set.range f := by rw [Scheme.range_fromSpecStalk]; exact hzy
    have hqs : q.1 ⤳ s := hemb.specializes_iff.mp hqz
    by_cases hsP : s ∈ P
    · left
      have hqs' : q ⤳ (⟨s, hsP⟩ : P) := (Topology.IsInducing.subtypeVal.specializes_iff).mp hqs
      have : (⟨s, hsP⟩ : P) = q := by
        have hmem : (⟨s, hsP⟩ : P) ∈ closure ({q} : Set P) := specializes_iff_mem_closure.mp hqs'
        rwa [(mem_closedPoints_iff.mp hqcl).closure_eq, Set.mem_singleton_iff] at hmem
      rw [← this]
    · right
      rw [show s = closedPoint (X.presheaf.stalk y) from not_not.mp hsP, hfm]

/-- **SGA 2 VIII.2.5.** Let `X` be locally noetherian and `Y ⊆ X` closed with dense complement
`U`. For every `y ∈ Y` there is `x ∈ U` which `y` follows: `y ∈ {x}‾` and
`dim 𝒪_{{x}‾, y} = 1`, `{x}‾` with its reduced structure. -/
theorem exists_ringKrullDim_pointClosureStalk_eq_one [IsLocallyNoetherian X] (U : X.Opens)
    (hU : Dense (U : Set X)) {y : X} (hy : y ∉ U) :
    ∃ x ∈ U, ∃ hxy : x ⤳ y, ringKrullDim ((Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({x} : Set X))).subscheme.presheaf.stalk
      ⟨y, specializes_iff_mem_closure.mp hxy⟩) = 1 := by
  obtain ⟨x, hxU, himm⟩ := exists_isImmediateSpecialization_of_dense U hU hy
  exact ⟨x, hxU, himm.1,
    Stacks.Chow.ringKrullDim_pointClosureStalk_eq_one_of_isImmediateSpecialization himm.1 himm⟩

end SGA.SGA2.ExposeVIII
