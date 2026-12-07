/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.Depth
import SGA.SGA2.ExposeVII.CoherenceAvoidingDimension
import SGA.SGA2.ExposeVII.DepthCriteria
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# SGA 2, VII.1.1 is false as printed

SGA 2 VII.1.1 takes a closed subset `Y` of `X` and a module `G` with `ℰxtⁿ⁻¹(F, G) = 0` for all coherent `F` with support in `Y`.
It says that `ℰxtⁿ_Z(F, G) = ℋom(F, ℋⁿ_Y(G))` for all coherent `F` and all closed `Z` with `Z ∩ Supp(F) ⊆ Y`.

This is false for `n = 1`. Let `X` be the spectrum of a discrete valuation ring, `Y` its closed point and `G = 𝒪_X`. Take `F` with
support `Y`, and take for `Z` the empty set. The left side is zero, but the right side is not
(`exists_not_nonempty_iso_of_isDiscreteValuationRing`).

More generally, this happens for every coherent `G` that has depth `≥ 1` on `Y`, and not depth `≥ 2` everywhere on `Y`
(`not_forall_nonempty_iso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace IsLocalRing
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

section Empty

variable {X : Scheme.{u}}

/-- No module has nonzero sections with empty support. -/
theorem isZero_schemeGammaZ_bot (F : X.Modules) : IsZero ((schemeGammaZFunctor (⊥ : Closeds X)).obj F) := by
  refine schemeModule_isZero_of_stalk_subsingleton _ fun x ↦ ?_
  by_contra hx
  exact schemeModuleSupport_schemeGammaZ_subset (⊥ : Closeds X) F (not_subsingleton_iff_nontrivial.1 hx)

/-- The sheaves `ℰxtⁿ_Z(F, G)` are zero if `Z` is empty. -/
theorem isZero_schemeClosedExt_bot (F G : X.Modules) (n : ℕ) : IsZero ((schemeClosedExt F (⊥ : Closeds X) n).obj G) := by
  have h : ∀ M : X.Modules, IsZero ((schemeClosedHomFunctor F (⊥ : Closeds X)).obj M) := fun M ↦
    isZero_schemeGammaZ_bot _
  let I := injectiveResolution G
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj (schemeClosedHomFunctor F (⊥ : Closeds X)) n)
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  exact h _

end Empty

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- VII.1.1 fails for `n = 1` whenever the coherent module `G` has depth `≥ 1` on `Y`, and not depth `≥ 2` everywhere on `Y`: the
hypothesis of VII.1.1 holds, but for some coherent `F`, and for `Z` empty, `ℰxt¹_Z(F, G)` is not `ℋom(F, ℋ¹_Y(G))`. -/
theorem not_forall_nonempty_iso (Y : Closeds X) (G : X.Modules) [G.IsFinitePresentation]
    (h1 : ∀ x : X, x ∈ Y → ((1 : ℕ) : ℕ∞) ≤ ExposeIII.moduleStalkDepth G x)
    (h2 : ¬ ∀ x : X, x ∈ Y → ((2 : ℕ) : ℕ∞) ≤ ExposeIII.moduleStalkDepth G x) :
    (∀ F : X.Modules, F.IsFinitePresentation → schemeModuleSupport F ⊆ Y → IsZero ((schemeExt F 0).obj G)) ∧
      ∃ (F : X.Modules) (_ : F.IsFinitePresentation) (Z : Closeds X), (Z : Set X) ∩ schemeModuleSupport F ⊆ Y ∧
        ¬ Nonempty ((schemeClosedExt F Z 1).obj G ≅ (schemeHomFunctor F).obj ((schemeLocalCohomology Y 1).obj G)) := by
  have hcoh : SheafOfModules.IsCoherent G := (isCoherent_iff_isFinitePresentation G).mpr ‹_›
  have hq : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  have h1' := (isZero_schemeLocalCohomology_iff_depth G Y 1).2 h1
  have hext := ((depth_tfae_sheafExt G Y 1).out 1 2).1 h1
  refine ⟨fun F hF hS ↦ hext F hF hS 0 one_pos, ?_⟩
  obtain ⟨F, hF, hS⟩ := exists_coherent_support_eq Y
  refine ⟨F, hF, ⊥, by simp, ?_⟩
  rintro ⟨e⟩
  -- then `ℋom(F, ℋ¹_Y(G))` is zero, so `ℋ¹_Y(G)` is zero
  have hzero := (isZero_schemeClosedExt_bot F G 1).of_iso e.symm
  have hY : IsZero ((schemeClosedExt F Y 1).obj G) :=
    hzero.of_iso (closedExtIsoHomLocalCohomology Y G 1 h1' F Y rfl)
  have hloc := isZero_schemeLocalCohomology_of_isZero_closedExt Y G 1 h1' F Y
    (by rw [hS, Set.inter_self]) hY
  refine h2 ((isZero_schemeLocalCohomology_iff_depth G Y 2).1 fun i hi ↦ ?_)
  interval_cases i
  · exact h1' 0 one_pos
  · exact hloc

/-- The counterexample of SGA 2 VII.1.1 with a discrete valuation ring `A`: let `X = Spec A`, let `Y` be its closed point, and `G = 𝒪_X`.
Then `ℋom(F, G) = 0` for all coherent `F` with support in `Y`. But there are a coherent `F` and a closed `Z` with `Z ∩ Supp(F) ⊆ Y`
such that `ℰxt¹_Z(F, G)` is not isomorphic to `ℋom(F, ℋ¹_Y(G))`. -/
theorem exists_not_nonempty_iso_of_isDiscreteValuationRing (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] :
    let X := Spec (.of A)
    let G : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let Y : Closeds X := ⟨{closedPoint A}, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (maximalIdeal.isMaximal A)⟩
    (∀ F : X.Modules, F.IsFinitePresentation → schemeModuleSupport F ⊆ Y → IsZero ((schemeExt F 0).obj G)) ∧
      ∃ (F : X.Modules) (_ : F.IsFinitePresentation) (Z : Closeds X), (Z : Set X) ∩ schemeModuleSupport F ⊆ Y ∧
        ¬ Nonempty ((schemeClosedExt F Z 1).obj G ≅ (schemeHomFunctor F).obj ((schemeLocalCohomology Y 1).obj G)) := by
  intro X G Y
  have : IsLocallyNoetherian X := isLocallyNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing A))
  have : G.IsFinitePresentation := (isCoherent_iff_isFinitePresentation _).mp
    (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X)
  let x : X := closedPoint A
  let R := X.presheaf.stalk x
  have : IsIntegral X := inferInstanceAs (IsIntegral (Spec (.of A)))
  have hdim : ringKrullDim R = 1 := by
    let _ : Algebra A R := StructureSheaf.stalkAlgebra A (closedPoint A)
    have : IsLocalization.AtPrime R (closedPoint A).asIdeal := StructureSheaf.IsLocalization.to_stalk A (closedPoint A)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (closedPoint A).asIdeal R]
    have h1 : ((maximalIdeal A).height : WithBot ℕ∞) = ringKrullDim A := maximalIdeal_height_eq_ringKrullDim
    exact h1.trans (IsDiscreteValuationRing.ringKrullDim_eq_one A)
  have hle : (maximalIdeal R).depth R ≤ 1 := by
    have h := depth_le_ringKrullDim (R := R) (M := R)
    rw [hdim] at h
    exact_mod_cast h
  have hge : 1 ≤ (maximalIdeal R).depth R := by
    rw [Ideal.one_le_depth_iff]
    have hne : maximalIdeal R ≠ ⊥ := fun h0 ↦ by
      have hf : IsField R := isField_iff_maximalIdeal_eq.2 h0
      have h1 := ringKrullDim_eq_zero_of_isField hf
      rw [hdim] at h1
      exact one_ne_zero h1
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨a, ha, fun b c hbc ↦ mul_left_cancel₀ ha0 hbc⟩
  have hdepth : (maximalIdeal R).depth R = ExposeIII.moduleStalkDepth G x := by
    refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
    rw [Ideal.depth_eq_sga2Depth]
    exact ⟨le_depth_of_iso _ (unitStalkIso X x) n, le_depth_of_iso _ (unitStalkIso X x).symm n⟩
  refine not_forall_nonempty_iso Y G (fun y hy ↦ ?_) fun h ↦ ?_
  · have hyx : y = x := hy
    rw [hyx, ← hdepth]
    exact_mod_cast hge
  · have h2 := h x rfl
    rw [← hdepth] at h2
    have h3 : ((2 : ℕ) : ℕ∞) ≤ 1 := h2.trans hle
    exact absurd h3 (by decide)

end SGA.SGA2.ExposeVII
