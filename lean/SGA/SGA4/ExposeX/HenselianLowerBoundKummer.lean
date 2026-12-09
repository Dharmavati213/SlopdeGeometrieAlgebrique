/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianLowerBoundClosedPoint
import SGA.Foundations.Etale.KummerDiscreteValuationInverseImage

/-!
# SGA 4 X 2.2, the lower bound from a nonzero `H^c(k, ℤ/ℓ)`

Let `A` be a henselian discrete valuation ring with fraction field `K`, residue field `k`, and
`ℓ > 0` invertible in `A`. Let `j : Spec K ⟶ Spec A` and `i : Spec k ⟶ Spec A`.

`le_etaleCohomologicalDimensionAt_of_nontrivial_sheafH_torsionConstantSheaf`: if `cd_ℓ k ≤ c` and
`H^c(Spec k, ℤ/ℓ) ≠ 0`, then `cd_ℓ K ≥ c + 1`.

Proof: take `F = μ_ℓ` on `Spec K` in
`le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one`. The class of a
uniformizer identifies `i^*R¹j_*μ_ℓ` with `ℤ/ℓ` on `Spec k`
(`isIso_etaleAbelianInverseImage_map_torsionSectionSheafHom_localKummerClass`, SGA 4 X (2.2.2)), so
the nonvanishing asked there is `H^c(Spec k, ℤ/ℓ) ≠ 0`.

This is step 3 of the plan in the log of sga4-39. It is SGA's argument read on sheaves: SGA computes
`H^c(k, H¹(I, μ_ℓ)) = H^c(k, ℤ/ℓ)` for the inertia group `I`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity IsLocalRing

namespace SGA.SGA4.ExposeX

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A]

/-- If `cd_ℓ X ≤ c` and some sheaf killed by `ℓ` has `H^c ≠ 0`, then `cd_ℓ X = c`. -/
theorem etaleCohomologicalDimensionAt_eq_of_nontrivial {X : Scheme.{u}} {ℓ c : ℕ}
    (hc : etaleCohomologicalDimensionAt ℓ X ≤ c)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ℓ • 𝟙 F = 0)
    (h : Nontrivial (Sheaf.H.{u + 1} F c)) : etaleCohomologicalDimensionAt ℓ X = c := by
  refine le_antisymm hc (not_lt.1 fun hlt ↦ not_subsingleton_iff_nontrivial.2 h ?_)
  refine isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ) (X := X) 1 F ?_ c ?_
  · rw [pow_one]
    exact (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero F).2 hF
  · exact_mod_cast hlt

/-- The constant sheaf `ℤ/ℓ` is killed by `ℓ`. -/
theorem nsmul_id_torsionConstantSheaf (X : Scheme.{u}) (ℓ : ℕ) :
    ℓ • 𝟙 (torsionConstantSheaf X ℓ) = 0 := by
  have h0 : ℓ • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) = 0 := by
    ext x
    exact congrArg ULift.down (show ℓ • x = 0 from ULift.ext _ _ (by simp))
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h0, Functor.map_zero]

/-- SGA 4 X 2.2, the inequality `cd_ℓ K ≥ c + 1`, from a nonzero `H^c(k, ℤ/ℓ)`. Let `A` be a
henselian discrete valuation ring with fraction field `K = κ(0)` and residue field `k`, and let
`ℓ > 0` be invertible in `A`. If `cd_ℓ k ≤ c` and `H^c(Spec k, ℤ/ℓ) ≠ 0`, then `cd_ℓ K ≥ c + 1`.

How this differs from SGA: the nonvanishing of `H^c(k, ℤ/ℓ)` is a hypothesis. SGA gets it from a
finite separable extension of `k` (`le_etaleCohomologicalDimensionAt_fractionField` does this step).
-/
theorem le_etaleCohomologicalDimensionAt_of_nontrivial_sheafH_torsionConstantSheaf
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hℓ : IsUnit (ℓ : A)) {c : ℕ}
    (hc : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) ≤ c)
    (h : Nontrivial
      (Sheaf.H.{u + 1} (torsionConstantSheaf (Spec (.of (A ⧸ maximalIdeal A))) ℓ) c)) :
    ((c + 1 : ℕ) : ℕ∞) ≤
      etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal A).ResidueField)) := by
  have : NeZero ℓ := ⟨hℓ0⟩
  have hc' : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) = c :=
    etaleCohomologicalDimensionAt_eq_of_nontrivial hc _ (nsmul_id_torsionConstantSheaf _ ℓ) h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have := isOpenImmersion_spec_algebraMap_residueField_bot A
  set i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))
  set j := Spec.map (CommRingCat.ofHom (algebraMap A (⊥ : Ideal A).ResidueField))
  have hσ := isIso_etaleAbelianInverseImage_map_torsionSectionSheafHom_localKummerClass A hℓ0 hℓ hπ
  -- `ℤ/ℓ ≅ i^*(ℤ/ℓ) ≅ i^*R¹j_*μ_ℓ` on `Spec k`
  let e := ((etaleAbelianInverseImageConstantIso.{u, 0} i).app
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))).symm ≪≫ @asIso _ _ _ _ _ hσ
  refine le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one A
    (IsDiscreteValuationRing.ringKrullDim_eq_one A).le hℓ hc' 1
    (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} _ ℓ) ?_ ?_
  · rw [pow_one]
    exact (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2
      (Stacks.Kummer.nsmul_id_rootsOfUnitySheaf_univ _ ℓ)
  · exact ((Sheaf.functorH _ c).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr.1 h

end SGA.SGA4.ExposeX
