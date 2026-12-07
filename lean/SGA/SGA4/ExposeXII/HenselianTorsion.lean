/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/AffineAnalogProper/TorsionEffacement.lean
-- They were changed for this repository.
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.Theorem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.LerayVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedFibreCohomologyRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CompositeCohomologyBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.InjectiveAcyclicityCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.PrimaryDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RightDerivedProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionEtaleCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveStatementsFilteredColimit

/-!
# SGA 4, Exposé XII, 5.5 (iii): torsion cohomology over a henselian local ring

Let `X` be proper over a henselian local ring `A`, and `X₀` the closed fibre. Then `H^q(X, F) → H^q(X₀, F|X₀)` is bijective for
every torsion abelian sheaf `F` and every `q` (`bijective_restriction_closedFibre`).

SGA passes to the strict localization and uses the Hochschild–Serre spectral sequence. Here we use Gabber's theorem for the
affine scheme `Spec A` (Stacks 09ZI), and the proper base change theorem. An injective sheaf of `ℤ/ℓ`-modules `J` on `X` has no
higher direct images on `Spec A`, so the same is true for `J|X₀` on the closed point, and `H^q(X₀, J|X₀) = H^q(Spec A, f_* J) = 0`
for `q > 0`. Then the usual shift of degrees applies.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open Stacks.EtaleCohomology Stacks.Cohomology.ZModSheaf

namespace SGA.SGA4.ExposeXII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] hasExt_sheaf_smallEtale_succ

/-- The category of abelian sheaves is a Grothendieck category; this fixes the universe. -/
local instance (priority := 2000) isGrothendieckAbelian_sheaf (Z : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  isGrothendieckAbelian_sheaf_smallEtale.{u, 0} Z

variable (A : Type u) [CommRing A] [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]

omit [HenselianLocalRing A] [IsProper f] in
/-- An injective sheaf of `ℤ/ℓ`-modules has no higher direct images. -/
lemma isZero_rightDerived_of_injective {ℓ : ℕ} (J : SheafOfModules.{u + 1} (zmodRingSheaf.{u + 1} X.smallEtaleTopology ℓ))
    [Injective J] (q : ℕ) (hq : 0 < q) :
    IsZero (((etaleAbelianDirectImage.{u, 0} f).rightDerived q).obj ((SheafOfModules.toSheaf _).obj J)) :=
  IsZero.of_iso
    (isZero_homology_etaleAbelianDerivedDirectImage_single_toSheaf_of_injective.{u, 0} f ℓ J q (by exact_mod_cast hq))
    (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
      (etaleAbelianDirectImage.{u, 0} f) (etaleAbelianDerivedDirectImage.{u, 0} f)
      (etaleAbelianDerivedDirectImageUnit.{u, 0} f)
      Stacks.DerivedFunctor.exists_quasiIso_isKInjective _ q).symm

/-- The restriction to the closed fibre of an injective sheaf of `ℤ/ℓ`-modules has no cohomology in positive degrees. -/
theorem subsingleton_H_closedFibre_of_injective {ℓ : ℕ} (hℓ : 0 < ℓ)
    (J : SheafOfModules.{u + 1} (zmodRingSheaf.{u + 1} X.smallEtaleTopology ℓ)) [Injective J] (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0}
      (closedFibreInclusion A f)).obj ((SheafOfModules.toSheaf _).obj J)) q) := by
  set G := (SheafOfModules.toSheaf _).obj J
  have hG : ℓ • 𝟙 G = 0 := nsmul_id_toSheaf_eq_zero.{u, u + 1} ℓ J
  have hT := torsionSheafProperty_of_nsmul_id_eq_zero G ℓ hℓ hG
  let i := closedFibreInclusion A f
  let f₀ := closedFibreProjection A f
  let s := residueFieldPoint A
  have hs : IsClosedImmersion s := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  -- base change
  let e (r : ℕ) := rightDerivedDirectImageProperBaseChangeIso f s i f₀ (isPullback_closedFibre A f) G hT r
  -- higher direct images vanish
  have hR (r : ℕ) (hr : 0 < r) : IsZero (((etaleAbelianDirectImage.{u, 0} f).rightDerived r).obj G) :=
    isZero_rightDerived_of_injective A f J r hr
  -- the direct image on `Spec A`
  have h0 {Y : Scheme.{u}} (M : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (hM : IsZero M) (r : ℕ) :
      Subsingleton (Sheaf.H.{u + 1} M r) := by
    exact subsingleton_of_forall_eq 0 fun x ↦ by
      have h₂ : Sheaf.H.map (𝟙 M) r x = x := by rw [Sheaf.H.map_apply, Abelian.Ext.comp_mk₀_id]
      rw [← h₂, hM.eq_of_src (𝟙 M) 0, Sheaf.H.map_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  have hA : Subsingleton (Sheaf.H.{u + 1, u + 1} ((etaleAbelianDirectImage.{u, u + 1} f).obj G) q) :=
    subsingleton_sheafH_etaleAbelianDirectImage_obj_of_subsingleton f G q (subsingleton_H_toSheaf_of_injective J q hq)
      fun p r hp _ ↦ h0 _ (hR p hp) r
  -- the closed point, by Gabber's theorem
  have hT' : Stacks.Torsion.torsionSheafProperty (Spec (.of A)).smallEtaleTopology
      ((etaleAbelianDirectImage.{u, 0} f).obj G) := by
    refine torsionSheafProperty_of_nsmul_id_eq_zero _ ℓ hℓ ?_
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hG, Functor.map_zero]
  have hb := etaleCohomologyRestrictionMap_bijective_of_henselianPair A (maximalIdeal A) (henselianPair_maximalIdeal A)
    ((etaleAbelianDirectImage.{u, 0} f).obj G) hT' q
  have hs₀ : Subsingleton (Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0} s).obj
      ((etaleAbelianDirectImage.{u, 0} f).obj G)) q) := hb.2.subsingleton
  refine LerayVanishing.subsingleton_sheafH_of_forall_rightDerived_etaleAbelianDirectImage.{u, 0} f₀ _ q fun r hr ↦ ?_
  obtain rfl | hr₀ := Nat.eq_zero_or_pos r
  · refine subsingleton_sheafH_iso ((etaleAbelianInverseImage.{u, 0} s).mapIso
      ((etaleAbelianDirectImage.{u, 0} f).rightDerivedZeroIsoSelf.symm.app G) ≪≫ e 0) (q - 0) ?_
    exact hs₀
  · exact h0 _ (IsZero.of_iso ((etaleAbelianInverseImage.{u, 0} s).map_isZero (hR r hr₀)) (e r).symm) _

/-- Restriction to the closed fibre is bijective on sheaves killed by an integer `ℓ > 0`. -/
theorem bijective_restriction_closedFibre_of_zsmul {ℓ : ℕ} (hℓ : 0 < ℓ) (q : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : (ℓ : ℤ) • 𝟙 F = 0) :
    Function.Bijective (etaleCohomologyRestrictionMap.{u, 0, u + 1} (closedFibreInclusion A f) F q) :=
  bijective_etaleCohomologyRestrictionMap_closedFibre_of_injective A f ℓ
    (fun J _ r hr ↦ subsingleton_H_closedFibre_of_injective A f hℓ J r hr) q F hF

/-- XII.5.5 (iii): let `X` be proper over a henselian local ring `A` and `X₀` its closed fibre. Then `H^q(X, F) → H^q(X₀, F|X₀)` is
bijective for every torsion abelian sheaf `F` on `X` and every `q`. -/
theorem bijective_restriction_closedFibre (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    Function.Bijective (etaleCohomologyRestrictionMap.{u, 0, u + 1} (closedFibreInclusion A f) F q) := by
  have hqc : QuasiCompact f := inferInstance
  have hsep : IsSeparated f := IsProper.toIsSeparated
  have hqs : QuasiSeparated f := IsSeparated.instQuasiSeparated f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).1 hqc
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace f).1 hqs
  have hp : IsProper (closedFibreProjection A f) := MorphismProperty.of_isPullback (isPullback_closedFibre A f) inferInstance
  have : CompactSpace (closedFibre A f) := (quasiCompact_iff_compactSpace (closedFibreProjection A f)).1 inferInstance
  have hsep₀ : IsSeparated (closedFibreProjection A f) := IsProper.toIsSeparated
  have : QuasiSeparatedSpace (closedFibre A f) :=
    (quasiSeparated_iff_quasiSeparatedSpace (closedFibreProjection A f)).1 (IsSeparated.instQuasiSeparated _)
  let := isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
  have : IsIso (Stacks.Torsion.torsionFiltrationDesc X.smallEtaleTopology F) :=
    Stacks.Torsion.isIso_torsionFiltrationDesc _ F hF
  have hc : IsColimit (Cocone.mk F (Stacks.Torsion.torsionFiltrationι X.smallEtaleTopology F)) :=
    IsColimit.ofIsoColimit (colimit.isColimit _)
      (Cocone.ext (asIso (Stacks.Torsion.torsionFiltrationDesc X.smallEtaleTopology F))
        (fun j ↦ Stacks.Torsion.ι_torsionFiltrationDesc _ F j))
  refine bijective_etaleCohomologyRestrictionMap_of_isColimit hc _ q (fun n ↦ ?_)
  exact etaleCohomologyRestrictionMap_bijective_of_nsmul_id_eq_zero (closedFibreInclusion A f)
    (fun p hp G hG r ↦ bijective_restriction_closedFibre_of_zsmul A f hp.pos r G (by rw [natCast_zsmul]; exact hG))
    (Nat.factorial n.down) (Nat.factorial_ne_zero _) _ (nsmul_id_kernel_eq_zero F _) q

end SGA.SGA4.ExposeXII
