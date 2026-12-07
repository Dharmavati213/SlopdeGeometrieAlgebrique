/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModelBridges.AbelianULiftIntConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.LocalTorsionColimitOfConstructibles
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Restriction.CompactConstructibleAbelianViaShriekPresentation

/-!
# SGA 4, Exposé XVIII, 3.1.1: torsion sheaves are limits of constructible sheaves

Let `X` be quasi-compact and quasi-separated. SGA: taking filtered colimits identifies ind-objects
of constructible abelian sheaves with torsion abelian sheaves. (SGA also treats sheaves of sets and
of groups.) This file proves the three facts behind it, for abelian sheaves:

* a constructible sheaf is torsion (`torsion_of_isConstructible`);
* a torsion sheaf is a filtered colimit of constructible ones
  (`exists_isFilteredColimit_isConstructible`);
* for `F` constructible, `Hom(F, -)` commutes with filtered colimits
  (`isFinitelyPresentable_of_isConstructible`).

The category of ind-objects itself is not formed. For sheaves of sets the last two facts are IX 2.7.2
and 2.7.3 (`SGA.SGA4.ExposeIX.ConstructibleSets`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {X : Scheme.{u}}

/-- XVIII.3.1.1, first step: a constructible abelian sheaf is torsion. -/
theorem torsion_of_isConstructible (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : IsConstructibleSmallEtaleAbelianSheaf.{u, 0} F) :
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F :=
  torsionSheafProperty_of_isConstructibleEtaleAbelianSheaf F hF

/-- XVIII.3.1.1, "the functor is essentially surjective" (Stacks 03SA (2)): on a quasi-compact and
quasi-separated scheme, a torsion abelian sheaf is the colimit of a filtered diagram of
constructible abelian sheaves. -/
theorem exists_isFilteredColimit_isConstructible [CompactSpace X] [QuasiSeparatedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) :
    ∃ (I : Type (u + 1)) (_ : SmallCategory I) (_ : IsFiltered I)
      (D : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧
        ∀ i, IsConstructibleSmallEtaleAbelianSheaf.{u, 0} (D.obj i) := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  let e := SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}
  have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
  have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
  obtain ⟨I, _, _, D, ι, ⟨hc⟩, hD⟩ :=
    exists_isFilteredColimit_isConstructibleAbelianSheaf_of_qcqs B (B.obj X hX) (e.inverse.obj F)
      (SmallEtale.torsionSheafProperty_sheafEquiv_inverse_obj B (B.obj X hX) _ hF)
  exact ⟨I, inferInstance, inferInstance, D ⋙ e.functor, e.functor.mapCocone (Cocone.mk _ ι),
    ⟨isColimitOfPreserves e.functor hc⟩, ⟨e.counitIso.app F⟩, fun i ↦
      isConstructibleAbelianSheaf_congr B (B.obj X hX) (e.unitIso.app (D.obj i)) (hD i)⟩

/-- XVIII.3.1.1, "the functor is fully faithful" (Stacks 09Z4): on a quasi-compact and
quasi-separated scheme, if `F` is a constructible abelian sheaf, `Hom(F, -)` commutes with filtered
colimits. -/
theorem isFinitelyPresentable_of_isConstructible [CompactSpace X] [QuasiSeparatedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : IsConstructibleSmallEtaleAbelianSheaf.{u, 0} F) : IsFinitelyPresentable.{u + 1} F := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  let e := SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}
  have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
  have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
  have h3 : IsFinitelyPresentable.{u + 1} (e.inverse.obj F) :=
    IsConstructibleAbelianSheaf.isFinitelyPresentable B (B.obj X hX) _ hF
  have h4 : IsFinitelyPresentable.{u + 1} ((e.inverse ⋙ e.functor).obj F) :=
    e.toAdjunction.isCardinalPresentable_leftAdjoint_obj _ _
  exact isCardinalPresentable_of_iso (e.counitIso.app F) _

end SGA.SGA4.ExposeXVIII
