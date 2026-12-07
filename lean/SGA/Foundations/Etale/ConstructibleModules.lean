/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.BoundedSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ModuleColimitOfConstructibles
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.InverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantIsConstructible

/-!
# Constructible sheaves of modules on mathlib's small étale site

The Stacks Project in Lean defines constructibility of a sheaf of `Λ`-modules `F` on mathlib's
small étale site (`Stacks.EtaleCohomology.IsConstructibleEtaleModule Λ F`, Stacks 03RW (3)) through
its transport to the bounded small étale site of `BigEtaleSite.containing X`, and proves that any
big étale site containing `X` gives the same notion
(`Stacks.EtaleCohomology.isConstructibleEtaleModule_iff_isConstructibleModuleSheaf`). Most
theorems on constructible sheaves (stratifications, filtered colimits, limits) are proved on the
bounded site. This file transports one of them to mathlib's site:

* `isConstructibleEtaleModule_of_isLocallyConstant`: a locally constant sheaf of finite type is
  constructible;
* `exists_isFilteredColimit_isConstructibleEtaleModule`: on a quasi-compact quasi-separated
  scheme, every sheaf of `Λ`-modules (`Λ` noetherian) is a filtered colimit of constructible ones
  (Stacks 03SA (3); SGA 4 IX 2.7.2).

## References

* [SGA 4, Exposé IX, 2.3, 2.7.2], [Stacks Project, Tags 03RW, 03SA].
-/

universe u r

open CategoryTheory Limits Stacks.EtaleCohomology

namespace AlgebraicGeometry.Scheme

attribute [local instance] SmallEtale.isRightAdjointPushforward_moduleCat
  SmallEtale.hasWeakSheafifyOver_moduleCat Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize in
/-- A locally constant sheaf of `Λ`-modules of finite type on mathlib's small étale site is
constructible (`Λ` noetherian): on the bounded site it is locally constant of finite type, hence
constructible with the trivial stratification. -/
theorem isConstructibleEtaleModule_of_isLocallyConstant {X : Scheme.{u}} (Λ : Type r)
    [CommRing Λ] [IsNoetherianRing Λ] (F : EtaleModules.{u, r} Λ X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, r}
      X.smallEtaleTopology Λ F) :
    IsConstructibleEtaleModule Λ F := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  exact isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B (B.obj X hX) Λ _
    ((isFiniteTypeLocallyConstantModuleSheaf_etaleModuleToBoundedSite_iff Λ B hX F).2 hF)

/-- On a quasi-compact quasi-separated scheme `X`, every sheaf of `Λ`-modules on `X_ét` (`Λ`
noetherian) is the colimit of a filtered diagram of constructible sheaves of `Λ`-modules
(Stacks 03SA (3), transported from the bounded small étale site). The colimit is given by a cocone
whose point is isomorphic to `F`. -/
theorem exists_isFilteredColimit_isConstructibleEtaleModule {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (Λ : Type (u + 1)) [CommRing Λ] [IsNoetherianRing Λ]
    (F : EtaleModules.{u, u + 1} Λ X) :
    ∃ (I : Type (u + 1)) (_ : SmallCategory I) (_ : IsFiltered I)
      (D : I ⥤ EtaleModules.{u, u + 1} Λ X) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧
        ∀ i, IsConstructibleEtaleModule Λ (D.obj i) := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) := ModuleCat.hasLimitsOfSize.{u, u, u + 1}
  let e := SmallEtale.sheafEquiv B X hX (ModuleCat.{u + 1} Λ)
  have : CompactSpace (B.obj X hX).obj := ‹CompactSpace X›
  have : QuasiSeparatedSpace (B.obj X hX).obj := ‹QuasiSeparatedSpace X›
  obtain ⟨I, _, _, D, ι, ⟨hc⟩, hD⟩ :=
    exists_isFilteredColimit_isConstructibleModuleSheaf_of_qcqs B (B.obj X hX) Λ (e.inverse.obj F)
  refine ⟨I, inferInstance, inferInstance, D ⋙ e.functor, e.functor.mapCocone (Cocone.mk _ ι),
    ⟨isColimitOfPreserves e.functor hc⟩, ⟨e.counitIso.app F⟩, fun i ↦ ?_⟩
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ B hX]
  exact isConstructibleModuleSheaf_congr.{u, u + 1, u + 1} B Λ (B.obj X hX)
    (e.unitIso.app (D.obj i)) (hD i)

end AlgebraicGeometry.Scheme
