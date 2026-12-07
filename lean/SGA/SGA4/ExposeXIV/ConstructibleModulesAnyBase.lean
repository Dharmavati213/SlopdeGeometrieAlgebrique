/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXIV.Finiteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstantReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Constructibility
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage

/-!
# SGA 4 XIV 1.1 for sheaves of modules, over any base

`Finiteness` proves XIV 1.1 for sheaves of modules when the base is quasi-compact and quasi-separated. Here the base
is any scheme `Y`. Constructibility is local on `Y` for open covers (IX 2.4 (ii), Stacks 095F), and on an open set
`V` of `Y`, `R^q f_*` becomes `R^q` of the direct image along `f⁻¹(V) → V`
(`nonempty_inverseImage_rightDerived_iso_of_isProper`, the proper base change theorem of Stacks for torsion sheaves
of modules, applied to the open immersion of `V`).
So the case of the affine open sets of `Y` gives the general case.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXIV

/-- XIV.1.1 `R^q f_*` and restriction to an open set of the base: let `f : X ⟶ Y` be proper, `V` an open set of `Y`
and `f_V : f⁻¹(V) ⟶ V` the restriction of `f` (the pullback of `f` along `V ⟶ Y`). For a torsion sheaf of
`Λ`-modules `F` on `X`, the restriction of `R^q f_* F` to `V` is `R^q f_{V*}` of the restriction of `F`. This is the
step used in SGA's reduction to an affine base. -/
theorem nonempty_etaleModuleRestriction_rightDerived_iso_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] (V : Y.Opens) (F : EtaleModules.{u, 0} Λ X)
    (hF : IsTorsionEtaleModule Λ X F) (q : ℕ) :
    Nonempty ((etaleModuleRestriction.{u, 0} Λ V.ι).obj
        (((etaleModuleDirectImage.{u, 0} Λ f).rightDerived q).obj F) ≅
      ((etaleModuleDirectImage.{u, 0} Λ (pullback.snd f V.ι)).rightDerived q).obj
        ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst f V.ι)).obj F)) := by
  obtain ⟨e⟩ := nonempty_inverseImage_rightDerived_iso_of_isProper Λ f (IsPullback.of_hasPullback f V.ι) F hF q
  exact ⟨((etaleModuleInverseImageRestrictionIso.{u, 0} Λ V.ι).app _).symm ≪≫ e⟩

/-- XIV.1.1, for sheaves of modules, over any base: let `f : X ⟶ Y` be proper and of finite presentation, `Λ` a
commutative noetherian ring and `F` a constructible torsion sheaf of `Λ`-modules on `X_ét`. Then every `R^q f_* F` is
constructible. Differences from SGA: `Λ` is a constant commutative ring (SGA: a left noetherian `ℤ/n`-algebra, which
makes `F` torsion); here `F` is torsion and `Λ` need not be. -/
theorem isConstructibleEtaleModule_rightDerived_directImage_of_isProper_anyBase {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [LocallyOfFinitePresentation f] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    (F : EtaleModules.{u, 0} Λ X) (hFc : IsConstructibleEtaleModule Λ F) (hFt : IsTorsionEtaleModule Λ X F)
    (q : ℕ) :
    IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{u, 0} Λ f).rightDerived q).obj F) := by
  rw [isConstructibleEtaleModule_iff_forall_etaleModuleRestriction_opens Λ _
    (fun V : Y.affineOpens ↦ (V : Y.Opens)) (iSup_affineOpens_eq_top Y)]
  intro V
  obtain ⟨e⟩ := nonempty_etaleModuleRestriction_rightDerived_iso_of_isProper f Λ (V : Y.Opens) F hFt q
  have : IsAffine (V : Y.Opens) := V.2
  exact (IsConstructibleEtaleModule Λ).prop_of_iso e.symm
    (isConstructibleEtaleModule_rightDerived_directImage_of_isProper (pullback.snd f (V : Y.Opens).ι) Λ _
      (isConstructibleEtaleModule_etaleModuleInverseImage Λ _ F hFc)
      (isTorsionEtaleModule_etaleModuleInverseImage Λ _ F hFt) q)

end SGA.SGA4.ExposeXIV
