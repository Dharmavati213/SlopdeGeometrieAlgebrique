/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstructibleModules
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion

/-!
# SGA 4 XIV §1: the finiteness theorem for a proper morphism

SGA 4 XIV 1.1: let `f : X ⟶ S` be proper of finite presentation, `A` a left noetherian
`ℤ/n`-algebra and `F` a constructible sheaf of sets (resp. groups, resp. `A`-modules) on `X`. Then
`f_* F` (resp. `R^1 f_* F`, resp. every `R^q f_* F`) is constructible.

Formalized here: the case of sheaves of modules, for a commutative noetherian ring `Λ : Type`
and a constructible torsion sheaf of `Λ`-modules `F`, over a quasi-compact quasi-separated base
(`isConstructibleEtaleModule_rightDerived_directImage_of_isProper`). It is Stacks 0GL0 (the
cohomology sheaves of `Rf_! F` are constructible) through the trivial compactification of `f`,
for which `Rf_! = Rf_*`. Differences with SGA: `Λ` is commutative and need not be torsion, but `F`
is torsion (automatic when `Λ` is a `ℤ/n`-algebra); `S` is quasi-compact and quasi-separated
(the general case reduces to it, constructibility being local on `S`, SGA 4 IX 2.4 (ii); the
reduction is not formalized).

Missing: XIV 1.1 for sheaves of sets and of groups (`R^1`); 1.2 in dimension `≥ 2` as stated
(finiteness of `H^q(X, F)`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXIV

attribute [local instance] HasDerivedCategory.standard

/-- XIV.1.1, for sheaves of modules (Stacks 0GL0 with `Rf_! = Rf_*` for proper `f`): let
`f : X ⟶ Y` be proper and of finite presentation, with `Y` quasi-compact and quasi-separated,
`Λ` a commutative noetherian ring and `F` a constructible torsion sheaf of `Λ`-modules on `X_ét`.
Then every `R^q f_* F` is constructible. -/
theorem isConstructibleEtaleModule_rightDerived_directImage_of_isProper {X Y : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) [IsProper f]
    [LocallyOfFinitePresentation f] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    (F : EtaleModules.{u, 0} Λ X) (hFc : IsConstructibleEtaleModule Λ F)
    (hFt : IsTorsionEtaleModule Λ X F) (q : ℕ) :
    IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{u, 0} Λ f).rightDerived q).obj F) := by
  let B := BigEtaleSite.ofSet ({X, Y} : Set Scheme.{u})
  have hX : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hY : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (B.obj Y hY).obj := ‹CompactSpace Y›
  have : QuasiSeparatedSpace (B.obj Y hY).obj := ‹QuasiSeparatedSpace Y›
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule B (B.obj X hX) Λ
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule B (B.obj Y hY) Λ
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hY]
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hX] at hFc
  let K := (DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0).obj F
  have hK : ∀ i : ℤ, IsBigSiteConstructibleEtaleModule B (B.obj X hX) Λ
      ((DerivedCategory.Plus.homologyFunctor _ i).obj K) ∧
      IsTorsionEtaleModule Λ X ((DerivedCategory.Plus.homologyFunctor _ i).obj K) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso
        (C := EtaleModules.{u, 0} Λ X) 0).app F
      exact ⟨(IsBigSiteConstructibleEtaleModule B (B.obj X hX) Λ).prop_of_iso e.symm hFc,
        IsTorsionEtaleModule.of_iso Λ X e.symm hFt⟩
    · have hz : IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj K) := by
        rcases lt_or_gt_of_ne hi with h | h
        · exact DerivedCategory.Plus.isZero_homology_of_isGE K 0 i h
        · exact DerivedCategory.Plus.isZero_homology_of_isLE K 0 i h
      exact ⟨(IsBigSiteConstructibleEtaleModule B (B.obj X hX) Λ).prop_of_isZero hz,
        isTorsionEtaleModule_of_isZero Λ X hz⟩
  have h := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
    (X := B.obj X hX) (Y := B.obj Y hY) f (CompactificationOf.ofProper f) Λ).1 K hK q
  exact (IsBigSiteConstructibleEtaleModule B (B.obj Y hY) Λ).prop_of_iso
    ((DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso
        ((derivedLowerShriekOfProperIso Λ f).app _) ≪≫
      ((Stacks.DerivedIndexing.rightDerivedIso _ q).app F).symm) h

end SGA.SGA4.ExposeXIV
