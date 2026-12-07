/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.Constructibility
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportCurveFiniteness

/-!
# SGA 4 XIV 1.2: finiteness of the cohomology of a proper scheme

SGA 4 XIV 1.2: if `X` is proper over a separably closed field and `F` is a constructible torsion
abelian sheaf on `X`, the groups `H^q(X, F)` are finite
(`finite_rightDerived_etaleModuleGlobalSections_of_isProper`). For sheaves of modules over a
noetherian ring `Λ`, they are finitely generated `Λ`-modules
(`module_finite_rightDerived_etaleModuleGlobalSections_of_isProper`).

The proof reads `H^q(X, F) = H^q(RΓ(Spec k, Rf_* F))` and `Rf_* = Rf_!` for the proper morphism
`f : X ⟶ Spec k`, and applies the finiteness of compactly supported cohomology, XVII 5.3.8, with the
trivial compactification. (In SGA the order is the opposite: 5.3.8 is deduced from XIV 1.1.)
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXIV

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] IsProper.toLocallyOfFiniteType

variable {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- For `f : X ⟶ Spec k` proper, compactly supported cohomology computed through the trivial
compactification is cohomology: `H^q_c(X, F) ≅ H^q(X, F)`. -/
noncomputable def compactlySupportedCohomologyGroupOfProperIso (Λ : Type) [Ring Λ] (q : ℕ)
    (F : EtaleModules.{u, 0} Λ X) :
    (compactlySupportedCohomologyGroup.{u, 0} k f (CompactificationOf.ofProper f) Λ q).obj
        ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0).obj F) ≅
      ((etaleModuleGlobalSections.{u, 0} Λ X).rightDerived q).obj F :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) q).mapIso
      ((etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of k))).mapIso
        ((derivedLowerShriekOfProperIso Λ f).app _) ≪≫
      ((rightDerivedFunctorPlusCompIsoOfIso (etaleModuleDirectImage.{u, 0} Λ f)
        (etaleModuleGlobalSections.{u, 0} Λ (Spec (.of k)))
        (etaleModuleGlobalSections.{u, 0} Λ X)
        (etaleModuleGlobalSectionsDirectImageIso f Λ)).app _).symm) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (etaleModuleGlobalSections.{u, 0} Λ X) q).app
      F).symm

include f in
/-- XIV.1.2, for sheaves of modules: let `X` be proper over a separably closed field `k`, `Λ` a
commutative noetherian ring and `F` a constructible torsion sheaf of `Λ`-modules on `X_ét`. Then
every `H^q(X, F)` is a finitely generated `Λ`-module. -/
theorem module_finite_rightDerived_etaleModuleGlobalSections_of_isProper (Λ : Type) [CommRing Λ]
    [IsNoetherianRing Λ] (F : EtaleModules.{u, 0} Λ X) (hFc : IsConstructibleEtaleModule Λ F)
    (hFt : IsTorsionEtaleModule Λ X F) (q : ℕ) :
    Module.Finite Λ (((etaleModuleGlobalSections.{u, 0} Λ X).rightDerived q).obj F) :=
  have := ExposeXVII.module_finite_compactlySupportedCohomologyGroup f
    (CompactificationOf.ofProper f) Λ _
    (ExposeXVII.isConstructibleEtaleModule_and_isTorsionEtaleModule_homology_single Λ F hFc hFt) q
  Module.Finite.equiv (compactlySupportedCohomologyGroupOfProperIso f Λ q F).toLinearEquiv

include f in
/-- XIV.1.2: let `X` be a proper scheme over a separably closed field `k` and `F` a constructible
torsion abelian sheaf on `X_ét` (a constructible torsion sheaf of `ℤ`-modules). Then the groups
`H^q(X, F)` are finite. Exact. -/
theorem finite_rightDerived_etaleModuleGlobalSections_of_isProper (F : EtaleModules.{u, 0} ℤ X)
    (hFc : IsConstructibleEtaleModule ℤ F) (hFt : IsTorsionEtaleModule ℤ X F) (q : ℕ) :
    Finite (((etaleModuleGlobalSections.{u, 0} ℤ X).rightDerived q).obj F) :=
  have := ExposeXVII.finite_compactlySupportedCohomologyGroup f (CompactificationOf.ofProper f) F
    hFc hFt q
  Finite.of_equiv _
    (compactlySupportedCohomologyGroupOfProperIso f ℤ q F).toLinearEquiv.toEquiv

end SGA.SGA4.ExposeXIV
