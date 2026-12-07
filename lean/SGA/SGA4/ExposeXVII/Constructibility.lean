/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CompactSupportFunctoriality
import SGA.Foundations.Etale.ConstructibleSeparablyClosed
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion

/-!
# SGA 4 XVII 5.3: `Rf_!` preserves constructibility; finiteness of `H^q_c`

* XVII 5.3.6: for `f` separated of finite presentation and `Λ` a noetherian torsion ring, `Rf_!`
  sends complexes with constructible cohomology sheaves to such complexes, on the unbounded derived
  category (`isConstructibleEtaleModule_homology_etaleDerivedLowerShriekUnbounded`, Stacks 0GL0);
  also for any noetherian `Λ` on `D⁺`, for complexes with constructible torsion cohomology
  (`isConstructibleEtaleModule_homology_derivedLowerShriek`);
* XVII 5.3.8: over a separably closed field, the groups `H^q_c(X, F)` are finite for `F` a
  constructible torsion abelian sheaf (`finite_compactlySupportedCohomologyGroup`); they are finite
  `Λ`-modules for complexes of sheaves of `Λ`-modules
  (`module_finite_compactlySupportedCohomologyGroup`, Stacks 0GLH with `k` separably closed).

Sheaves of `Λ`-modules on mathlib's small étale site, `Λ : Type` commutative noetherian;
constructibility is Stacks' `IsConstructibleEtaleModule` (see `SGA.SGA4.ExposeIX.Constructible`).
Missing: the analogues of 5.3.7 for sheaves of sets and of ind-finite groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard

/-- XVII.5.3.6 (Stacks 0GL0): let `f : X ⟶ Y` be separated of finite presentation, `Y`
quasi-compact and quasi-separated, and `Λ` a commutative noetherian torsion ring. If
`K ∈ D(X_ét, Λ)` has constructible cohomology sheaves, so has `Rf_! K` (through the chosen
compactification). SGA has `Λ` left noetherian, not necessarily commutative. -/
theorem isConstructibleEtaleModule_homology_etaleDerivedLowerShriekUnbounded {X Y : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFinitePresentation f] [QuasiCompact f] (Λ : Type) [CommRing Λ]
    [IsNoetherianRing Λ] (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)
    (K : DerivedCategory (EtaleModules.{u, 0} Λ X))
    (hK : ∀ q : ℤ, IsConstructibleEtaleModule Λ ((DerivedCategory.homologyFunctor _ q).obj K))
    (n : ℤ) :
    IsConstructibleEtaleModule Λ ((DerivedCategory.homologyFunctor _ n).obj
      ((f.etaleDerivedLowerShriekUnbounded Λ).obj K)) := by
  let B := BigEtaleSite.ofSet ({X, Y} : Set Scheme.{u})
  have hX : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hY : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (B.obj Y hY).obj := ‹CompactSpace Y›
  have : QuasiSeparatedSpace (B.obj Y hY).obj := ‹QuasiSeparatedSpace Y›
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hY]
  exact (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
    (X := B.obj X hX) (Y := B.obj Y hY) f f.chosenCompactification Λ).2 hΛ K
    (fun q ↦ (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hX _).1
      (hK q)) n

/-- XVII.5.3.6, variant (Stacks 0GL0): let `f : X ⟶ Y` be separated of finite presentation, `Y`
quasi-compact and quasi-separated, and `Λ` a commutative noetherian ring. If `K ∈ D⁺(X_ét, Λ)` has
constructible torsion cohomology sheaves, then every cohomology sheaf of `Rf_! K` is constructible;
`Rf_!` is computed through any compactification `j`. -/
theorem isConstructibleEtaleModule_homology_derivedLowerShriek {X Y : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFinitePresentation f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (hK : ∀ q : ℤ, IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ q).obj K) ∧
      IsTorsionEtaleModule Λ X ((DerivedCategory.Plus.homologyFunctor _ q).obj K)) (n : ℤ) :
    IsConstructibleEtaleModule Λ
      ((DerivedCategory.Plus.homologyFunctor _ n).obj
        ((derivedLowerShriek.{u, 0} f j Λ).obj K)) := by
  let B := BigEtaleSite.ofSet ({X, Y} : Set Scheme.{u})
  have hX : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hY : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (B.obj Y hY).obj := ‹CompactSpace Y›
  have : QuasiSeparatedSpace (B.obj Y hY).obj := ‹QuasiSeparatedSpace Y›
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hY]
  exact (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
    (X := B.obj X hX) (Y := B.obj Y hY) f j Λ).1 K
    (fun q ↦ ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hX _).1
      (hK q).1, (hK q).2⟩) n

/-- XVII.5.3.8, for a complex and any noetherian ring (Stacks 0GLH): let `k` be a separably closed
field, `X` separated of finite type over `k`, `Λ` a commutative noetherian ring and `j` a
compactification of `X` over `k`. If `K ∈ D⁺(X_ét, Λ)` has constructible torsion cohomology sheaves,
then every `H^i_c(X, K)` (computed through `j`) is a finitely generated `Λ`-module. -/
theorem module_finite_compactlySupportedCohomologyGroup {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (Λ : Type) [CommRing Λ]
    [IsNoetherianRing Λ] (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (hK : ∀ q : ℤ, IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ q).obj K) ∧
      IsTorsionEtaleModule Λ X ((DerivedCategory.Plus.homologyFunctor _ q).obj K)) (i : ℤ) :
    Module.Finite Λ ((compactlySupportedCohomologyGroup.{u, 0} k f j Λ i).obj K) :=
  Scheme.module_finite_homology_etaleModuleDerivedGlobalSections_of_isSepClosed Λ _
    (isConstructibleEtaleModule_homology_derivedLowerShriek f j Λ K hK) i

/-- The cohomology sheaves of a sheaf placed in degree `0` inherit every property which holds for
the sheaf and for zero and is invariant under isomorphism. -/
private theorem homology_single_prop {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] (h₀ : ∀ N, IsZero N → P N) (F : A)
    (hF : P F) (i : ℤ) :
    P ((DerivedCategory.Plus.homologyFunctor A i).obj
      ((DerivedCategory.Plus.singleFunctor A 0).obj F)) := by
  by_cases hi : i = 0
  · subst hi
    exact P.prop_of_iso ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).app F).symm hF
  · rcases lt_or_gt_of_ne hi with h | h
    · exact h₀ _ (DerivedCategory.Plus.isZero_homology_of_isGE
        ((DerivedCategory.Plus.singleFunctor A 0).obj F) 0 i h)
    · exact h₀ _ (DerivedCategory.Plus.isZero_homology_of_isLE
        ((DerivedCategory.Plus.singleFunctor A 0).obj F) 0 i h)

/-- The cohomology sheaves of a constructible torsion sheaf placed in degree `0` are constructible
torsion sheaves. -/
theorem isConstructibleEtaleModule_and_isTorsionEtaleModule_homology_single {X : Scheme.{u}}
    (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] (F : EtaleModules.{u, 0} Λ X)
    (hFc : IsConstructibleEtaleModule Λ F) (hFt : IsTorsionEtaleModule Λ X F) (i : ℤ) :
    IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ i).obj
        ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0).obj F)) ∧
      IsTorsionEtaleModule Λ X ((DerivedCategory.Plus.homologyFunctor _ i).obj
        ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} Λ X) 0).obj F)) := by
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have := isWeakSerreClass_isBigSiteConstructibleEtaleModule B (B.obj X hX) Λ
  let P : ObjectProperty (EtaleModules.{u, 0} Λ X) := fun N ↦
    IsBigSiteConstructibleEtaleModule B (B.obj X hX) Λ N ∧ IsTorsionEtaleModule Λ X N
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦
    ⟨(IsBigSiteConstructibleEtaleModule B (B.obj X hX) Λ).prop_of_iso e h.1,
      IsTorsionEtaleModule.of_iso Λ X e h.2⟩⟩
  have h := homology_single_prop P
    (fun N hN ↦ ⟨(IsBigSiteConstructibleEtaleModule B (B.obj X hX) Λ).prop_of_isZero hN,
      isTorsionEtaleModule_of_isZero Λ X hN⟩) F
    ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hX _).1 hFc, hFt⟩ i
  exact ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, 0} Λ B hX _).2 h.1, h.2⟩

/-- XVII.5.3.8: let `X` be a separated scheme of finite type over a separably closed field `k` and
`F` a constructible torsion abelian sheaf on `X_ét` (a constructible torsion sheaf of
`ℤ`-modules). Then the groups `H^q_c(X, F)` are finite. Here `H^q_c` is computed through any given
compactification `j` of `X` over `k`; one exists by Nagata (Stacks 0F41), so SGA's hypothesis that
`X` can be compactified is automatic. No other difference with SGA. -/
theorem finite_compactlySupportedCohomologyGroup {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (F : EtaleModules.{u, 0} ℤ X)
    (hFc : IsConstructibleEtaleModule ℤ F) (hFt : IsTorsionEtaleModule ℤ X F) (q : ℤ) :
    Finite ((compactlySupportedCohomologyGroup.{u, 0} k f j ℤ q).obj
      ((DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} ℤ X) 0).obj F)) := by
  have hF := isConstructibleEtaleModule_and_isTorsionEtaleModule_homology_single ℤ F hFc hFt
  exact Scheme.finite_homology_etaleModuleDerivedGlobalSections_int_of_isSepClosed _
    (fun i ↦ ⟨isConstructibleEtaleModule_homology_derivedLowerShriek f j ℤ _ hF i,
      isTorsionPlus_derivedLowerShriek_obj ℤ f j _ (fun i ↦ (hF i).2) i⟩) q

end SGA.SGA4.ExposeXVII
