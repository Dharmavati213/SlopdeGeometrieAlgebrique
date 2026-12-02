/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CompactSupportFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.UpperShriekExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.SheafyTraceIsIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.GlobalTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.AffineEtaleHomology

/-!
# SGA 4 XVIII §3.1: the functor `Rf^!`

SGA 4 XVIII 3.1.4: for a compactifiable morphism `f : X ⟶ Y` and a sheaf of torsion rings, the
functor `Rf_! : D(X) → D(Y)` has a right adjoint `Rf^!` (on `D⁺`, partially defined in general).
XVIII 3.1.7: `Rf^!` sends `D⁺` to `D⁺` (amplitude bounded by `2d`). XVIII 3.1.9–3.1.10: the duality
isomorphisms `Rf_* RHom(L, Rf^! K) ≅ RHom(Rf_! L, K)` and their global form. XVIII 3.1.13–3.1.17:
local computation of the cohomology sheaves of `Rf^! K`.

Formalized here, from the Stacks Project in Lean, for a constant torsion ring `Λ` (`m = 0` in `Λ`
for some `m > 0`) and `f` separated of finite type between quasi-compact quasi-separated schemes:

* XVIII 3.1.4 (`etaleDerivedLowerShriekUpperShriekAdjunction`, Stacks 0G2C): `Rf^!` exists as a
  genuine right adjoint on the unbounded derived categories, stronger than SGA's partial adjoint
  on `D⁺`; `Rf^!` is `Scheme.Hom.etaleDerivedUpperShriek`, through the chosen compactification;
* XVIII 3.1.7 (`exists_isZero_homology_etaleDerivedUpperShriek`, Stacks 0GLA), with an unspecified
  bound `N` instead of SGA's `2d`;
* XVIII 3.1.9–3.1.10 (`isIso_derivedUpperShriekSheafyTrace`, `isIso_derivedUpperShriekGlobalTrace`,
  Stacks 0GLB–0GLD), for a commutative `Λ`;
* XVIII 3.1.13–3.1.17, the local description of `H^m(Rf^! K)` as the sheaf associated to
  `U ↦ Hom(R(U → Y)_! Λ, K[m])` on affine étale `U` (`derivedUpperShriek_homology_affineEtale`,
  Stacks 0GLK).

Missing: the trace morphism XVIII 2.9 and relative Poincaré duality 3.2.5 (absolute duality over
an algebraically closed field is `SGA.SGA4.ExposeXVIII.PoincareDuality`); XVIII 3.1.8 (quasi-finite
`f`, in this vocabulary), 3.1.11–3.1.12 (the induction and base change formulas), 3.1.16–3.1.17
(stalks of `Rf^!`); sheaves of rings on the base instead of a constant ring.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

section Adjoint

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f] (Λ : Type r) [Ring Λ]
  (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- XVIII.3.1.4 (Stacks 0G2C): for `f` separated of finite type over a quasi-compact
quasi-separated base and a torsion ring `Λ` (in any universe), `Rf_! : D(X_ét, Λ) ⥤ D(Y_ét, Λ)`
has a right adjoint `Rf^!`, for every compactification of `f`. Stronger than SGA, where `Rf^!` is
a partial adjoint on `D⁺`; but `Λ` is a constant ring. -/
theorem isLeftAdjoint_derivedLowerShriekUnbounded :
    (∃ j : CompactificationOf (Over.mk f), QuasiCompact j.immersion) ∧
      ∀ j : CompactificationOf (Over.mk f),
        (derivedLowerShriekUnbounded.{u, r} f j Λ).IsLeftAdjoint :=
  isLeftAdjoint_derivedLowerShriekUnbounded_of_compactification Λ f hΛ

/-- XVIII.3.1.4: the adjunction `Rf_! ⊣ Rf^!` on `D(X_ét, Λ)`, `D(Y_ét, Λ)`, through the chosen
compactification of `f`. -/
noncomputable def etaleDerivedLowerShriekUpperShriekAdjunction :
    f.etaleDerivedLowerShriekUnbounded Λ ⊣ f.etaleDerivedUpperShriek Λ hΛ :=
  f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ

end Adjoint

section Amplitude

variable (Λ : Type) [CommRing Λ] (n : ℕ) (hn : 0 < n) (hΛ : (n : Λ) = 0)

/-- XVIII.3.1.7 (Stacks 0GLA): `Rf^!` sends `D⁺(Y_ét, Λ)` into `D⁺(X_ét, Λ)`; more precisely there
is `N` such that `H^i(K) = 0` for `i < a` implies `H^i(Rf^! K) = 0` for `i < a - N`. SGA gives the
bound `N = 2d`, `d` the relative dimension; Stacks' statement leaves `N` unspecified. -/
theorem exists_isZero_homology_etaleDerivedUpperShriek {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    ∃ N : ℕ, ∀ (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) (a : ℤ),
      (∀ i < a, IsZero ((DerivedCategory.homologyFunctor _ i).obj K)) →
      ∀ i < a - N, IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((f.etaleDerivedUpperShriek Λ ⟨n, hn, hΛ⟩).obj K)) :=
  (DerivedUpperShriek.exists_isZero_homology_derivedUpperShriek_obj Λ n hn hΛ f
    f.chosenCompactification).2

end Amplitude

section Duality

variable (Λ : Type) [CommRing Λ] (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0) {X Y : Scheme.{u}}
  (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- XVIII.3.1.10 (sheafy duality; Stacks 0GLB, 0GLC): for `Λ` commutative and torsion, the map
`Rf_* RHom_Λ(L, Rf^! K) → RHom_Λ(Rf_! L, K)` (adjoint to the counit `Rf_! Rf^! K → K`) is an
isomorphism for all `L ∈ D(X_ét, Λ)`, `K ∈ D(Y_ét, Λ)`; `Rf_!` and `Rf^!` through the chosen
compactification. -/
theorem isIso_derivedUpperShriekSheafyTrace (K : DerivedCategory (EtaleModules.{u, 0} Λ Y))
    (L : DerivedCategory (EtaleModules.{u, 0} Λ X)) :
    IsIso (derivedUpperShriekUnboundedSheafyTrace.{u, 0} f f.chosenCompactification hΛ L K) :=
  (isIso_derivedUpperShriekUnboundedSheafyTrace Λ hΛ f).2 _ K L

/-- XVIII.3.1.9 (global duality; Stacks 0GLD): under the hypotheses of
`isIso_derivedUpperShriekSheafyTrace`, `RHom_X(L, Rf^! K) ≅ RHom_Y(Rf_! L, K)`, where
`RHom_X = RΓ(X, RHom_Λ(-, -))`. -/
theorem isIso_derivedUpperShriekGlobalTrace (K : DerivedCategory (EtaleModules.{u, 0} Λ Y))
    (L : DerivedCategory (EtaleModules.{u, 0} Λ X)) :
    IsIso (derivedUpperShriekUnboundedGlobalTrace.{u, 0} f f.chosenCompactification hΛ L K) :=
  (isIso_derivedUpperShriekUnboundedGlobalTrace Λ hΛ f).2 _ K L

end Duality

section LocalComputation

variable (Λ : Type) [CommRing Λ] (n : ℕ) (hn : 0 < n) (hΛ : (n : Λ) = 0)

/-- XVIII.3.1.13–3.1.15 (local computation of `Rf^!`; Stacks 0GLK): the cohomology sheaf
`H^m(Rf^! K)`, restricted to the affine objects of `X_ét`, is the sheaf associated to the
presheaf `U ↦ Hom_{D(Y)}(R(U → Y)_! Λ, K[m])`. Here `Rf_!`, `Rf^!` are computed through an
arbitrary compactification `j` of `f`. -/
theorem derivedUpperShriek_homology_affineEtale {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory (EtaleModules.{u, 0} Λ Y))
    (m : ℤ) :
    letI := DerivedUpperShriek.isLeftAdjoint_derivedLowerShriekUnbounded Λ n hn hΛ f j
    Nonempty ((presheafToSheaf (AffineEtale.topology X) AddCommGrpCat.{u + 1 + 1}).obj
        (affineEtaleLowerShriekHomPresheafUnbounded.{u, 0} f j Λ K m) ≅
      (affineEtaleAbelianRestriction.{u, 0} Λ X).obj
        ((DerivedCategory.homologyFunctor _ m).obj
          ((derivedLowerShriekUnbounded.{u, 0} f j Λ).rightAdjoint.obj K))) :=
  (Stacks.EtaleCohomology.derivedUpperShriek_homology_affineEtale Λ n hn hΛ f).2 j K m

end LocalComputation

end SGA.SGA4.ExposeXVIII
