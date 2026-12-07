/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.SmoothMorphismsRegistered
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleBaseChangeAbOfSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.SmoothProperSpecialization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.LocallyConstantCoefficientsUnconditional

/-!
# SGA 4 XV: local acyclicity of smooth morphisms (abelian coefficients)

SGA 4 XV 1.10–1.11 call a morphism `g : X ⟶ Y` *locally n-acyclic* for a set `L` of primes if, for
every geometric point `x̄` of `X` over a geometric point `ȳ` of `Y`, the morphism `X̃ ⟶ Ỹ` of strict
localizations is n-acyclic for `L`; equivalently, if the base change maps of certain squares over
`Y` are bijective in degrees `≤ n` and injective in degree `n + 1`. XV 2.1: a smooth morphism `g` is
locally acyclic, and locally 1-aspherical, for `L` the set of primes which are not residue
characteristics of `X`.

Stacks 0GJP defines local acyclicity in derived form, through Milnor fibres: for every geometric
point `x̄` of `X` and every geometric point `t̄` of `Ỹ`, the map `α_{K,x̄,t̄} : K_{x̄} →
RΓ(X̃_{t̄}, K)`, `X̃_{t̄} = X̃ ×_{Ỹ} t̄`, is an isomorphism for `K = ℤ/n`, `n > 0` invertible in
`κ(x̄)` (`AlgebraicGeometry.IsLocallyAcyclic`, `AlgebraicGeometry.IsUniversallyLocallyAcyclic`).
The statements below are in that form; its equivalence with SGA's definition 1.11 is not
formalized.

This file records:

* XV 2.1, the abelian part (`isUniversallyLocallyAcyclic_of_smooth`, `isLocallyAcyclic_of_smooth`,
  Stacks 0GJQ), also for locally constant torsion coefficients
  (`isLocallyAcyclicRelative_of_smooth_of_isLocallyConstant`, Stacks 0GJR);
* XV 4.1 for abelian sheaves in its base-change form (`isIso_smallEtaleBaseChangeAb_of_flat`,
  Stacks 0EYS): for `g` flat, locally of finite presentation, with geometrically reduced fibres,
  `g^* f_* F ≅ f'_* g'^* F` for every abelian sheaf `F` (SGA XV 4.1 states that such `g` is
  universally locally 0-acyclic; compare the base change condition XV 1.10 (ii)).

The degree-0 statements for sheaves of sets, in SGA's Milnor-fibre form, are in
`SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth` and `SGA.Foundations.Etale.LocalAcyclicity*`.

Missing: XV 2.1, local 1-asphericity (the repository's open
`SGA.SGA1.ExposeXIII.LocalAsphericitySmoothStatement`); the identification of Stacks' derived
local acyclicity with SGA's Milnor-fibre form in degrees `≥ 1`; the global notions 1.6–1.9 and
the criteria 1.13–1.18; 2.2; 4.1 in the locally noetherian case without finite presentation; 4.3.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXV

/-- XV.2.1, abelian part (Stacks 0GJQ): a smooth morphism `f : X ⟶ S` is universally locally
acyclic. That is, for every `S' ⟶ S`, every geometric point `x̄` of `X ×_S S'`, every `n > 0`
invertible in `κ(x̄)` and every geometric point `t̄` of the strict localization of `S'` at the
image of `x̄`, the map `(ℤ/n)_{x̄} → RΓ(X̃_{t̄}, ℤ/n)` to the cohomology of the Milnor fibre is an
isomorphism. This is Stacks' derived form of local acyclicity (0GJP), not shown to be equivalent to
SGA's XV 1.11. SGA takes `n` prime to all residue characteristics of `X` and does not say
"universally" (smoothness being stable under base change); the 1-asphericity half of XV 2.1 is not
included. -/
theorem isUniversallyLocallyAcyclic_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    IsUniversallyLocallyAcyclic f :=
  Stacks.EtaleCohomology.SmoothBaseChange.isUniversallyLocallyAcyclic_of_smooth_unconditional f

/-- XV.2.1, abelian part, for `f` itself (Stacks 0GJQ): a smooth morphism is locally acyclic, in
every big étale site containing `X` and `S` (the strict localizations are formed there). -/
theorem isLocallyAcyclic_of_smooth (B : BigEtaleSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X)
    (hS : B.Contains S) (f : X ⟶ S) [Smooth f] : IsLocallyAcyclic B hX hS f :=
  isLocallyAcyclic_of_isUniversallyLocallyAcyclic B hX hS f
    (isUniversallyLocallyAcyclic_of_smooth f)

attribute [local instance] HasDerivedCategory.standard in
/-- XV.2.1 with locally constant coefficients (Stacks 0GJQ and 0GJR): a smooth morphism
`f : X ⟶ S` is locally acyclic relative to every locally constant abelian sheaf `F` on `X_ét`
whose stalks are torsion of orders prime to the residue characteristics: for every geometric
point `x̄` of `X` and `t̄` of the strict localization of `S` at `f(x̄)`,
`F_{x̄} → RΓ(X̃_{t̄}, F)` is an isomorphism. SGA's definition (XV 1.11) uses constant
coefficients `ℤ/n`; the passage to locally constant ones is the dévissage of Stacks 0GJR. -/
theorem isLocallyAcyclicRelative_of_smooth_of_isLocallyConstant (B : BigEtaleSite.{u})
    {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) [Smooth f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hFlc : Stacks.ConstantSheaf.IsLocallyConstant X.smallEtaleTopology F)
    (hFtors : ∀ (x : GeometricPoint X) (a : (Scheme.etaleStalkAb x).obj F),
      ∃ n : ℕ, 0 < n ∧
        (ringChar x.residueField = 0 ∨ Nat.Coprime n (ringChar x.residueField)) ∧ n • a = 0) :
    IsLocallyAcyclicRelative B hX hS f
      ((DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj
        F) :=
  isLocallyAcyclicRelative_of_isLocallyConstant_unconditional B hX hS f F hFlc hFtors
    (isLocallyAcyclic_of_smooth B hX hS f)

/-- XV.4.1, abelian coefficients, base-change form (Stacks 0EYS): in a cartesian square
`X' = X ×_S S'` with `g : S' ⟶ S` flat, locally of finite presentation and with geometrically
reduced fibres, the base change morphism `g^* f_* F → f'_* g'^* F` is an isomorphism for every
abelian sheaf `F` on `X_ét` and every `f`. SGA XV 4.1 says that such a `g` is universally locally
0-acyclic (for sheaves of sets); this is the consequence for abelian sheaves. In degree 0 and for
sheaves of sets the repository proves the equivalence of the two forms for flat `g`
(`Scheme.Hom.isUniversallyLocallyZeroAcyclic_iff`). -/
theorem isIso_smallEtaleBaseChangeAb_of_flat {X S S' X' : Scheme.{u}} (g : S' ⟶ S)
    (f' : X' ⟶ S') (g' : X' ⟶ X) (f : X ⟶ S) (sq : IsPullback f' g' g f) [Flat g]
    [LocallyOfFinitePresentation g] [GeometricallyReduced g] :
    IsIso (Stacks.EtaleCohomology.smallEtaleBaseChangeAb g f f' g' sq.w) :=
  Stacks.EtaleCohomology.isIso_smallEtaleBaseChangeAb_of_flat_geometricallyReduced g f' g' f sq

end SGA.SGA4.ExposeXV
