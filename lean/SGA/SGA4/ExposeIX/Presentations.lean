/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.ConstructibleSets
import SGA.SGA4.ExposeIX.Constructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ConstructibleQuasiCompact
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ModuleShriekFiniteGeneration
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.StrongSerreSets

/-!
# SGA 4, Exposé IX, 2.7 and 2.7.1: constructible sheaves are finitely presented

Let `X` be quasi-compact and quasi-separated.

* 2.7, sets: a sheaf of sets is constructible if and only if it is the coequalizer of two maps
  `H ⇉ G`, where `G` and `H` are finite sums of sheaves represented by étale `X`-schemes that are
  quasi-compact and quasi-separated.
* 2.7, modules: the same with the cokernel of one map, and the sheaves `Λ_{U,X}`.
* 2.7.1, half: such a represented sheaf is constructible.

The presentations are on the bounded étale site, which has the same sheaves as the étale site.
A finite sum of represented sheaves is represented by the sum of the schemes, and an étale scheme
that is quasi-compact and quasi-separated over `X` is of finite presentation over `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

attribute [local instance 10000] hasSheafify_smallEtale_type_succ hasSheafify_boundedSite_type_succ

/-- The category of `Λ`-modules has limits of the size of the étale site. -/
theorem hasLimitsOfSize_moduleCat_succ (Λ : Type (u + 1)) [CommRing Λ] :
    HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
  ModuleCat.hasLimitsOfSize.{u, u, u + 1}

attribute [local instance 10000] hasLimitsOfSize_moduleCat_succ

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- IX.2.7 for sheaves of sets (Stacks 09Y9): `F` is constructible if and only if it is the
coequalizer of two maps between finite sums of sheaves represented by quasi-compact and
quasi-separated étale `X`-schemes. -/
theorem isConstructibleEtaleSetSheaf_iff_presentation
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    IsConstructibleEtaleSetSheaf F ↔ HasFiniteQCSRepresentableCoequalizerPresentation
      (BigEtaleSite.containing X) (boundedObj X) ((boundedEquiv X).inverse.obj F) :=
  have h1 : CompactSpace (boundedObj X).obj := ‹CompactSpace X›
  have h2 : QuasiSeparatedSpace (boundedObj X).obj := ‹QuasiSeparatedSpace X›
  isConstructibleSetSheaf_iff_hasFiniteQCSRepresentableCoequalizerPresentation_unconditional
    (BigEtaleSite.containing X) (boundedObj X) _

/-- IX.2.7.1, "sufficient" (the sheaf of an étale scheme): if the étale scheme `W` is quasi-compact
and quasi-separated, the sheaf it represents on the bounded étale site is constructible. (SGA: `X` is
any scheme and `W` is of finite presentation over `X`; also the converse.) -/
theorem isConstructibleSetSheaf_representable
    (W : SmallEtale (BigEtaleSite.containing X) (boundedObj X).obj (boundedObj X).property)
    [CompactSpace W.obj.left.obj] [QuasiSeparatedSpace W.obj.left.obj] :
    IsConstructibleSetSheaf (BigEtaleSite.containing X) (boundedObj X)
      ((Sheaf.sheafifiedYoneda (SmallEtale.topology (BigEtaleSite.containing X) (boundedObj X).obj
        (boundedObj X).property)).obj W) :=
  have h1 : CompactSpace (boundedObj X).obj := ‹CompactSpace X›
  have h2 : QuasiSeparatedSpace (boundedObj X).obj := ‹QuasiSeparatedSpace X›
  isConstructibleSetSheaf_sheafifiedYoneda_of_qcqs (BigEtaleSite.containing X) (boundedObj X) W

/-- IX.2.7 for sheaves of modules (Stacks 095N): `F` is constructible if and only if it is the cokernel
of a map between finite sums of sheaves `Λ_{U,X}` (extension by zero of the constant sheaf), with `U`
étale over `X`, quasi-compact and quasi-separated. `Λ` is commutative and noetherian, in the next
universe. -/
theorem isConstructibleEtaleModule_iff_presentation (Λ : Type (u + 1)) [CommRing Λ]
    [IsNoetherianRing Λ] (F : EtaleModules.{u, u + 1} Λ X) :
    IsConstructibleEtaleModule Λ F ↔
      HasFiniteShriekPresentation.{u, u + 1, u + 1} (BigEtaleSite.containing X) (boundedObj X) Λ
        (fun W ↦ CompactSpace ((SmallEtale.toScheme (BigEtaleSite.containing X) (boundedObj X).obj
            (boundedObj X).property).obj W) ∧
          QuasiSeparatedSpace ((SmallEtale.toScheme (BigEtaleSite.containing X) (boundedObj X).obj
            (boundedObj X).property).obj W))
        ((SmallEtale.sheafEquiv (BigEtaleSite.containing X) X
          (BigEtaleSite.contains_containing X) (ModuleCat.{u + 1} Λ)).inverse.obj F) := by
  have h1 : CompactSpace (boundedObj X).obj := ‹CompactSpace X›
  have h2 : QuasiSeparatedSpace (boundedObj X).obj := ‹QuasiSeparatedSpace X›
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf.{u, u + 1} Λ
    (BigEtaleSite.containing X) (BigEtaleSite.contains_containing X)]
  exact isConstructibleModuleSheaf_iff_qcqsShriekPresentation (BigEtaleSite.containing X)
    (boundedObj X) Λ _

end SGA.SGA4.ExposeIX
