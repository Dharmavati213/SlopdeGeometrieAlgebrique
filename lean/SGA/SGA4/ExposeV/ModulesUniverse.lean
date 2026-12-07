/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeV.EnlargingUniverse
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftInjectiveSeparator
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftFiniteColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# SGA 4 V 1.9 and 2.5: modules in a larger universe

`R` is a sheaf of rings on a small site, not always commutative. The functor `moduleULift` sends sheaves of `R`-modules in the universe `u` to sheaves of
`R`-modules in the universe `max u t`. SGA calls it `ε`.

* `moduleULift_imagesGenerate`, `moduleULift_subobjectsDescend`: the conditions 1) and a) of V 0.5 hold.
* V 1.9 1): `preservesLimit_moduleULift`, `preservesColimit_moduleULift`, `moduleULift_full`, `moduleULift_faithful`, `moduleULift_reflectsIsomorphisms`.
* V 1.9 3): `preservesInjectiveObjects_moduleULift`.
* V 2.5.1.1: `bijective_mapExt_moduleULift`, the groups `Ext^q` do not change.
-/

universe w t u u₃ v₃

open CategoryTheory Limits Stacks.SheafOfModules

namespace SGA.SGA4.ExposeV

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

attribute [local instance] siteHasSheafify siteWEqualsLocallyBijective

/-- Sheaves of modules in the larger universe form a Grothendieck abelian category. -/
theorem isGrothendieckAbelian_sheafOfModules_max : IsGrothendieckAbelian.{max u t} (SheafOfModules.{max u t} R) :=
  SheafOfModules.isGrothendieckAbelian_of_univLE.{max u t} R

attribute [local instance] isGrothendieckAbelian_sheafOfModules_max

/-- V.1.9 1): modules in a larger universe, the functor is full. -/
theorem moduleULift_full : (moduleULift.{max u t, u} R).Full :=
  (moduleULiftFullyFaithful.{max u t, u} R).full

/-- V.1.9 1): modules in a larger universe, the functor is faithful. -/
theorem moduleULift_faithful : (moduleULift.{max u t, u} R).Faithful :=
  (moduleULiftFullyFaithful.{max u t, u} R).faithful

attribute [local instance] moduleULift_full moduleULift_faithful

/-- V.1.9 1): modules in a larger universe, the functor is conservative. -/
theorem moduleULift_reflectsIsomorphisms : (moduleULift.{max u t, u} R).ReflectsIsomorphisms :=
  inferInstance

/-- The functor to modules in a larger universe keeps finite limits. -/
theorem preservesFiniteLimits_moduleULift : PreservesFiniteLimits (moduleULift.{max u t, u} R) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- The functor to modules in a larger universe keeps finite colimits. -/
theorem preservesFiniteColimits_moduleULift' : PreservesFiniteColimits (moduleULift.{max u t, u} R) :=
  Stacks.SheafOfModules.preservesFiniteColimits_moduleULift.{max u t, u} R

attribute [local instance] preservesFiniteLimits_moduleULift preservesFiniteColimits_moduleULift'

/-- V.0.5, 1), for modules in a larger universe: the free modules `R_U`, `U` an object of the site, generate. -/
theorem moduleULift_imagesGenerate : ImagesGenerate (moduleULift.{max u t, u} R) := by
  refine ⟨⊤, fun X Y f g hfg => by simpa using hfg X trivial (𝟙 X), fun X Y f g hfg => ?_⟩
  refine isSeparating_extensionByZeroUnit.{t} R _ _ ?_
  rintro _ ⟨U⟩ h
  rw [← cancel_epi (extensionByZeroUnitIsoModuleULift.{t} R U).hom, ← Category.assoc, ← Category.assoc]
  exact hfg _ (ObjectProperty.strictMap_obj (P := ⊤) _ trivial) _

/-- V.0.5, a), for modules in a larger universe: a submodule of a module of the universe `u` is isomorphic to a module of this universe. -/
theorem moduleULift_subobjectsDescend : SubobjectsDescend (moduleULift.{max u t, u} R) := by
  intro Y Z i _
  obtain ⟨Y', j, e, he⟩ := exists_moduleULift_descent.{max u t, u} R i
  refine ⟨Y', j, e, ?_, he⟩
  have : Mono ((moduleULift.{max u t, u} R).map j) := by
    rw [← he]
    exact mono_comp _ _
  exact (moduleULift.{max u t, u} R).mono_of_mono_map this

/-- V.1.9 1): the functor to modules in a larger universe keeps all limits which exist. -/
theorem preservesLimit_moduleULift {K : Type u₃} [Category.{v₃} K] (D : K ⥤ SheafOfModules.{u} R) :
    PreservesLimit D (moduleULift.{max u t, u} R) :=
  preservesLimit_of_imagesGenerate.{max u t} _ (moduleULift_imagesGenerate.{t} R) D

/-- V.1.9 1): the functor to modules in a larger universe keeps all colimits which exist. -/
theorem preservesColimit_moduleULift {K : Type u₃} [Category.{v₃} K] (D : K ⥤ SheafOfModules.{u} R) :
    PreservesColimit D (moduleULift.{max u t, u} R) :=
  preservesColimit_of_subobjectsDescend.{u, t} _ (moduleULift_imagesGenerate.{t} R) (moduleULift_subobjectsDescend.{t} R) D

/-- V.1.9 3): an injective sheaf of modules stays injective in a larger universe. -/
theorem preservesInjectiveObjects_moduleULift : (moduleULift.{max u t, u} R).PreservesInjectiveObjects :=
  preservesInjectiveObjects_of_subobjectsDescend.{max u t} _ (moduleULift_imagesGenerate.{t} R) (moduleULift_subobjectsDescend.{t} R)

attribute [local instance] preservesInjectiveObjects_moduleULift

/-- V.2.5.1.1: `Ext^q(M, N)` does not change in a larger universe. -/
theorem bijective_mapExt_moduleULift [HasExt.{w} (SheafOfModules.{u} R)] [HasExt.{w} (SheafOfModules.{max u t} R)]
    (M N : SheafOfModules.{u} R) (q : ℕ) :
    Function.Bijective ((moduleULift.{max u t, u} R).mapExtAddHom M N q) :=
  Functor.mapExt_bijective_of_preservesInjectiveObjects _ M N q

end SGA.SGA4.ExposeV
