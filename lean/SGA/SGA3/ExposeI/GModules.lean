/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import SGA.Foundations.GroupScheme.GroupFunctorDerived
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.EssentiallySmallInjectives

/-!
# SGA 3, Exposé I, §3: `O`-modules and `G`-`O`-modules

`O`-modules are mathlib's presheaves of modules `PresheafOfModules O`; `G`-`O`-modules are
`GModule O G` (`SGA.Foundations.GroupScheme.GroupFunctorModule`).

The functors `Hom_O(F, F')` and `Aut_O(F)` (3.1.4) are in `LinearHomFunctors`.
-/

universe t w v u

open CategoryTheory Opposite Limits

namespace SGA.SGA3.ExposeI

section General

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- I.3.1: the category of `O`-modules. -/
alias OModule := PresheafOfModules

/-- I.3.1.1: the category of `O`-modules is abelian. -/
@[instance_reducible]
noncomputable def abelianOModule (O : Cᵒᵖ ⥤ RingCat.{w}) : Abelian (PresheafOfModules.{t} O) :=
  inferInstance

/-- I.3.1.1: exactness of a sequence of `O`-modules is checked on sections (one direction). -/
alias shortExact_of_objectwise := PresheafOfModules.shortExact_of_objectwise

/-- I.3.1.1, the other direction: a short exact sequence of `O`-modules is short exact on the
sections over every object (evaluation preserves finite limits and colimits). -/
theorem shortExact_objectwise {S : ShortComplex (PresheafOfModules.{t} O)} (hS : S.ShortExact)
    (X : Cᵒᵖ) : (S.map (PresheafOfModules.evaluation O X)).ShortExact :=
  hS.map_of_exact _

/-- I.3.1.1: a short complex of `O`-modules is short exact if and only if it is short exact on the
sections over every object. -/
theorem shortExact_iff_objectwise (S : ShortComplex (PresheafOfModules.{t} O)) :
    S.ShortExact ↔ ∀ X, (S.map (PresheafOfModules.evaluation O X)).ShortExact :=
  ⟨fun hS X ↦ shortExact_objectwise hS X, PresheafOfModules.shortExact_of_objectwise S⟩

/-- I.3.2: the category of `G`-`O`-modules. Its objects are `O`-modules `F` with an action of `G(S)`
on `F(S)` by `O(S)`-linear maps for every `S`, compatible with restriction. -/
alias GOModule := CategoryTheory.GModule

/-- I.3.2.1: `G`-`O`-modules are the modules over the presheaf of group rings `O[G]`. -/
alias equivGroupRingModule := CategoryTheory.GModule.equivGroupRingModule

/-- I.3.2.1: the category of `G`-`O`-modules is abelian. -/
@[instance_reducible]
noncomputable def abelianGOModule (O : Cᵒᵖ ⥤ RingCat.{w}) (G : Cᵒᵖ ⥤ GrpCat.{w}) :
    Abelian (GModule.{t} O G) := inferInstance

/-- I.5.2: a short exact sequence of `G`-`O`-modules is short exact on sections over every `S`. -/
theorem shortExact_sections {S : ShortComplex (GModule.{t} O G)} (hS : S.ShortExact) (U : Cᵒᵖ) :
    (S.map (GModule.sectionsFunctor U)).ShortExact :=
  GModule.shortExact_sections hS U

end General

section Small

variable {C : Type u} [SmallCategory C] (O : Cᵒᵖ ⥤ RingCat.{u}) (G : Cᵒᵖ ⥤ GrpCat.{u})

/-- I.3.1.1 and I.3.1.2: if `C` is small, the category of `O`-modules satisfies (AB 5) and has a
generator. -/
theorem isGrothendieckAbelian_oModule : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} O) :=
  PresheafOfModules.isGrothendieckAbelian_of_essentiallySmall O

/-- I.3.1.2: if `C` is small, there are enough injective `O`-modules. -/
theorem enoughInjectives_oModule : EnoughInjectives (PresheafOfModules.{u} O) :=
  PresheafOfModules.enoughInjectives_of_essentiallySmall O

/-- I.3.1.2.1: a section `x` of an `O`-module `F` over `S` defines a unique morphism to `F` from the
free module `O_S` on the functor of points of `S`. -/
noncomputable def freeModuleHomEquiv {F : PresheafOfModules.{u} O} {S : C} :
    ((PresheafOfModules.free O).obj (yoneda.obj S) ⟶ F) ≃ F.obj (op S) :=
  PresheafOfModules.freeYonedaEquiv

/-- I.3.2.1: if `C` is small, the category of `G`-`O`-modules satisfies (AB 5) and has a
generator. -/
theorem isGrothendieckAbelian_gOModule : IsGrothendieckAbelian.{u} (GModule.{u} O G) :=
  have := PresheafOfModules.isGrothendieckAbelian_of_essentiallySmall (groupRing O G)
  IsGrothendieckAbelian.of_equivalence (GModule.equivGroupRingModule (O := O) (G := G)).symm

/-- I.3.2.1: if `C` is small, there are enough injective `G`-`O`-modules. -/
instance enoughInjectives_gOModule : EnoughInjectives (GModule.{u} O G) :=
  have := isGrothendieckAbelian_gOModule O G
  inferInstance

end Small

end SGA.SGA3.ExposeI
