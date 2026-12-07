/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.InjectiveSheafVanishing

/-!
# SGA 4, Exposé V, 3.1, first part

An injective sheaf is injective as a presheaf (Stacks, Tag 03OV).
-/

open CategoryTheory

universe v u v' u'

namespace SGA.SGA4.ExposeV

/-- V 3.1, first part: the inclusion of sheaves in presheaves sends injectives to injectives. SGA states it for sheaves of
modules over a sheaf of rings `A` on a site; here the sheaves have values in any category `𝒜` for which sheafification
exists, so for modules `A` is constant. -/
theorem sheafToPresheaf_preservesInjectiveObjects {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (𝒜 : Type u') [Category.{v'} 𝒜] [HasSheafify J 𝒜] : (sheafToPresheaf J 𝒜).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (sheafificationAdjunction J 𝒜)

end SGA.SGA4.ExposeV
