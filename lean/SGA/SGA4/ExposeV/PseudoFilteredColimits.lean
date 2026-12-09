/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeV.FilteredColimitsAxiom
import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Colimits

/-!
# SGA 4, Exposé V, 0.1 with "pseudo-filtered"

SGA's condition (ii) of V 0.1 asks that small *pseudo-filtered* colimits (I 2.7: every span is
completed to a commutative square, and every pair of parallel arrows is equalized by some arrow)
commute with finite limits. `unionsMeet_iff` proves V 0.1 with "filtered". A pseudo-filtered
category is a sum of filtered categories, its connected components, and sums are exact under AB 5
(Stacks' `hasExactColimitsOfShape_of_isPseudofiltered`, Tag 04B0). So the two forms of (ii) agree,
and `unionsMeet_iff_pseudofiltered` is V 0.1 as SGA states it (without the generator).
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A]

/-- An abelian category with small sums has all small colimits. -/
theorem hasColimitsOfSize_of_hasCoproducts : HasColimitsOfSize.{w, w} A :=
  has_colimits_of_hasCoequalizers_and_coproducts

attribute [local instance] hasColimitsOfSize_of_hasCoproducts

/-- **V 0.1**, (i) ⇔ (ii), with "pseudo-filtered" as in SGA: in an abelian category with small sums,
AB 5 holds iff colimits over small pseudo-filtered categories commute with finite limits. -/
theorem unionsMeet_iff_pseudofiltered :
    UnionsMeet.{w} A ↔ ∀ (J : Type w) [SmallCategory J],
      (∀ ⦃x y z : J⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : J) (c : y ⟶ t) (d : z ⟶ t), a ≫ c = b ≫ d) →
      (∀ ⦃x y : J⦄ (a b : x ⟶ y), ∃ (z : J) (c : y ⟶ z), a ≫ c = b ≫ c) →
      HasExactColimitsOfShape J A := by
  rw [unionsMeet_iff]
  refine ⟨fun h J _ hspan hpar ↦ hasExactColimitsOfShape_of_isPseudofiltered hspan hpar,
    fun h ↦ ⟨fun J _ _ ↦ h J (fun _ _ _ a b ↦ IsFiltered.span a b) fun _ _ a b ↦
      ⟨IsFiltered.coeq a b, IsFiltered.coeqHom a b, IsFiltered.coeq_condition a b⟩⟩⟩

end SGA.SGA4.ExposeV
