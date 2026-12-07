/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Algebra.Category.Grp.AB
import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Colimits

/-!
# SGA 4, Exposé I, 6.4 and 2.10

* 6.4: an adjoint functor is faithful (resp. fully faithful) if and only if the adjunction morphisms are monomorphisms
  or epimorphisms (resp. isomorphisms): mathlib.
* 2.10: pseudo-filtered colimits of abelian groups are exact: Stacks, Tag 002X.
-/

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace SGA.SGA4.ExposeI

variable {E : Type u₁} [Category.{v₁} E] {F : Type u₂} [Category.{v₂} F] {φ : E ⥤ F} {ψ : F ⥤ E}

/-- I 6.4, first part, for the left adjoint: `φ` is faithful if and only if `X → ψφ(X)` is a monomorphism for all
`X`. -/
theorem faithful_leftAdjoint_iff (adj : φ ⊣ ψ) : φ.Faithful ↔ ∀ X, Mono (adj.unit.app X) :=
  ⟨fun _ _ => inferInstance, fun _ => adj.faithful_L_of_mono_unit_app⟩

/-- I 6.4, first part, for the right adjoint: `ψ` is faithful if and only if `φψ(Y) → Y` is an epimorphism for all `Y`.
(SGA's text leaves this case to the reader.) -/
theorem faithful_rightAdjoint_iff (adj : φ ⊣ ψ) : ψ.Faithful ↔ ∀ Y, Epi (adj.counit.app Y) :=
  ⟨fun _ _ => inferInstance, fun _ => adj.faithful_R_of_epi_counit_app⟩

/-- I 6.4, second part, for the left adjoint: `φ` is fully faithful if and only if `X → ψφ(X)` is an isomorphism for
all `X`. -/
theorem fullyFaithful_leftAdjoint_iff (adj : φ ⊣ ψ) :
    (φ.Full ∧ φ.Faithful) ↔ ∀ X, IsIso (adj.unit.app X) := by
  constructor
  · rintro ⟨_, _⟩ X
    infer_instance
  · intro h
    have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
    exact ⟨adj.full_L_of_isSplitEpi_unit_app, adj.faithful_L_of_mono_unit_app⟩

/-- I 6.4, second part, for the right adjoint: `ψ` is fully faithful if and only if `φψ(Y) → Y` is an isomorphism for
all `Y`. -/
theorem fullyFaithful_rightAdjoint_iff (adj : φ ⊣ ψ) :
    (ψ.Full ∧ ψ.Faithful) ↔ ∀ Y, IsIso (adj.counit.app Y) := by
  constructor
  · rintro ⟨_, _⟩ Y
    infer_instance
  · intro h
    have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
    exact ⟨adj.full_R_of_isSplitMono_counit_app, adj.faithful_R_of_epi_counit_app⟩

/-- I 2.10: pseudo-filtered colimits of abelian groups are exact (Stacks, Tag 002X). SGA calls them pseudo-filtered
(inductive) limits. -/
theorem hasExactColimitsOfShape_ab {J : Type w} [Category.{w} J]
    (hspan : ∀ ⦃x y z : J⦄ (a : x ⟶ y) (b : x ⟶ z), ∃ (t : J) (c : y ⟶ t) (d : z ⟶ t), a ≫ c = b ≫ d)
    (hpar : ∀ ⦃x y : J⦄ (a b : x ⟶ y), ∃ (z : J) (c : y ⟶ z), a ≫ c = b ≫ c) :
    HasExactColimitsOfShape J AddCommGrpCat.{w} :=
  CategoryTheory.hasExactColimitsOfShape_of_isPseudofiltered hspan hpar

end SGA.SGA4.ExposeI
