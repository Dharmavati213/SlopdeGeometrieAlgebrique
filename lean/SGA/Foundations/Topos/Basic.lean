/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.PUnit
import StacksFrontier.CategoryTheory.Sites.Topos.MorphismsOfTopoi

/-!
# Grothendieck topoi

A category `E` is a *Grothendieck topos* (relative to a universe `w`) if it is equivalent to the
category `Sheaf J (Type w)` of sheaves of sets on a small site `(C, J)`, `C : Type w`
(SGA 4 IV 1.1; Stacks 00XA). Neither mathlib nor the Stacks Project in Lean has a notion of
topos: they work with `Sheaf J (Type w)` directly and state their results for it. This file
gives the definition, its invariance under equivalence, the basic examples, and the
transport of the existence of limits and colimits.

Giraud's characterization of topoi by exactness properties (SGA 4 IV 1.2) is not formalized;
the direction "a topos has a site with finite limits and a subcanonical topology" is Stacks
03CI (`IsGrothendieckTopos.exists_subcanonical_hasFiniteLimits`).

## Main definitions

* `CategoryTheory.IsGrothendieckTopos.{w} E`: `E` is equivalent to the sheaves on a small site.

## Main results

* `IsGrothendieckTopos.of_equivalence`: invariance under equivalence.
* `isGrothendieckTopos_sheaf`, `isGrothendieckTopos_sheaf_of_isDenseSubsite`,
  `isGrothendieckTopos_sheaf_of_essentiallySmall`, `isGrothendieckTopos_sheaf_max`: sheaves on
  a small site, on a site with a small dense subsite (SGA's `𝒰`-sites, II 3.0.2), on an
  essentially small site, and on any site with sheaves in `Type (max u v)`.
* `isGrothendieckTopos_presheaf`, `isGrothendieckTopos_type`: presheaf categories and the
  punctual topos `Type w`.
* `IsGrothendieckTopos.hasLimitsOfSize`, `IsGrothendieckTopos.hasColimitsOfSize`.
* `IsGrothendieckTopos.exists_subcanonical_hasFiniteLimits` (Stacks 03CI).
-/

universe w v u v' u'

namespace CategoryTheory

open Limits

/-- A category `E` is a *Grothendieck topos* relative to the universe `w` if it is equivalent to
the category of sheaves of sets `Sheaf J (Type w)` on a small site `(C, J)` with `C : Type w`
(SGA 4 IV 1.1; Stacks 00XA). -/
def IsGrothendieckTopos (E : Type u) [Category.{v} E] : Prop :=
  ∃ (C : Type w) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ Sheaf J (Type w))

namespace IsGrothendieckTopos

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E']

/-- A category equivalent to a topos is a topos. -/
theorem of_equivalence (h : IsGrothendieckTopos.{w} E) (e : E' ≌ E) :
    IsGrothendieckTopos.{w} E' := by
  obtain ⟨C, _, J, ⟨e'⟩⟩ := h
  exact ⟨C, inferInstance, J, ⟨e.trans e'⟩⟩

/-- Being a topos is invariant under equivalence. -/
theorem iff_of_equivalence (e : E' ≌ E) :
    IsGrothendieckTopos.{w} E' ↔ IsGrothendieckTopos.{w} E :=
  ⟨fun h ↦ h.of_equivalence e.symm, fun h ↦ h.of_equivalence e⟩

/-- A topos has all `w`-small limits (SGA 4 IV 1.1.2 a), and II 4.1). -/
theorem hasLimitsOfSize (h : IsGrothendieckTopos.{w} E) : HasLimitsOfSize.{w, w} E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := h
  exact Adjunction.has_limits_of_equivalence e.functor

/-- A topos has all `w`-small colimits (SGA 4 IV 1.1.2 b), and II 4.1). -/
theorem hasColimitsOfSize (h : IsGrothendieckTopos.{w} E) : HasColimitsOfSize.{w, w} E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := h
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  have : HasColimitsOfSize.{w, w} (Sheaf J (Type w)) := Sheaf.instHasColimitsOfSize
  exact Adjunction.has_colimits_of_equivalence e.functor

/-- SGA 4 IV 1.2, i) ⇒ i') (Stacks 03CI): a topos is equivalent to the category of sheaves on a
small site with finite limits whose topology is subcanonical. -/
theorem exists_subcanonical_hasFiniteLimits (h : IsGrothendieckTopos.{w} E) :
    ∃ (D : Type w) (_ : SmallCategory D) (K : GrothendieckTopology D) (_ : K.Subcanonical)
      (_ : HasFiniteLimits D), Nonempty (E ≌ Sheaf K (Type w)) := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := h
  obtain ⟨D, _, K, G, _, hK, hD, -, -⟩ :=
    GrothendieckTopology.exists_isDenseSubsite_subcanonical_hasFiniteLimits_representable J
      (ι := PEmpty) PEmpty.elim
  exact ⟨D, inferInstance, K, hK, hD, ⟨e.trans (Functor.IsDenseSubsite.sheafEquiv J K G _)⟩⟩

end IsGrothendieckTopos

/-- The sheaves of sets on a small site form a topos. -/
theorem isGrothendieckTopos_sheaf {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    IsGrothendieckTopos.{w} (Sheaf J (Type w)) :=
  ⟨C, inferInstance, J, ⟨Equivalence.refl⟩⟩

/-- The sheaves of sets on a site `(C, J)` (with `w`-small hom sets) admitting a small dense
subsite `G : C₀ ⥤ C` form a topos. This covers SGA's `𝒰`-sites (SGA 4 II 3.0.2) when the
topologically generating family is the image of a dense subsite, e.g. mathlib's small étale site
of a scheme through its affine objects. -/
theorem isGrothendieckTopos_sheaf_of_isDenseSubsite {C₀ : Type w} [SmallCategory C₀]
    {C : Type u} [Category.{w} C] (G : C₀ ⥤ C) (J₀ : GrothendieckTopology C₀)
    (J : GrothendieckTopology C) [G.IsDenseSubsite J₀ J] :
    IsGrothendieckTopos.{w} (Sheaf J (Type w)) :=
  (isGrothendieckTopos_sheaf J₀).of_equivalence (Functor.IsDenseSubsite.sheafEquiv J₀ J G _).symm

/-- The sheaves of sets on an essentially small site form a topos. -/
theorem isGrothendieckTopos_sheaf_of_essentiallySmall {C : Type u} [Category.{w} C]
    [EssentiallySmall.{w} C] (J : GrothendieckTopology C) :
    IsGrothendieckTopos.{w} (Sheaf J (Type w)) :=
  isGrothendieckTopos_sheaf_of_isDenseSubsite (equivSmallModel C).inverse
    ((equivSmallModel C).inverse.inducedTopology J) J

/-- The sheaves of sets on any site `(C, J)`, `C : Type u` with hom sets in `Type v`, form a
topos relative to the universe `max u v` (Stacks 03CI). -/
theorem isGrothendieckTopos_sheaf_max {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    IsGrothendieckTopos.{max u v} (Sheaf J (Type (max u v))) := by
  obtain ⟨D, _, K, G, _, -, -, -, -⟩ :=
    GrothendieckTopology.exists_isDenseSubsite_subcanonical_hasFiniteLimits_representable J
      (ι := PEmpty) PEmpty.elim
  exact (isGrothendieckTopos_sheaf K).of_equivalence (Functor.IsDenseSubsite.sheafEquiv J K G _)

/-- The presheaves of sets on a small category form a topos (SGA 4 IV 2.6): they are the
sheaves for the coarsest topology. -/
theorem isGrothendieckTopos_presheaf (C : Type w) [SmallCategory C] :
    IsGrothendieckTopos.{w} (Cᵒᵖ ⥤ Type w) :=
  (isGrothendieckTopos_sheaf (⊥ : GrothendieckTopology C)).of_equivalence
    (sheafBotEquivalence _).symm

/-- The punctual topos: the category of sets `Type w` is a topos (SGA 4 IV 2.2), the presheaves
on the one-point category. -/
theorem isGrothendieckTopos_type : IsGrothendieckTopos.{w} (Type w) := by
  refine (isGrothendieckTopos_presheaf (Discrete PUnit.{w + 1})).of_equivalence ?_
  exact (Functor.equiv (C := Type w)).symm.trans
    ((Equivalence.congrLeft (Discrete.opposite PUnit.{w + 1}).symm))

end CategoryTheory
