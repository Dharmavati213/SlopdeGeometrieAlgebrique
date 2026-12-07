/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.LeftExact
import SGA.Foundations.Topos.LeftExactLocalization

/-!
# SGA 4, Exposé II, 5.5: topologies and left exact localizations

Let `C` be a small category. SGA 5.5 (Giraud): topologies on `C` correspond one to one to the full
subcategories of the presheaves of sets on `C` whose inclusion has a left exact left adjoint. The
topology `T` goes to its sheaves; the subcategory goes to the topology whose covering sieves are the
sieves that the left adjoint sends to isomorphisms.

* `LeftExactSubcategory`: these subcategories.
* `topologyEquivLeftExactSubcategory`: 5.5.
* `mem_topologyOfSubcategory_iff`: the covering sieves.
-/

universe w

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

variable {C : Type w} [SmallCategory C]

/-- II.5.5.0: a full subcategory `P` of the presheaves on `C`, closed under isomorphisms, whose
inclusion has a left adjoint that keeps finite limits. -/
structure LeftExactSubcategory (C : Type w) [SmallCategory C] where
  /-- the objects of the subcategory -/
  P : ObjectProperty (Cᵒᵖ ⥤ Type w)
  isClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms
  isRightAdjoint : P.ι.IsRightAdjoint
  preservesFiniteLimits : PreservesFiniteLimits P.ι.leftAdjoint

attribute [instance] LeftExactSubcategory.isClosedUnderIsomorphisms
  LeftExactSubcategory.isRightAdjoint LeftExactSubcategory.preservesFiniteLimits

theorem LeftExactSubcategory.ext' {E E' : LeftExactSubcategory C} (h : E.P = E'.P) : E = E' := by
  obtain ⟨P, h₁, h₂, h₃⟩ := E
  obtain ⟨P', h₁', h₂', h₃'⟩ := E'
  obtain rfl : P = P' := h
  rfl

/-- II.5.5.0, the map `Φ`: the sheaves of a topology. -/
def subcategoryOfTopology (J : GrothendieckTopology C) : LeftExactSubcategory C where
  P := Presheaf.IsSheaf J
  isClosedUnderIsomorphisms := ⟨fun e h => (Presheaf.isSheaf_of_iso_iff e).1 h⟩
  isRightAdjoint := (sheafificationAdjunction J (Type w)).isRightAdjoint
  preservesFiniteLimits := by
    have h : (sheafToPresheaf J (Type w)).IsRightAdjoint :=
      (sheafificationAdjunction J (Type w)).isRightAdjoint
    have e : presheafToSheaf J (Type w) ≅ (sheafToPresheaf J (Type w)).leftAdjoint :=
      (sheafificationAdjunction J (Type w)).leftAdjointUniq
        (Adjunction.ofIsRightAdjoint (sheafToPresheaf J (Type w)))
    have : PreservesFiniteLimits (sheafToPresheaf J (Type w)).leftAdjoint :=
      preservesFiniteLimits_of_natIso e
    exact this

/-- II.5.5.0, the map `Ψ`: the topology defined by a subcategory. -/
noncomputable def topologyOfSubcategory (E : LeftExactSubcategory C) : GrothendieckTopology C :=
  LeftExactLocalization.topology (Adjunction.ofIsRightAdjoint E.P.ι)

/-- II.5.5.0: the covering sieves of the topology defined by a subcategory are the sieves whose
inclusion is sent to an isomorphism by the left adjoint of the inclusion. -/
theorem mem_topologyOfSubcategory_iff (E : LeftExactSubcategory C) {X : C} (S : Sieve X) :
    S ∈ topologyOfSubcategory E X ↔ IsIso (E.P.ι.leftAdjoint.map S.functorInclusion) :=
  LeftExactLocalization.mem_topology_iff _ S

/-- II.5.5 (Giraud): topologies on a small category `C` correspond one to one to the full
subcategories of presheaves whose inclusion has a left exact left adjoint. -/
noncomputable def topologyEquivLeftExactSubcategory :
    GrothendieckTopology C ≃ LeftExactSubcategory C where
  toFun := subcategoryOfTopology
  invFun := topologyOfSubcategory
  left_inv J := by
    refine topology_eq_iff_same_sheaves.2 fun F => ?_
    rw [← isSheaf_iff_isSheaf_of_type, ← isSheaf_iff_isSheaf_of_type]
    refine (LeftExactLocalization.isSheaf_iff_essImage (Adjunction.ofIsRightAdjoint
      (subcategoryOfTopology J).P.ι) F).trans ?_
    exact ⟨fun ⟨G, ⟨e⟩⟩ => (Presheaf.isSheaf_of_iso_iff e).1 G.property,
      fun h => ⟨⟨F, h⟩, ⟨Iso.refl _⟩⟩⟩
  right_inv E := by
    refine LeftExactSubcategory.ext' (funext fun F => propext ?_)
    refine (LeftExactLocalization.isSheaf_iff_essImage
      (Adjunction.ofIsRightAdjoint E.P.ι) F).trans ?_
    exact ⟨fun ⟨G, ⟨e⟩⟩ => E.P.prop_of_iso e G.property, fun h => ⟨⟨F, h⟩, ⟨Iso.refl _⟩⟩⟩

end SGA.SGA4.ExposeII
