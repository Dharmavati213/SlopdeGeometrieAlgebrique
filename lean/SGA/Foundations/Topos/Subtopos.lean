/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/CategoryTheory/Sites/Subtopos/Subtopoi.lean
-- They were changed for this repository.
import StacksFrontier.CategoryTheory.Sites.Subtopos.Defs
import StacksFrontier.CategoryTheory.Sites.Subtopos.Embedding

/-!
# Subtopoi defined by finer topologies

For topologies `J ≤ J'` on a category `C`, the inclusion `Sh(C, J') ⊆ Sh(C, J)`, with
`J'`-sheafification as inverse image, is an embedding of topoi; hence the `J'`-sheaves form a
subtopos of `Sh(C, J)` (Stacks 08LV; SGA 4 IV 9.1.2 c), one direction). The proof is the one Stacks
gives for the closed complement (Stacks 08LY), for an arbitrary finer topology.

## Main definitions

* `CategoryTheory.GrothendieckTopology.morphismOfTopoiOfLE`: the embedding `Sh(C, J') → Sh(C, J)`.

## Main results

* `CategoryTheory.GrothendieckTopology.isSubtopos_isSheaf_of_le`: the `J'`-sheaves form a subtopos
  of `Sh(C, J)`.
-/

universe v u

open CategoryTheory Limits

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C}

/-- For `J ≤ J'`, the morphism of topoi `Sh(C, J') → Sh(C, J)` whose direct image is the inclusion
and whose inverse image is `J'`-sheafification. -/
@[simps]
noncomputable def morphismOfTopoiOfLE (h : J ≤ J') :
    MorphismOfTopoi (Sheaf J' (Type (max u v))) (Sheaf J (Type (max u v))) where
  pushforward := ObjectProperty.ιOfLE fun _ hF ↦ hF.of_le h
  inverseImage := sheafToPresheaf J (Type (max u v)) ⋙ presheafToSheaf J' (Type (max u v))
  adj := Adjunction.restrictFullyFaithful
    (sheafificationAdjunction J' (Type (max u v)))
    (fullyFaithfulSheafToPresheaf J (Type (max u v))) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)
  preservesFiniteLimits := by
    have : PreservesLimits (sheafToPresheaf J (Type (max u v))) :=
      (sheafificationAdjunction J (Type (max u v))).rightAdjoint_preservesLimits
    exact comp_preservesFiniteLimits _ _

/-- For `J ≤ J'`, the morphism of topoi `Sh(C, J') → Sh(C, J)` is an embedding. -/
theorem isEmbedding_morphismOfTopoiOfLE (h : J ≤ J') : (morphismOfTopoiOfLE h).IsEmbedding :=
  ⟨ObjectProperty.full_ιOfLE fun _ hF ↦ hF.of_le h,
    ObjectProperty.faithful_ιOfLE fun _ hF ↦ hF.of_le h⟩

/-- For `J ≤ J'`, the `J`-sheaves which are `J'`-sheaves form a subtopos of `Sh(C, J)`
(SGA 4 IV 9.1.2 c), the direction "a finer topology defines a subtopos"). -/
theorem isSubtopos_isSheaf_of_le (h : J ≤ J') :
    IsSubtopos J (fun F : Sheaf J (Type (max u v)) ↦ Presheaf.IsSheaf J' F.obj) := by
  refine ⟨C, inferInstance, J', morphismOfTopoiOfLE h, isEmbedding_morphismOfTopoiOfLE h, ?_⟩
  funext G
  refine propext ⟨?_, fun hG ↦ ⟨⟨G.obj, hG⟩, ⟨ObjectProperty.isoMk _ (Iso.refl G.obj)⟩⟩⟩
  rintro ⟨H, ⟨e⟩⟩
  exact (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf J (Type (max u v))).mapIso e)).1 H.property

end CategoryTheory.GrothendieckTopology
