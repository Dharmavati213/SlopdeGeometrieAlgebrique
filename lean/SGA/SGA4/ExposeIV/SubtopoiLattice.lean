/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Order.CompleteLattice.Basic
import SGA.SGA4.ExposeIV.SubtopoiIntersections

/-!
# SGA 4, Exposé IV, 9.1.2 c) and 9.1.5: the ordered set of subtopoi

* 9.1.2 c): the ordered set of subtopoi of `Sh(C, J)` is the ordered set of the topologies finer
  than `J`, turned around (`subtopoiOrderIso`). So it is a small complete lattice.
* 9.1.5: for an embedding of topoi, the functor on points is fully faithful.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- The subtopoi of `Sh(C, J)`, ordered by inclusion. -/
abbrev Subtopoi : Type (w + 1) := {P : ObjectProperty (Sheaf J (Type w)) // IsSubtopos J P}

variable {J}

/-- The subtopos of a finer topology. -/
def subtoposOfTopology (T : Set.Ici J) : Subtopoi J :=
  ⟨fun F => Presheaf.IsSheaf T.1 F.obj,
    (subtoposTopologyStatement C J _).2 ⟨T.1, T.2, fun _ => Iff.rfl⟩⟩

/-- A topology is finer than another if it has fewer sheaves. -/
theorem le_of_subtoposOfTopology_le {T T' : Set.Ici J}
    (h : subtoposOfTopology T ≤ subtoposOfTopology T') : T' ≤ T := by
  -- the topology `T ⊔ T'` has the same sheaves as `T`
  have hs : T.1 ⊔ T'.1 = T.1 := by
    refine topology_eq_iff_same_sheaves.2 fun F => ?_
    constructor
    · exact fun hF => Presieve.isSheaf_of_le _ le_sup_left hF
    · intro hF
      let F' : Sheaf J (Type w) :=
        ⟨F, (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _ T.2 hF)⟩
      have hF' : Presieve.IsSheaf T'.1 F := (isSheaf_iff_isSheaf_of_type _ _).1
        (h F' ((isSheaf_iff_isSheaf_of_type _ _).2 hF))
      have hsup : T.1 ⊔ T'.1 = ⨆ b : Bool, cond b T.1 T'.1 := by
        rw [iSup_bool_eq]
        rfl
      rw [hsup, isSheaf_iSup_iff]
      rintro (_ | _)
      · exact hF'
      · exact hF
  exact (le_sup_right.trans hs.le : T'.1 ≤ T.1)

/-- IV.9.1.2 c): the subtopoi of `Sh(C, J)` correspond to the topologies finer than `J`, and a
larger subtopos corresponds to a coarser topology. -/
noncomputable def subtopoiOrderIso : (Set.Ici J)ᵒᵈ ≃o Subtopoi J where
  toEquiv := Equiv.ofBijective (fun T => subtoposOfTopology (OrderDual.ofDual T)) ⟨fun T T' h =>
      congrArg OrderDual.toDual (le_antisymm (le_of_subtoposOfTopology_le h.le)
        (le_of_subtoposOfTopology_le h.ge)), fun P => by
      obtain ⟨T, hT, hP⟩ := (subtoposTopologyStatement C J P.1).1 P.2
      exact ⟨OrderDual.toDual ⟨T, hT⟩, Subtype.ext (funext fun F => propext (hP F).symm)⟩⟩
  map_rel_iff' {T T'} := by
    refine ⟨fun h => le_of_subtoposOfTopology_le h, fun h F hF => ?_⟩
    exact (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _ h
      ((isSheaf_iff_isSheaf_of_type _ _).1 hF))

/-- IV.9.1.2 c): the subtopoi of `Sh(C, J)` form a small set. -/
theorem small_subtopoi : Small.{w} (Subtopoi J) :=
  small_map (subtopoiOrderIso (J := J)).symm.toEquiv

/-- IV.9.1.3: the greatest lower bound of a family of subtopoi is their intersection. -/
theorem isGLB_iInf_subtopoi {I : Type*} (P : I → Subtopoi J) :
    IsGLB (Set.range P) ⟨fun F => ∀ i, (P i).1 F, isSubtopos_iInf _ fun i => (P i).2⟩ := by
  refine ⟨?_, fun Q hQ F hF i => hQ (Set.mem_range_self i) F hF⟩
  rintro _ ⟨i, rfl⟩ F hF
  exact hF i

/-- IV.9.1.2 c): the subtopoi of `Sh(C, J)`, ordered by inclusion, form a complete lattice. -/
theorem nonempty_completeLattice_subtopoi : Nonempty {L : CompleteLattice (Subtopoi J) //
    L.toPartialOrder = Subtype.partialOrder _} := by
  let : InfSet (Subtopoi J) :=
    ⟨fun s => ⟨fun F => ∀ P : s, P.1.1 F, isSubtopos_iInf _ fun P : s => P.1.2⟩⟩
  exact ⟨completeLatticeOfInf (Subtopoi J) fun s => by
    have h := isGLB_iInf_subtopoi (fun P : s => P.1)
    rw [Subtype.range_coe] at h
    exact h, rfl⟩

end

section Points

variable {E E' : Type (w + 1)} [Category.{w} E] [Category.{w} E']

/-- IV.9.1.5: for an embedding `i : E' → E` of topoi, the functor from the points of `E'` to the
points of `E` is fully faithful. Points are the morphisms from the topos of sets, and maps of points
are the transformations of the direct images. -/
theorem points_whiskerRight_bijective (i : MorphismOfTopoi E' E) (hi : i.IsEmbedding)
    (p p' : MorphismOfTopoi (Type w) E') : Function.Bijective
      fun α : p.pushforward ⟶ p'.pushforward => Functor.whiskerRight α i.pushforward :=
  whiskerRight_bijective i hi p p'

end Points

end SGA.SGA4.ExposeIV
