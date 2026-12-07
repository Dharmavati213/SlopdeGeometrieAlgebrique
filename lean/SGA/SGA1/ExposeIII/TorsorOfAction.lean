/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.FirstCohomologyClassification.Classification
import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.GlobalGeneratorsAndTriviality

/-!
# The class of a principal homogeneous sheaf under an abelian sheaf

SGA 1 III.5 recalls that a principal homogeneous sheaf `𝒫` under a sheaf of commutative groups `𝒢`
on a space `T` has a class `c(𝒫) ∈ H¹(T, 𝒢)`, which vanishes if and only if `𝒫` has a section.
The Stacks Project in Lean has the classification of torsors (Tag 02FQ,
`Stacks.Cohomology.SheafTorsor.torsorClassEquivSheafCohomologyOne`) for its structure
`Stacks.Cohomology.SheafTorsor.Torsor`. This file packages a sheaf of sets with a simply transitive
action of an abelian sheaf, given on sections over every open, as such a torsor
(`torsorOfAction`), and proves that the class of a torsor vanishes if and only if it has a global
section (`torsorClass_eq_zero_iff`).
-/

universe u

open CategoryTheory Opposite TopologicalSpace
open Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

variable {W : TopCat.{u}}

/-- A sheaf of types on a space, as a sheaf of sets in the sense of the torsor library of the
Stacks Project in Lean. -/
def sheafOfSetsOfSheaf (F : TopCat.Sheaf (Type u) W) : Stacks.SpaceTorsor.SheafOfSets W where
  obj V := F.obj.obj (op V)
  res hle := F.obj.map (homOfLE hle).op
  res_self V s := by
    rw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from rfl, F.obj.map_id]
    rfl
  res_comp h₁ h₂ s := by
    rw [show (homOfLE (h₁.trans h₂)).op = (homOfLE h₂).op ≫ (homOfLE h₁).op from rfl,
      F.obj.map_comp]
    rfl
  isSheaf := by
    intro V I U hU hcover
    constructor
    · intro s t hst
      exact F.eq_of_locally_eq' U V (fun k ↦ homOfLE (hU k)) hcover.le s t fun k ↦
        congrArg (fun z ↦ z.1 k) hst
    · intro sf
      obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' U V (fun k ↦ homOfLE (hU k)) hcover.le sf.1
        fun k l ↦ sf.2 k l (U k ⊓ U l) inf_le_left inf_le_right
      exact ⟨s, Subtype.ext (funext hs)⟩

variable (H : TopCat.Sheaf AddCommGrpCat.{u} W)

/-- A sheaf of sets `F` on which an abelian sheaf `H` acts simply transitively over every open,
compatibly with restriction, and which has sections locally, is a torsor under `H`. -/
def torsorOfAction (F : TopCat.Sheaf (Type u) W)
    (act : ∀ V : Opens W, H.presheaf.obj (op V) → F.obj.obj (op V) → F.obj.obj (op V))
    (hzero : ∀ V s, act V 0 s = s)
    (hadd : ∀ V g g' s, act V (g + g') s = act V g (act V g' s))
    (hres : ∀ (V V' : Opens W) (hle : V' ≤ V) g s,
      F.obj.map (homOfLE hle).op (act V g s) =
        act V' (H.presheaf.map (homOfLE hle).op g) (F.obj.map (homOfLE hle).op s))
    (hunique : ∀ V s t, ∃! g, act V g s = t)
    (hne : ∀ y : W, ∃ V : Opens W, y ∈ V ∧ Nonempty (F.obj.obj (op V))) : Torsor W H where
  F := sheafOfSetsOfSheaf F
  action :=
    { act := fun {V} g s ↦ act V g.toAdd s
      one_act := fun {V} s ↦ hzero V s
      mul_act := fun {V} g g' s ↦ hadd V g.toAdd g'.toAdd s
      res_act := fun {V V'} hle g s ↦ hres V V' hle g.toAdd s }
  isTorsor := by
    refine ⟨fun V hV ↦ ⟨hV, fun s t ↦ ?_⟩, fun y ↦ hne y⟩
    obtain ⟨g, hg, hgu⟩ := hunique V s t
    exact ⟨Multiplicative.ofAdd g, hg, fun g' hg' ↦
      congrArg Multiplicative.ofAdd (hgu g'.toAdd hg')⟩

/-- An abelian sheaf as a torsor under itself. -/
def trivialTorsor : Torsor W H :=
  torsorOfAction H ((sheafCompose _ (forget AddCommGrpCat.{u})).obj H)
    (fun V g s ↦ (show H.presheaf.obj (op V) from g) + (show H.presheaf.obj (op V) from s))
    (fun V s ↦ zero_add (show H.presheaf.obj (op V) from s))
    (fun V g g' s ↦ add_assoc g g' (show H.presheaf.obj (op V) from s))
    (fun V V' hle g s ↦ map_add (H.presheaf.map (homOfLE hle).op).hom g
      (show H.presheaf.obj (op V) from s))
    (fun V s t ↦ by
      let s' : H.presheaf.obj (op V) := s
      let t' : H.presheaf.obj (op V) := t
      exact ⟨t' - s', sub_add_cancel t' s', fun g hg ↦
        eq_sub_of_add_eq (show g + s' = t' from hg)⟩)
    (fun _ ↦ ⟨⊤, trivial, ⟨(0 : H.presheaf.obj (op ⊤))⟩⟩)

variable {H} in
/-- The class in `H¹` of a torsor under an abelian sheaf vanishes if and only if the torsor has a
global section (Stacks Project, Tags 02FP and 02FQ). -/
theorem torsorClass_eq_zero_iff [HasSheafify (Opens.grothendieckTopology W) AddCommGrpCat.{u}]
    (P : Torsor W H) :
    torsorClassEquivSheafCohomologyOne.{u, u} W H (Quotient.mk _ P) = 0 ↔ Nonempty (P.F.obj ⊤) := by
  refine ⟨fun hP ↦ ?_, fun ⟨s⟩ ↦
    torsorClassEquivSheafCohomologyOne_of_global_section.{u, u} W H P s⟩
  have h0 : torsorClassEquivSheafCohomologyOne.{u, u} W H (Quotient.mk _ (trivialTorsor H)) = 0 :=
    torsorClassEquivSheafCohomologyOne_of_global_section.{u, u} W H (trivialTorsor H)
      (0 : H.presheaf.obj (op ⊤))
  have hrel := Quotient.exact ((torsorClassEquivSheafCohomologyOne.{u, u} W H).injective
    (hP.trans h0.symm))
  exact (Stacks.Cohomology.Generators.nonempty_globalSection_iff_of_rel hrel).mpr
    ⟨(0 : H.presheaf.obj (op ⊤))⟩

end SGA.SGA1.ExposeIII
