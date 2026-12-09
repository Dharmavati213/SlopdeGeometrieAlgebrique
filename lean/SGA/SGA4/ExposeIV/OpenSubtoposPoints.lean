/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.MorphismsToSlices
import SGA.SGA4.ExposeIV.LocalizationSquare
import SGA.SGA4.ExposeIV.OpenSubtopoi
import SGA.SGA4.ExposeIV.ConservativePointsOfSlices

/-!
# SGA 4, Exposé IV, 9.7.2 a), b), 9.7.4: points of an open subtopos and of its closed complement

* `exists_factorization_of_hom`: if `p` factors through `E/X` and there is a morphism `p' → p` (a
  natural transformation `p^* ⟶ p'^*`), then `p'` factors through `E/X`. This is SGA's proof of
  9.7.2 b) ("the assertion means that if the point `p` factors through `𝒰`, the same holds for every
  point `p'` such that `Hom(p', p) ≠ ∅`"), for any object `X` and any morphisms of topoi. The
  proof: `p` factors through `E/X` iff `p^*(X)` has a global section (5.12, `morphismToSlice`),
  and `α` sends a section of `p^*(X)` to one of `p'^*(X)`.

For the topos `Sh(C, J)` of a small site and an open `U`:

* `xor_exists_factorization_open_closed`: **9.7.2 a)**, a point factors through the open subtopos
  of `U` or through its closed complement, exclusively: `p^*(U)` is a set with at most one element
  (`subsingleton_inverseImage_obj`), final in the first case and empty in the second (9.2.5, 9.4.2).
* `isEmpty_hom_of_open_of_closed`: **9.7.2 b)**, no morphism goes from a point of the closed part
  to a point of the open part.
* `IsConservativeSet.forall_closed_iff`: **9.7.4**, second part, a closed subtopos is determined
  by its points in a conservative set of points.

-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E] {F : Type u'} [Category.{w} F] [IsTopos F]

/-- **IV.9.7.2 b)**, in a general form: let `p, p' : F → E` be morphisms of topoi (for example
points, `F` the punctual topos) and `α : p^* ⟶ p'^*` (a morphism `p' → p`). If `p` factors through
`E/X`, so does `p'`. For an open `X = U` and points: there are no morphisms from a point of the
closed complement of `U` to a point of `U`. -/
theorem exists_factorization_of_hom {X : E} (p p' : MorphismOfTopoi F E)
    (α : p.inverseImage ⟶ p'.inverseImage)
    (h : ∃ k : MorphismOfTopoi F (Over X),
      Nonempty (Over.star X ⋙ k.inverseImage ≅ p.inverseImage)) :
    ∃ k' : MorphismOfTopoi F (Over X),
      Nonempty (Over.star X ⋙ k'.inverseImage ≅ p'.inverseImage) := by
  obtain ⟨k, ⟨a⟩⟩ := h
  have := k.preservesFiniteLimits
  have hT : IsTerminal (k.inverseImage.obj (Over.mk (𝟙 X))) :=
    Over.mkIdTerminal.isTerminalObj k.inverseImage _
  let u : ⊤_ F ⟶ p'.inverseImage.obj X := hT.from (⊤_ F) ≫
    k.inverseImage.map (diagonalArrow X) ≫ a.hom.app X ≫ α.app X
  exact ⟨morphismToSlice p' u, ⟨morphismToSliceStarIso p' u⟩⟩

section Sheaves

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))
  [Mono (terminal.from U)]

/-- For a point `p` of `Sh(C, J)` and an open `U`, `p^*(U)` has at most one element. -/
lemma subsingleton_inverseImage_obj (p : MorphismOfTopoi (Type w) (Sheaf J (Type w))) :
    Subsingleton (p.inverseImage.obj U) := by
  have := p.preservesFiniteLimits
  have hT : IsTerminal (p.inverseImage.obj (⊤_ _)) :=
    terminalIsTerminal.isTerminalObj p.inverseImage _
  have : Unique (p.inverseImage.obj (⊤_ _)) := Types.isTerminalEquivUnique _ hT
  have hm : Mono (p.inverseImage.map (terminal.from U)) := inferInstance
  refine ⟨fun a b ↦ (mono_iff_injective _).mp hm (Subsingleton.elim _ _)⟩

/-- **IV.9.7.2 a)**, the essential images: a point of `Sh(C, J)` factors, up to isomorphism, through
the open subtopos of an open `U` or through its closed complement, and not through both. (That
the two functors on points are fully faithful is 9.1.4, `whiskerRight_bijective`.) -/
theorem xor_exists_factorization_open_closed (p : MorphismOfTopoi (Type w) (Sheaf J (Type w))) :
    Xor' (∃ f : MorphismOfTopoi (Type w) (Sheaf (openTopology U) (Type w)),
        Nonempty (f.pushforward ⋙ (openInclusion U).pushforward ≅ p.pushforward))
      (∃ f : MorphismOfTopoi (Type w) (Sheaf (complementTopology U) (Type w)),
        Nonempty (f.pushforward ⋙ (closedInclusion U).pushforward ≅ p.pushforward)) := by
  rw [exists_factorization_open_iff, exists_factorization_closed_iff, Types.initial_iff_empty]
  have := subsingleton_inverseImage_obj U p
  rcases isEmpty_or_nonempty (p.inverseImage.obj U) with h | ⟨⟨a⟩⟩
  · refine Or.inr ⟨h, fun ⟨t⟩ ↦ ?_⟩
    exact h.false ((Types.isTerminalEquivUnique _ t).default)
  · refine Or.inl ⟨⟨(Types.isTerminalEquivUnique _).symm (uniqueOfSubsingleton a)⟩,
      fun h ↦ h.false a⟩

/-- **IV.9.7.2 b)**: there is no morphism from a point `q` of the closed complement of `U` to a
point `p` of the open subtopos of `U` (a morphism `q → p` is a natural transformation
`p^* ⟶ q^*`). -/
theorem isEmpty_hom_of_open_of_closed (p q : MorphismOfTopoi (Type w) (Sheaf J (Type w)))
    (hp : ∃ f : MorphismOfTopoi (Type w) (Sheaf (openTopology U) (Type w)),
      Nonempty (f.pushforward ⋙ (openInclusion U).pushforward ≅ p.pushforward))
    (hq : ∃ f : MorphismOfTopoi (Type w) (Sheaf (complementTopology U) (Type w)),
      Nonempty (f.pushforward ⋙ (closedInclusion U).pushforward ≅ q.pushforward)) :
    IsEmpty (p.inverseImage ⟶ q.inverseImage) := by
  rw [exists_factorization_open_iff] at hp
  rw [exists_factorization_closed_iff, Types.initial_iff_empty] at hq
  obtain ⟨t⟩ := hp
  refine ⟨fun α ↦ hq.false (α.app U ((Types.isTerminalEquivUnique _ t).default))⟩

/-- **IV.9.7.4**, second part: a closed subtopos is determined by its points. Let `S` be a
conservative set of points of `Sh(C, J)` and `U`, `V` opens. Every point of `S` which factors
through the closed complement of `U` factors through that of `V` if and only if `V ≤ U` (so the
closed complement of `U` is contained in that of `V`). -/
theorem IsConservativeSet.forall_closed_iff
    {S : Set (MorphismOfTopoi (Type w) (Sheaf J (Type w)))} (hS : IsConservativeSet S)
    (U V : Sheaf J (Type w)) [Mono (terminal.from U)] [Mono (terminal.from V)] :
    (∀ p ∈ S, (∃ f : MorphismOfTopoi (Type w) (Sheaf (complementTopology U) (Type w)),
        Nonempty (f.pushforward ⋙ (closedInclusion U).pushforward ≅ p.pushforward)) →
      ∃ f : MorphismOfTopoi (Type w) (Sheaf (complementTopology V) (Type w)),
        Nonempty (f.pushforward ⋙ (closedInclusion V).pushforward ≅ p.pushforward)) ↔
      Nonempty (V ⟶ U) := by
  rw [hS.nonempty_hom_iff V U]
  refine forall₂_congr fun p _ ↦ ?_
  rw [exists_factorization_closed_iff, exists_factorization_closed_iff, Types.initial_iff_empty,
    Types.initial_iff_empty, ← not_nonempty_iff, ← not_nonempty_iff, not_imp_not]

end Sheaves

end SGA.SGA4.ExposeIV
