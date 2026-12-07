/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import SGA.SGA4.ExposeIV.PullbackRightAdjoint

/-!
# SGA 4, Exposé IV, 6.7.2 (existence) and 6.7.3: points of a slice of a topos

Let `E` be a topos and `X` an object. A point `p` of `E`, with an element `q` of `p^* X`, gives a
point of `E/X`: it sends `A → X` to the fibre of `p^* A → p^* X` over `q` (`pointOfSlice`).

* 6.7.3, first part: if `E` has enough points, then so has `E/X`
  (`hasEnoughToposPoints_over`).
-/

universe w u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E]

/-- A topos has enough points if an arrow is an isomorphism as soon as it is one at every point. -/
def HasEnoughToposPoints (E : Type u) [Category.{w} E] : Prop :=
  ∀ ⦃A B : E⦄ (f : A ⟶ B), (∀ p : MorphismOfTopoi (Type w) E, IsIso (p.inverseImage.map f)) →
    IsIso f

section Point

variable {X : E} (p : MorphismOfTopoi (Type w) E) (q : PUnit.{w + 1} ⟶ p.inverseImage.obj X)

/-- The fibre functor of the point of `E/X` given by `p` and `q`: the fibre of `p^* A → p^* X` over
`q`. -/
noncomputable def sliceFibre : Over X ⥤ Type w :=
  Over.post p.inverseImage ⋙ Over.pullback q ⋙
    (Over.equivalenceOfIsTerminal Types.isTerminalPUnit).functor

theorem isLeftAdjoint_sliceFibre : (sliceFibre p q).IsLeftAdjoint := by
  have : p.inverseImage.IsLeftAdjoint := ⟨_, ⟨p.adj⟩⟩
  have h₁ : (Over.post (X := X) p.inverseImage).IsLeftAdjoint := inferInstance
  have h₂ : (Over.pullback q).IsLeftAdjoint := isLeftAdjoint_pullback q
  have h₃ : (Over.pullback q ⋙
      (Over.equivalenceOfIsTerminal Types.isTerminalPUnit).functor).IsLeftAdjoint := inferInstance
  exact Functor.isLeftAdjoint_comp _ _

omit [IsTopos E] in
theorem preservesFiniteLimits_sliceFibre [HasPullbacks E] : PreservesFiniteLimits (sliceFibre p q) := by
  have := p.preservesFiniteLimits
  have h₁ : PreservesFiniteLimits (Over.post (X := X) p.inverseImage) := inferInstance
  have h₂ : PreservesFiniteLimits (Over.pullback q) := inferInstance
  have h₃ : PreservesFiniteLimits (Over.pullback q ⋙
    (Over.equivalenceOfIsTerminal Types.isTerminalPUnit).functor) := comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits _ _

/-- IV.6.7.2: the point of `E/X` given by a point `p` of `E` and an element `q` of `p^* X`. -/
noncomputable def pointOfSlice : MorphismOfTopoi (Type w) (Over X) :=
  have := isLeftAdjoint_sliceFibre p q
  { pushforward := (sliceFibre p q).rightAdjoint
    inverseImage := sliceFibre p q
    adj := Adjunction.ofIsLeftAdjoint (sliceFibre p q)
    preservesFiniteLimits := preservesFiniteLimits_sliceFibre p q }

omit [IsTopos E] in
/-- If an arrow over `X` is an isomorphism at the point given by `p` and `q`, then it is a bijection
between the fibres over `q`. -/
theorem existsUnique_of_isIso_sliceFibre {A B : Over X} (f : A ⟶ B)
    (h : IsIso ((sliceFibre p q).map f)) (b : p.inverseImage.obj B.left)
    (hb : p.inverseImage.map B.hom b = q PUnit.unit) :
    ∃! a, p.inverseImage.map f.left a = b := by
  let g := (Over.post p.inverseImage).map f
  have h₂ : IsIso ((Over.pullback q).map g).left := h
  have hsq := isPullback_pullback_map q g
  have hA := IsPullback.of_hasPullback (p.inverseImage.map A.hom) q
  have hB := IsPullback.of_hasPullback (p.inverseImage.map B.hom) q
  have hbij := (isIso_iff_bijective _).1 h₂
  obtain ⟨y, hy₁, hy₂⟩ := Types.exists_of_isPullback hB b PUnit.unit hb
  obtain ⟨x, hx⟩ := hbij.2 y
  refine ⟨pullback.fst (p.inverseImage.map A.hom) q x, ?_, fun a ha => ?_⟩
  · have h₃ := congrArg (fun t => t x) hsq.w
    exact h₃.symm.trans ((congrArg (pullback.fst (p.inverseImage.map B.hom) q) hx).trans hy₁)
  · obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback hA a PUnit.unit (by
      have hw : p.inverseImage.map f.left ≫ p.inverseImage.map B.hom = p.inverseImage.map A.hom := by
        rw [← p.inverseImage.map_comp, Over.w f]
      exact (congrArg (fun t => t a) hw).symm.trans ((congrArg (p.inverseImage.map B.hom) ha).trans
        hb))
    have hzx : z = x := hbij.1 (Types.ext_of_isPullback hB (by
      have h₃ := congrArg (fun t => t z) hsq.w
      have h₄ := congrArg (fun t => t x) hsq.w
      refine h₃.trans (Eq.trans ?_ h₄.symm)
      refine (congrArg (p.inverseImage.map f.left) hz₁).trans (ha.trans ?_)
      exact (h₄.symm.trans ((congrArg (pullback.fst (p.inverseImage.map B.hom) q) hx).trans
        hy₁)).symm) rfl)
    rw [← hz₁, hzx]

end Point

/-- IV.6.7.3, first part: if a topos has enough points, then so has `E/X`. -/
theorem hasEnoughToposPoints_over (hE : HasEnoughToposPoints E) (X : E) :
    HasEnoughToposPoints (Over X) := by
  intro A B f hf
  have h : IsIso f.left := by
    refine hE _ fun p => ?_
    rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
    intro b
    exact existsUnique_of_isIso_sliceFibre p (↾fun _ => p.inverseImage.map B.hom b) f
      (hf (pointOfSlice p _)) b rfl
  have : IsIso ((Over.forget X).map f) := h
  exact isIso_of_reflects_iso f (Over.forget X)

end SGA.SGA4.ExposeIV
