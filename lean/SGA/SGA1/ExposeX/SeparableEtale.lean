/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import SGA.SGA1.ExposeX.EtaleCoverings

/-!
# SGA 1, Exposé X, text after X.1.1: étale over separable is separable

SGA says: if `X` is separable over `Y`, and `X'` is étale over `X`, then `X'` is separable over `Y`. The file
`EtaleCoverings` proves this if `X` is locally of finite type over `Y`. Here there is no condition on `X` and `Y`
(`isSeparable_comp_of_etale`). The reason: a scheme which is étale over a reduced scheme is reduced, also if
the schemes are not noetherian (Stacks 033B).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

/-- A scheme which is étale over a reduced scheme is reduced. -/
theorem isReduced_of_etale_of_isReduced {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsReduced Y] :
    IsReduced X := by
  have h (i : Y.affineCover.I₀) : IsReduced (pullback f (Y.affineCover.f i)) := by
    have : Etale (pullback.snd f (Y.affineCover.f i)) :=
      MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback f (Y.affineCover.f i))
        ‹Etale f›
    have : IsReduced (Y.affineCover.X i) := isReduced_of_isOpenImmersion (Y.affineCover.f i)
    exact isReduced_of_smooth_of_isAffine (pullback.snd f (Y.affineCover.f i))
  have h' : ∀ i, IsReduced ((Y.affineCover.pullback₁ f).X i) := h
  exact IsReduced.of_openCover X (Y.affineCover.pullback₁ f)

/-- X.1.1 (text): if `X` is separable over `Y`, and `X'` is étale over `X`, then `X'` is separable over `Y`. -/
theorem isSeparable_comp_of_etale {X X' Y : Scheme.{u}} (f : X ⟶ Y) (g : X' ⟶ X) [Etale g]
    [IsSeparable f] : IsSeparable (g ≫ f) := by
  have : GeometricallyReduced (g ≫ f) := by
    constructor
    intro K _ y W fst snd h
    let t : W ⟶ pullback f y := pullback.lift (fst ≫ g) snd (by rw [Category.assoc, h.w])
    have hsq : IsPullback fst t g (pullback.fst f y) := by
      refine IsPullback.of_bot (v₂₁ := pullback.snd f y) (v₂₂ := f) ?_
        (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback f y)
      rw [pullback.lift_snd]
      exact h
    have : Etale t := MorphismProperty.of_isPullback hsq inferInstance
    have : IsReduced (pullback f y) :=
      GeometricallyReduced.geometrically_isReduced (f := f) y _ _ (IsPullback.of_hasPullback f y)
    exact isReduced_of_etale_of_isReduced t
  exact ⟨⟩

end SGA.SGA1.ExposeX
