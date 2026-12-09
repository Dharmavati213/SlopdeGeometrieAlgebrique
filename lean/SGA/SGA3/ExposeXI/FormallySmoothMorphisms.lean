/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FormallySmooth


/-!
# SGA 3, Exposé XI, 1.6: smooth, unramified and étale morphisms through functors

XI 1.6: an `S`-morphism `f : X ⟶ Y` of finite presentation is smooth (resp. unramified, étale) iff
the morphism of functors of points over `S` it defines (`pointsMap`) is formally smooth (resp.
formally unramified, formally étale): for every affine `S' = Spec A` over `S` and every closed
subscheme `S'₀` defined by a nilpotent ideal, `X(S') → X(S'₀) ×_{Y(S'₀)} Y(S')` is surjective
(resp. injective, bijective).

* `smooth_iff_isFormallySmoothHom`, `formallyUnramified_iff_isFormallyUnramifiedHom`
  (for mathlib's "formally unramified"; with finite presentation this is "unramified"),
  `etale_iff_isFormallyEtaleHom`.

The proofs are formal: a point of `X` over `S` together with its image in `Y` is a point of `X` over
`Y`, so the statements reduce to XI 1.1 for `X` over `Y` (`smooth_iff_isFormallySmooth`,
`formallyUnramified_iff_isFormallyUnramified`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeXI

variable {S X Y : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S} (f : X ⟶ Y) (hf : f ≫ q = p)

/-- The morphism of functors of points over `S` defined by an `S`-morphism `f : X ⟶ Y`. -/
abbrev pointsMap : ∀ ⦃T : Over S⦄, (yoneda.obj (Over.mk p)).obj (op T) →
    (yoneda.obj (Over.mk q)).obj (op T) :=
  fun _ x ↦ x ≫ Over.homMk f hf

/-- **XI 1.6**, unramified: an `S`-morphism `f : X ⟶ Y` is formally unramified iff the morphism of
functors of points over `S` is formally unramified. -/
theorem formallyUnramified_iff_isFormallyUnramifiedHom :
    FormallyUnramified f ↔ IsFormallyUnramifiedHom (pointsMap f hf) := by
  constructor
  · intro _ A _ J hJ t x x' hxx hα
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    exact Over.OverMorphism.ext (FormallyUnramified.hom_ext
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) (isNilpotent_ker hJ) f
      (congrArg CommaMorphism.left hxx) (congrArg CommaMorphism.left hα))
  · intro h
    rw [formallyUnramified_iff_isFormallyUnramified]
    intro A _ J hJ t x y hxy
    let x' : Over.mk (t ≫ q) ⟶ Over.mk p := Over.homMk x.left (by
      rw [← hf]
      change x.left ≫ f ≫ q = t ≫ q
      rw [← Category.assoc, show x.left ≫ f = t from Over.w x])
    let y' : Over.mk (t ≫ q) ⟶ Over.mk p := Over.homMk y.left (by
      rw [← hf]
      change y.left ≫ f ≫ q = t ≫ q
      rw [← Category.assoc, show y.left ≫ f = t from Over.w y])
    have key : x' = y' := h J hJ (t ≫ q) x' y'
      (Over.OverMorphism.ext (show Spec.map _ ≫ x.left = Spec.map _ ≫ y.left from
        congrArg CommaMorphism.left hxy))
      (Over.OverMorphism.ext (show x.left ≫ f = y.left ≫ f from (Over.w x).trans (Over.w y).symm))
    exact Over.OverMorphism.ext (show x'.left = y'.left from congrArg CommaMorphism.left key)

/-- **XI 1.6**, smooth: an `S`-morphism `f : X ⟶ Y` locally of finite presentation is smooth iff
the morphism of functors of points over `S` is formally smooth. -/
theorem smooth_iff_isFormallySmoothHom [LocallyOfFinitePresentation f] :
    Smooth f ↔ IsFormallySmoothHom (pointsMap f hf) := by
  constructor
  · intro _ A _ J hJ t x₀ y hy
    have hy' : x₀.left ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ y.left :=
      congrArg CommaMorphism.left hy
    obtain ⟨g, hg, hg'⟩ :=
      Stacks.Smooth.exists_lift_of_isNilpotent f (R := .of A) J hJ x₀.left y.left hy'
    refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg', Over.OverMorphism.ext hg⟩
    change g ≫ p = t
    rw [← hf, ← Category.assoc, hg]
    exact Over.w y
  · intro h
    rw [smooth_iff_isFormallySmooth]
    intro A _ J hJ t x₀
    let x₀' : nilOver (t ≫ q) J ⟶ Over.mk p := Over.homMk x₀.left (by
      rw [← hf]
      change x₀.left ≫ f ≫ q = Spec.map _ ≫ t ≫ q
      rw [← Category.assoc, show x₀.left ≫ f = _ from Over.w x₀]
      exact Category.assoc _ _ _)
    let y : Over.mk (t ≫ q) ⟶ Over.mk q := Over.homMk t rfl
    obtain ⟨x, hx₀, hxy⟩ := h J hJ (t ≫ q) x₀' y
      (Over.OverMorphism.ext (show x₀.left ≫ f = Spec.map _ ≫ t from Over.w x₀))
    refine ⟨Over.homMk x.left (show x.left ≫ f = t from congrArg CommaMorphism.left hxy),
      Over.OverMorphism.ext (show Spec.map _ ≫ x.left = x₀.left from
        congrArg CommaMorphism.left hx₀)⟩

/-- **XI 1.6**, étale: an `S`-morphism `f : X ⟶ Y` locally of finite presentation is étale iff the
morphism of functors of points over `S` is formally étale. -/
theorem etale_iff_isFormallyEtaleHom [LocallyOfFinitePresentation f] :
    Etale f ↔ IsFormallyEtaleHom (pointsMap f hf) := by
  rw [IsFormallyEtaleHom, ← smooth_iff_isFormallySmoothHom,
    ← formallyUnramified_iff_isFormallyUnramifiedHom]
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  rw [Etale.iff_flat_and_formallyUnramified]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SGA.SGA3.ExposeXI
