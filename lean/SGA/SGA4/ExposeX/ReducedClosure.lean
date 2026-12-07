/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.ReducedClosureStalk
import SGA.SGA4.ExposeX.StrictLocalizationOfClosure

/-!
# SGA 4, Exposé X, 4.1: the ring `A` is a strict localization of the reduced closure

In X.4.1 (ii), SGA takes the closure `Y` of a point `x`, with its reduced structure, and a strict localization `A` of `Y` at a point
`y`. The file `StrictLocalizationOfClosure` uses `A = 𝒪^sh ⧸ 𝔭 𝒪^sh`, and proves that it is a strict henselization of `𝒪_{X,y} ⧸ 𝔭`
(`strictLocalizationOfClosure_isStrictHenselization`). This file adds the missing link: `𝒪_{X,y} ⧸ 𝔭` is the local ring of `Y` at `y`
(`exists_reducedClosure_stalk_equiv_closurePrime`). So `A` is a strict localization of `Y` at `y`, as SGA says.
-/

universe u

open AlgebraicGeometry

namespace SGA.SGA4.ExposeX

variable {X : Scheme.{u}} {x : X} {s : GeometricPoint X}

/-- X.4.1: let `Y` be the closure of `x` with its reduced structure, and let `y` be the point under the geometric point `s`, with
`x ⤳ y`. Then `y` is a point of `Y`, and the local ring of `Y` at `y` is `𝒪_{X,y} ⧸ 𝔭`, where `𝔭` is the prime of `x`
(`closurePrime`). With `strictLocalizationOfClosure_isStrictHenselization`, this says that `A = 𝒪^sh ⧸ 𝔭 𝒪^sh` is a strict
henselization of the local ring of `Y` at `y`, as in SGA. -/
theorem exists_reducedClosure_stalk_equiv_closurePrime (h : x ⤳ underlyingPoint s) :
    ∃ z : Scheme.reducedClosure x, Scheme.reducedClosureι x z = underlyingPoint s ∧
      Nonempty (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h ≃+* (Scheme.reducedClosure x).presheaf.stalk z) :=
  Scheme.exists_reducedClosureι_stalkEquiv x h

end SGA.SGA4.ExposeX
