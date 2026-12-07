/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeTwiceDimension

/-!
# SGA 4, Exposé X, 4.3: schemes of finite type over a field

Let `X` be of finite type and of dimension at most `n` over a field `k`. SGA: if `ℓ ≠ char k`, then
`cd_ℓ X ≤ 2n + cd_ℓ k`.

`etaleCohomologicalDimensionAt_le_two_mul_add` says `cd_ℓ X ≤ 2n + cd k`, for every `ℓ > 0`, where
`cd k` is computed with all torsion sheaves. So the right-hand side may be bigger than SGA's.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeX

/-- X.4.3, with `cd k` in place of `cd_ℓ k`: if `X` is of finite type and of dimension at most `n`
over a field `k`, then `cd_ℓ X ≤ 2n + cd k` for every `ℓ > 0`. (SGA: `cd_ℓ X ≤ 2n + cd_ℓ k`, for a
prime `ℓ ≠ char k`. Here `X` is also quasi-separated.) -/
theorem etaleCohomologicalDimensionAt_le_two_mul_add (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [CompactSpace X] [QuasiSeparatedSpace X] [LocallyOfFiniteType f]
    (n : ℕ) (hX : topologicalKrullDim X ≤ n) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤
      ((2 * n : ℕ) : ℕ∞) + Scheme.etaleCohomologicalDimension (Spec (.of k)) :=
  (Scheme.etaleCohomologicalDimensionAt_le_etaleCohomologicalDimension hℓ).trans
    (Scheme.etaleCohomologicalDimension_le_two_mul_add k X f n hX)

end SGA.SGA4.ExposeX
