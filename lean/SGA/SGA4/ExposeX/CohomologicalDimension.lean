/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType

/-!
# SGA 4 X: upper bounds for the cohomological dimension

SGA 4 X 4.3: for `X` of finite type and of dimension `n` over a field `k` and `ℓ ≠ char k`,
`cd_ℓ X ≤ 2n + cd_ℓ k`.

Formalized: X 4.3 for `k` separably closed (so `cd_ℓ k = 0` by
`Scheme.etaleCohomologicalDimensionAt_spec_of_isSepClosed`) and `X` separated, from the Stacks
bound `cd X ≤ 2 dim X` for all torsion sheaves
(`AlgebraicGeometry.isEtaleCohomologyBound_two_mul_of_isSepClosed`), which also covers
`ℓ = char k`. `cd_ℓ` is `Scheme.etaleCohomologicalDimensionAt` (sheaves killed by a power of
`ℓ`; see the implementation notes there for the comparison with `ℓ`-primary torsion sheaves).
The general case `cd_ℓ X ≤ 2n + cd_ℓ k` needs the Hochschild–Serre spectral sequence for
`X_{k^sep} → X` and is not formalized; the Stacks library proves `cd X ≤ 2n + cd k` for all
torsion sheaves (`Scheme.etaleCohomologicalDimension_le_two_mul_add`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeX

/-- X.4.3 for a separably closed base field: if `X` is separated, quasi-compact and locally of
finite type over a separably closed field `k`, with `dim X ≤ n`, then `cd_ℓ X ≤ 2n` for every
`ℓ > 0` (SGA requires `ℓ ≠ char k`, not needed here, and `X` of finite type, not necessarily
separated). -/
theorem etaleCohomologicalDimensionAt_le_two_mul_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [IsSeparated p] [CompactSpace X] (n : ℕ) (hX : topologicalKrullDim X ≤ n) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : Scheme.etaleCohomologicalDimensionAt ℓ X ≤ ((2 * n : ℕ) : ℕ∞) :=
  Scheme.etaleCohomologicalDimensionAt_le_of_isEtaleCohomologyBound hℓ
    (isEtaleCohomologyBound_two_mul_of_isSepClosed k n X p hX)

end SGA.SGA4.ExposeX
