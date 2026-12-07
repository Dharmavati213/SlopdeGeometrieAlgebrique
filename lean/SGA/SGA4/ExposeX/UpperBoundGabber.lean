/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.UpperBound
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.LocallyFiniteTypeSiteGabberUnconditional

/-!
# SGA 4, Exposé X, 4.2 and 4.3, without hypothesis

`ExposeX/UpperBound` proves X.4.2 and X.4.3 with Gabber's theorem on fraction fields as a hypothesis.
Stacks proves that theorem (`fractionFieldVanishingBound`). Here the hypothesis is removed.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeX

/-- X.4.2, for `ℓ` invertible on `X`: let `X` be a noetherian scheme such that `cd_ℓ k(y) + 2c ≤ n`
for every point `y` of codimension `c`. Then `cd_ℓ X ≤ n`. SGA does not assume that `ℓ` is
invertible. -/
theorem etaleCohomologicalDimensionAt_le_of_forall_residueField (X : Scheme.{u}) [IsNoetherian X]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (n : ℕ∞)
    (h : ∀ y : X, (Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of (X.residueField y))) :
      WithBot ℕ∞) + 2 * ringKrullDim (X.presheaf.stalk y) ≤ n) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤ n :=
  etaleCohomologicalDimensionAt_le_of_residueField X
    (fun m => AlgebraicGeometry.Scheme.ZariskiRiemann.fractionFieldVanishingBound (ℓ ^ m)) hℓ n h

/-- X.4.3, for `ℓ ≠ char k`: let `X` be of finite type and of dimension at most `n` over a field `k`.
Then `cd_ℓ X ≤ 2n + cd_ℓ k`. -/
theorem etaleCohomologicalDimensionAt_le_two_mul_add_cohomologicalDimensionAt (k : Type u)
    [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace X] (n : ℕ)
    (hX : topologicalKrullDim X ≤ n) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤
      ((2 * n : ℕ) : ℕ∞) + Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k)) :=
  etaleCohomologicalDimensionAt_le_of_finiteType k X f n hX hℓ
    fun m => AlgebraicGeometry.Scheme.ZariskiRiemann.fractionFieldVanishingBound (ℓ ^ m)

end SGA.SGA4.ExposeX
