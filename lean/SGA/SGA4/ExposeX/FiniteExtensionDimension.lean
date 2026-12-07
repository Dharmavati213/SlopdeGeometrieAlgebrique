/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.FiniteEtaleTraceSurjective
import SGA.SGA4.ExposeX.HenselianUpperBound
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.PurelyInseparableField

/-!
# SGA 4, Exposé X, 2.1: the equality for a finite extension

SGA 4 X 2.1 says `cd_ℓ k' ≤ cd_ℓ k + tr.deg(k'/k)` for `k'/k` of finite type, with equality when `cd_ℓ k` is finite
(Tate). The inequality is `etaleCohomologicalDimensionAt_le_add_trdeg` (`FieldExtensions`). Here is the equality when
`k'/k` is finite (transcendence degree `0`), the case a) of SGA's proof.

The proof: let `S` be the separable closure of `k` in `k'`. Then `cd_ℓ S = cd_ℓ k`, because the trace of
`Spec S ⟶ Spec k` is onto (`AlgebraicGeometry.etaleCohomologicalDimensionAt_spec_eq_of_isSeparable`); and
`cd_ℓ k' = cd_ℓ S`, because `Spec k' ⟶ Spec S` is a universal homeomorphism
(`etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism`, in `HenselianUpperBound`).

The equality for positive transcendence degree needs the lower bound `cd_ℓ K ≥ cd_ℓ κ + 1` of X 2.2 for a henselian
discrete valuation ring; it is not formalized.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeX

/-- **X.2.1, the equality for a finite extension.** Let `k'/k` be a finite extension and `ℓ` any natural number. If
`cd_ℓ k = n` is finite, then `cd_ℓ k' = n`.

How this differs from SGA: SGA states the equality for every `k'/k` of finite type with `cd_ℓ k` finite; here
`k'/k` is finite. SGA's second sentence (a strict inequality forces `ℓ = 2` and `k` orderable) is not proved. No
condition on `ℓ` is needed. `cd_ℓ` is computed with the sheaves killed by a power of `ℓ`. -/
theorem etaleCohomologicalDimensionAt_spec_eq_of_finiteDimensional (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] [FiniteDimensional k k'] {ℓ n : ℕ}
    (hk : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k)) = n) :
    Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k')) = n := by
  let S := separableClosure k k'
  have hS := etaleCohomologicalDimensionAt_spec_eq_of_isSeparable k S hk
  have : IsPurelyInseparable S k' := separableClosure.isPurelyInseparable k k'
  rw [etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism
    (Spec.map (CommRingCat.ofHom (algebraMap S k'))), hS]

end SGA.SGA4.ExposeX
