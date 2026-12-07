/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TorsionVanishingBound

/-!
# The `ℓ`-cohomological dimension of a scheme

For a scheme `X` and an integer `ℓ`, the `ℓ`-cohomological dimension `cd_ℓ(X)` is the least
`d ∈ ℕ ∪ {∞}` such that `H^q(X_ét, F) = 0` for every `q > d` and every abelian sheaf `F` on
`X_ét` killed by a power of `ℓ` (SGA 4 X 1, Gabber XVIII-A 1.1). The Stacks library has the
bound for the sheaves killed by a fixed integer `n`, `Scheme.IsTorsionVanishingBound X n d`
(Stacks 0DC6), and the cohomological dimension `Scheme.etaleCohomologicalDimension X` for all
torsion sheaves (Stacks 0F0Q); this file defines `cd_ℓ` in those terms.

## Main definitions

* `Scheme.etaleCohomologicalDimensionAt ℓ X`: `cd_ℓ(X)`.

## Main results

* `Scheme.etaleCohomologicalDimensionAt_le_iff`: `cd_ℓ(X) ≤ d` if and only if `d` is a vanishing
  bound for every sheaf killed by a power of `ℓ`.
* `Scheme.etaleCohomologicalDimensionAt_le_etaleCohomologicalDimension`: `cd_ℓ(X) ≤ cd(X)`.
* `Scheme.etaleCohomologicalDimensionAt_spec_of_isSepClosed`,
  `Scheme.etaleCohomologicalDimensionAt_spec_le_one_of_finite`: `cd_ℓ(Spec k) = 0` for `k`
  separably closed, `cd_ℓ(Spec k) ≤ 1` for `k` finite.

## Implementation notes

SGA 4 X 1 phrases `cd_ℓ` with the sheaves of `ℓ`-primary torsion (every local section killed
by some power of `ℓ`) rather than with the sheaves killed by one power of `ℓ`. For `X`
quasi-compact and quasi-separated the two agree, because cohomology commutes with filtered
colimits (SGA 4 VII 3.3) and an `ℓ`-primary torsion sheaf is the union of its `ℓ^k`-torsion
subsheaves; this comparison is not formalized.

## References

* [SGA 4, Exposé X, §1], [Stacks Project, Tags 0DC6, 0F0Q].
* L. Illusie, *Cohomological dimension: first results*, Travaux de Gabber, Exposé XVIII-A.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (ℓ : ℕ) (X : Scheme.{u})

/-- The `ℓ`-cohomological dimension `cd_ℓ(X)`: the least `d ∈ ℕ ∪ {∞}` such that
`H^q(X_ét, F) = 0` for every `q > d` and every abelian sheaf `F` killed by some power `ℓ^k`. -/
noncomputable def etaleCohomologicalDimensionAt : ℕ∞ :=
  sInf {d : ℕ∞ | ∀ k : ℕ, IsTorsionVanishingBound X (ℓ ^ k) d}

variable {ℓ X}

/-- `cd_ℓ(X) ≤ d` if and only if `H^q(X_ét, F) = 0` for every `q > d` and every abelian sheaf `F`
killed by a power of `ℓ`. -/
theorem etaleCohomologicalDimensionAt_le_iff (d : ℕ∞) :
    etaleCohomologicalDimensionAt ℓ X ≤ d ↔ ∀ k : ℕ, IsTorsionVanishingBound X (ℓ ^ k) d := by
  refine ⟨fun h k ↦ ?_, fun h ↦ sInf_le h⟩
  have hmem : etaleCohomologicalDimensionAt ℓ X ∈
      {d : ℕ∞ | ∀ k : ℕ, IsTorsionVanishingBound X (ℓ ^ k) d} :=
    csInf_mem ⟨⊤, fun _ _ _ p hp ↦ absurd hp (by simp)⟩
  exact (hmem k).mono (by exact_mod_cast h)

/-- `cd_ℓ(X)` is a vanishing bound for every sheaf killed by a power of `ℓ`. -/
theorem isTorsionVanishingBound_etaleCohomologicalDimensionAt (k : ℕ) :
    IsTorsionVanishingBound X (ℓ ^ k) (etaleCohomologicalDimensionAt ℓ X) :=
  (etaleCohomologicalDimensionAt_le_iff _).1 le_rfl k

/-- `cd_ℓ(X) ≤ cd(X)`: a vanishing bound for all torsion sheaves is one for the sheaves killed by
a power of `ℓ`. -/
theorem etaleCohomologicalDimensionAt_le_etaleCohomologicalDimension (hℓ : 0 < ℓ)
    [CompactSpace X] [QuasiSeparatedSpace X] :
    etaleCohomologicalDimensionAt ℓ X ≤ etaleCohomologicalDimension X :=
  (etaleCohomologicalDimensionAt_le_iff _).2 fun k ↦
    isTorsionVanishingBound_etaleCohomologicalDimension X (pow_pos hℓ k)

/-- A vanishing bound for all torsion sheaves bounds `cd_ℓ`. -/
theorem etaleCohomologicalDimensionAt_le_of_isEtaleCohomologyBound (hℓ : 0 < ℓ) {d : ℕ∞}
    (h : IsEtaleCohomologyBound X d) : etaleCohomologicalDimensionAt ℓ X ≤ d :=
  (etaleCohomologicalDimensionAt_le_iff _).2 fun k ↦
    IsTorsionVanishingBound.of_isEtaleCohomologyBound (pow_pos hℓ k) h

/-- `cd_ℓ(Spec k) = 0` for a separably closed field `k` (SGA 4 VIII 2.4). -/
theorem etaleCohomologicalDimensionAt_spec_of_isSepClosed (hℓ : 0 < ℓ) (k : Type u) [Field k]
    [IsSepClosed k] : etaleCohomologicalDimensionAt ℓ (Spec (.of k)) = 0 :=
  nonpos_iff_eq_zero.1 <| (etaleCohomologicalDimensionAt_le_iff _).2 fun n ↦
    by exact_mod_cast isTorsionVanishingBound_spec_of_isSepClosed k (pow_pos hℓ n)

/-- `cd_ℓ(Spec k) ≤ 1` for a finite field `k`. -/
theorem etaleCohomologicalDimensionAt_spec_le_one_of_finite (hℓ : 0 < ℓ) (k : Type u) [Field k]
    [Finite k] : etaleCohomologicalDimensionAt ℓ (Spec (.of k)) ≤ 1 :=
  (etaleCohomologicalDimensionAt_le_iff _).2 fun n ↦
    by exact_mod_cast isTorsionVanishingBound_spec_of_finite k (pow_pos hℓ n)

end AlgebraicGeometry.Scheme
