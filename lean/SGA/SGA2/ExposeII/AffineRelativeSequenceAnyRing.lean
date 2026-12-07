/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.AffineVanishing
import SGA.SGA2.ExposeI.RelativeCohomologyNaturality
import SGA.SGA2.ExposeII.AffineSupport

/-!
# SGA 2, II (4.2) and (4.3), for any ring

Let `X = Spec R` for any commutative ring `R`, let `Z` be a closed subset and `M` a module. Then

* (4.2): `0 → H⁰_Z(X, M~) → H⁰(X, M~) → H⁰(X - Z, M~) → H¹_Z(X, M~) → 0` is exact
  (`affineRelativeLowDegree_exact_of_commRing`);
* (4.3): `Hⁱ_Z(X, M~) ≅ Hⁱ⁻¹(X - Z, M~)` for `i ≥ 2` (`affineComplementCohomologyEquiv`).

Both are natural in `M` (`relativeSupportMap_naturality` and the two theorems after it in Exposé I, and
`affineComplementCohomologyEquiv_naturality`). `AffineRelativeSequence` treats noetherian rings.

SGA supposes that `X - Z` is quasi-compact. This is not used here.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeII

open ExposeI

variable {R : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false

/-- Serre's vanishing theorem on an affine scheme, for any commutative ring. -/
theorem subsingleton_H_affineTildeAbSheaf (M : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (H (affineTildeAbSheaf M) (n + 1)) :=
  AlgebraicGeometry.Scheme.Modules.H_subsingleton_of_isQuasicoherent (tilde M) n

/-- **II (4.2)**, for any ring: the sequence
`0 → H⁰_Z(X, M~) → H⁰(X, M~) → H⁰(X - Z, M~) → H¹_Z(X, M~) → 0` is exact. -/
theorem affineRelativeLowDegree_exact_of_commRing (M : ModuleCat.{u} R) (Z : Closeds (Spec R)) :
    Function.Injective (relativeSupportMap Z (affineTildeAbSheaf M) 0) ∧
    Function.Exact (relativeSupportMap Z (affineTildeAbSheaf M) 0)
      (relativeRestriction Z (affineTildeAbSheaf M) 0) ∧
    Function.Exact (relativeRestriction Z (affineTildeAbSheaf M) 0)
      (relativeBoundary Z (affineTildeAbSheaf M) 0) ∧
    Function.Surjective (relativeBoundary Z (affineTildeAbSheaf M) 0) := by
  have := subsingleton_H_affineTildeAbSheaf M 0
  exact ⟨relativeSupportMap_zero_injective Z (affineTildeAbSheaf M),
    relative_exact_at_ordinary Z (affineTildeAbSheaf M) 0,
    relative_exact_at_open Z (affineTildeAbSheaf M) 0,
    fun y => (relative_exact_at_supported Z (affineTildeAbSheaf M) 0 y).mp (Subsingleton.elim _ _)⟩

/-- **II (4.3)**, for any ring: `Hⁱ⁻¹(X - Z, M~) ≅ Hⁱ_Z(X, M~)` for `i ≥ 2`. The map is the boundary map of
the relative cohomology sequence. -/
def affineComplementCohomologyEquiv (M : ModuleCat.{u} R) (Z : Closeds (Spec R)) (n : ℕ) :
    H (restrictToOpen (affineTildeAbSheaf M) Z.compl) (n + 1) ≃+
      H_Z Z (affineTildeAbSheaf M) (n + 2) :=
  AddEquiv.ofBijective (relativeBoundary Z (affineTildeAbSheaf M) (n + 1)) (by
    have := subsingleton_H_affineTildeAbSheaf M n
    have := subsingleton_H_affineTildeAbSheaf M (n + 1)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (relative_exact_at_open Z (affineTildeAbSheaf M) (n + 1) x).mp hx
      rw [Subsingleton.elim y 0, map_zero]
    · intro y
      exact (relative_exact_at_supported Z (affineTildeAbSheaf M) (n + 1) y).mp
        (Subsingleton.elim _ _))

/-- **II (4.3)**: the isomorphism is natural. -/
theorem affineComplementCohomologyEquiv_naturality {M N : ModuleCat.{u} R} (Z : Closeds (Spec R))
    (φ : affineTildeAbSheaf M ⟶ affineTildeAbSheaf N) (n : ℕ)
    (x : H (restrictToOpen (affineTildeAbSheaf M) Z.compl) (n + 1)) :
    affineComplementCohomologyEquiv N Z n (complementCohomologyMap Z φ (n + 1) x) =
      H_Z_map Z φ (n + 2) (affineComplementCohomologyEquiv M Z n x) :=
  relativeBoundary_naturality Z φ (n + 1) x

end SGA.SGA2.ExposeII
