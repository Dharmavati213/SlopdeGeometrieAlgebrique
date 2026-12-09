/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.LocalLowerBound
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing

/-!
# SGA 4 X 2.5 for a locally noetherian scheme

Let `X` be a locally noetherian scheme, `x` a point of `X`, and `ℓ` a prime invertible at `x`. Then
there is a generic point `y` of an irreducible component of `X` through `x` with
`cd_ℓ κ(y) ≥ dim 𝒪_{X,x}` (`SGA.SGA4.ExposeX.exists_generization_le_etaleCohomologicalDimensionAt`).

SGA 4 X 2.5 says `cd_ℓ R(X) ≥ dim X` for `X` noetherian and `ℓ` invertible on `X`, where `R(X)` is the
ring of rational functions, the product of the local rings at the generic points; `cd_ℓ R(X)` is the
largest `cd_ℓ κ(y)` over the generic points `y`. Taking `x` with `dim 𝒪_{X,x} = dim X` (or large) gives
SGA's statement.

Proof: the minimal primes of `𝒪_{X,x}` are the generic points through `x` (`Spec 𝒪_{X,x} ⟶ X` is a
preimmersion onto the generizations of `x`), with the same residue fields; apply the local case
`exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt_of_isLocalRing`.
-/

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA4.ExposeX

/-- **SGA 4 X 2.5, pointwise.** Let `X` be locally noetherian, `x ∈ X`, and `ℓ` a prime invertible
at `x`. There is a point `y` specializing to `x` and maximal for specialization (the generic point of
an irreducible component of `X` through `x`) with `cd_ℓ κ(y) ≥ dim 𝒪_{X,x}`. -/
theorem exists_generization_le_etaleCohomologicalDimensionAt (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓx : IsUnit (ℓ : X.presheaf.stalk x)) :
    ∃ y : X, y ⤳ x ∧ (∀ z : X, z ⤳ y → z = y) ∧ ringKrullDim (X.presheaf.stalk x) ≤
      (etaleCohomologicalDimensionAt ℓ (Spec (X.residueField y)) : WithBot ℕ∞) := by
  obtain ⟨P, hP, hPmin, hle⟩ :=
    exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt_of_isLocalRing
      (X.presheaf.stalk x) hℓ hℓx
  let f := X.fromSpecStalk x
  let p : Spec (X.presheaf.stalk x) := ⟨P, hP⟩
  have hgen : ∀ w : Spec (X.presheaf.stalk x), f.base w ⤳ x := fun w ↦ by
    have : f.base w ∈ Set.range f.base := ⟨w, rfl⟩
    rwa [range_fromSpecStalk] at this
  refine ⟨f.base p, hgen p, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨q, rfl⟩ : z ∈ Set.range f.base := by
      rw [range_fromSpecStalk]
      exact hz.trans (hgen p)
    have hqp : q ⤳ p := (f.isEmbedding.isInducing.specializes_iff).1 hz
    have hle' : q.asIdeal ≤ P := (PrimeSpectrum.le_iff_specializes q p).2 hqp
    have : q = p := PrimeSpectrum.ext (le_antisymm hle' (hPmin.2 ⟨q.2, bot_le⟩ hle'))
    rw [this]
  · refine hle.trans (WithBot.coe_le_coe.2 (le_of_eq ?_))
    have hb := Stacks.Chow.bijective_residueFieldMap_of_surjective_stalkMap f p
      (f.stalkMap_surjective p)
    let e1 : X.residueField (f.base p) ≅ (Spec (X.presheaf.stalk x)).residueField p :=
      (RingEquiv.ofBijective _ hb).toCommRingCatIso
    let e2 := Scheme.Spec.residueFieldIso (X.presheaf.stalk x) p
    exact etaleCohomologicalDimensionAt_eq_of_iso (Scheme.Spec.mapIso (e1 ≪≫ e2).op)

end SGA.SGA4.ExposeX
