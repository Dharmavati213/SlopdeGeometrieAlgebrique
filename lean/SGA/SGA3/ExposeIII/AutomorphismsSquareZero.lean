/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Derivation.ToSquareZero


/-!
# SGA 3, Exposé III, 0.7 b), c) for affine schemes and an ideal of square zero

Let `A` be an `R`-algebra and `I` an ideal of `A` with `I² = 0` (for III 0.7, `I = J A` for an
ideal `J` of `R` of square zero). III 0.7 b): the `R`-endomorphisms of `A` which are the identity
modulo `I` are the maps `x ↦ x + D x` for the `R`-derivations `D : A → I`; this is mathlib's
`derivationToSquareZeroEquivLift`, with inverse map `D ↦ liftOfDerivationToSquareZero I hI D`.

III 0.7 c): this bijection `i` is compatible with the action of the automorphisms `u` of `A` that
keep `I`, by transport of structure: `i(u · D) = u ∘ i(D) ∘ u⁻¹`, where
`u · D = u ∘ D ∘ u⁻¹` (`transportDerivation`, `liftOfDerivationToSquareZero_transport`).
-/

namespace SGA.SGA3.ExposeIII

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A)

/-- The transport `u · D = u ∘ D ∘ u⁻¹` of a derivation `D : A → I` by an automorphism `u` of `A`
with `u(I) = I`. -/
def transportDerivation (u : A ≃ₐ[R] A) (hu : ∀ x ∈ I, u x ∈ I) (D : Derivation R A I) :
    Derivation R A I where
  toFun x := ⟨u (D (u.symm x)), hu _ (D (u.symm x)).2⟩
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp
  map_one_eq_zero' := by ext; simp
  leibniz' x y := by
    ext
    change u (D (u.symm (x * y)) : A) = x * u (D (u.symm y)) + y * u (D (u.symm x))
    rw [map_mul, Derivation.leibniz, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

/-- III.0.7 c), affine form: `i(u · D) = u ∘ i(D) ∘ u⁻¹`, where `i(D) = id + D`. -/
theorem liftOfDerivationToSquareZero_transport (hI : I ^ 2 = ⊥) (u : A ≃ₐ[R] A)
    (hu : ∀ x ∈ I, u x ∈ I) (D : Derivation R A I) :
    liftOfDerivationToSquareZero I hI (transportDerivation I u hu D) =
      (u : A →ₐ[R] A).comp ((liftOfDerivationToSquareZero I hI D).comp (u.symm : A →ₐ[R] A)) := by
  ext x
  simp [liftOfDerivationToSquareZero_apply, transportDerivation]

end SGA.SGA3.ExposeIII
