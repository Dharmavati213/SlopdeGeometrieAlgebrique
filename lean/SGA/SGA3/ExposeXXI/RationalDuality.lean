/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.WeylDuality
import SGA.SGA3.ExposeXXI.RootData

/-!
# SGA 3, Exposé XXI, 1.2.3 and 1.2.5 for a root datum

`WeylDuality` proves 1.2.3 and 1.2.5 for root pairings over an ordered field. For a root datum `𝓡`
they are statements about `V = M ⊗ ℚ` and `V^* = M^* ⊗ ℚ`, that is about `rationalRootPairing P`:

* `bijective_polarization_rational` (1.2.3): `p` induces an isomorphism `𝒱(R) ≅ 𝒱(R^*)`.
* `eq_zero_of_orthogonal_coroots_rational`, `eq_zero_of_orthogonal_roots_rational` (1.2.5): the
  pairing `𝒱(R^*) × 𝒱(R) → ℚ` is nondegenerate.

Over `ℤ`, the first half of 1.2.5 is `eq_zero_of_mem_coradical_of_mem_rootSpan` (`Radical`).
-/

namespace SGA.SGA3.ExposeXXI

open scoped TensorProduct

variable {ι M M' : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup M'] [Module.Free ℤ M]
  [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] (P : RootDatum ι M M')

/-- **XXI.1.2.3** for a root datum: `p` induces an isomorphism from `𝒱(R)` (the `ℚ`-span of the
roots in `M ⊗ ℚ`) onto `𝒱(R^*)`. -/
theorem bijective_polarization_rational :
    Function.Bijective ((rationalRootPairing P).Polarization.restrict
      (p := (rationalRootPairing P).rootSpan ℚ) (q := (rationalRootPairing P).corootSpan ℚ)
      fun x _ ↦ polarization_mem_corootSpan (rationalRootPairing P) x) :=
  bijective_polarization (rationalRootPairing P)

/-- **XXI.1.2.5** for a root datum, first half: an element of `𝒱(R)` orthogonal to all coroots is
zero. -/
theorem eq_zero_of_orthogonal_coroots_rational {x : ℚ ⊗[ℤ] M}
    (hx : x ∈ (rationalRootPairing P).rootSpan ℚ)
    (h : ∀ i, (rationalRootPairing P).toLinearMap x ((rationalRootPairing P).coroot i) = 0) :
    x = 0 :=
  eq_zero_of_orthogonal_coroots (rationalRootPairing P) hx h

/-- **XXI.1.2.5** for a root datum, second half: an element of `𝒱(R^*)` orthogonal to all roots is
zero. -/
theorem eq_zero_of_orthogonal_roots_rational {u : ℚ ⊗[ℤ] M'}
    (hu : u ∈ (rationalRootPairing P).corootSpan ℚ)
    (h : ∀ i, (rationalRootPairing P).toLinearMap ((rationalRootPairing P).root i) u = 0) :
    u = 0 :=
  eq_zero_of_orthogonal_roots (rationalRootPairing P) hu h

end SGA.SGA3.ExposeXXI
