/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.IsogenyDuality
import SGA.SGA3.ExposeXXI.RadicalData

/-!
# SGA 3, Exposé XXI, 6.3.5 and 6.5.8: the duality of `N(𝓡)` and `N(𝓡^*)`, and `K(h₂)`

* `nGroupFlipEquivDual` (6.3.5): `N(𝓡^*) ≅ Hom(N(𝓡), ℚ/ℤ)`. Since `N(𝓡) = K(u)` for
  `u : corad(𝓡) → rad(𝓡)`, and the transpose of `u` is `u` for `𝓡^*`, this is 6.2.3 for `u`.
* `nGroupEquivIsogenyKToDerRad` (6.5.8 for `h₂ : 𝓡 → dér(𝓡) × rad(𝓡)`): `K(h₂) ≅ N(𝓡)`. Here `h₂` is
  the transpose of `h₁` for `𝓡^*`, so `K(h₂) ≅ Hom(K(h₁(𝓡^*)), ℚ/ℤ) ≅ Hom(N(𝓡^*), ℚ/ℤ) ≅ N(𝓡)`.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- **XXI.6.3.5**: the canonical pairing `N(𝓡) × N(𝓡^*) → ℚ/ℤ` puts the two groups in duality:
`N(𝓡^*) ≅ Hom(N(𝓡), ℚ/ℤ)`. -/
noncomputable def nGroupFlipEquivDual : nGroup P.flip ≃ₗ[ℤ] (nGroup P →ₗ[ℤ] RatModInt) :=
  (nGroupEquivIsogenyKCoradToRad (P := P.flip)).trans
    ((LinearEquiv.ofBijective (isogenyPairing (coradToRad P) isIsogeny_coradToRad)
        (isogenyPairing_bijective _ _)).trans
      (LinearEquiv.arrowCongr (nGroupEquivIsogenyKCoradToRad (P := P)).symm
        (LinearEquiv.refl ℤ RatModInt)))

/-- **XXI.6.5.8**, for `h₂ : 𝓡 → dér(𝓡) × rad(𝓡)`: `K(h₂) ≅ N(𝓡)`. -/
noncomputable def nGroupEquivIsogenyKToDerRad : nGroup P ≃ₗ[ℤ] isogenyK (toDerRad P) :=
  (nGroupFlipEquivDual (P := P.flip)).trans
    ((LinearEquiv.arrowCongr (nGroupEquivIsogenyKSsCorad (P := P.flip))
        (LinearEquiv.refl ℤ RatModInt)).trans
      (LinearEquiv.ofBijective (isogenyPairing (ssCoradHom P.flip) isIsogeny_ssCoradHom)
        (isogenyPairing_bijective _ _)).symm)

end SGA.SGA3.ExposeXXI
