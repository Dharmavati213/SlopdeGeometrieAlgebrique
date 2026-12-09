/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.IsogenyDuality

/-!
# SGA 3, Exposé XXI, 6.6.10 and 6.6.11: the group `Z(𝓡)`

`Z(𝓡) = K(f)` for the canonical isogeny `f : ad(𝓡) → sc(𝓡)` (`adToSc`, `zGroup`). As `ad(𝓡)` has the
group `Γ₀(R)` and `sc(𝓡)` has the group `Λ(𝓡)` (the dual of `Γ₀(R^*)`, 6.6.2), the map on groups is
`Γ₀(R) → Λ(𝓡)`, `x ↦ (u ↦ (x, u))`.

* `isIsogeny_adToSc`, `zGroup` (6.6.10): `0 → Γ₀(R) → Λ(𝓡) → Z(𝓡) → 0` is exact; `Z(𝓡)` is finite.
  The action of `W` is not formalized here.
* `zGroupFlipEquivDual` (6.6.11): `Z(𝓡^*) ≅ Hom(Z(𝓡), ℚ/ℤ)`, which is 6.2.3 for `f`, whose transpose
  is the canonical isogeny `ad(𝓡^*) → sc(𝓡^*)`.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

variable (P) in
/-- XXI.6.6.10: the canonical isogeny `ad(𝓡) → sc(𝓡)`, through `𝓡`. -/
noncomputable def adToSc : RootPairing.Hom (ad P) (sc P) :=
  (toSc P).comp (inducedHom (P.rootSpan ℤ) le_rfl)

/-- XXI.6.6.10: `ad(𝓡) → sc(𝓡)` is an isogeny (both data are semisimple). -/
theorem isIsogeny_adToSc : IsIsogeny (adToSc P) :=
  isIsogeny_of_semisimple _ isSemisimple_ad isSemisimple_sc

variable (P) in
/-- XXI.6.6.10: `Z(𝓡) = K(ad(𝓡) → sc(𝓡)) = Λ(𝓡) / Γ₀(R)`. -/
abbrev zGroup : Type _ := isogenyK (adToSc P)

/-- XXI.6.6.10: the map `Γ₀(R) → Λ(𝓡)` is injective, its cokernel `Z(𝓡)` is finite. -/
theorem injective_adToSc_and_finite_zGroup :
    Function.Injective (adToSc P).weightMap ∧ Finite (zGroup P) :=
  ⟨isIsogeny_adToSc.injective, isIsogeny_adToSc.finite⟩

/-- **XXI.6.6.11**: the canonical pairing `Z(𝓡^*) × Z(𝓡) → ℚ/ℤ` puts the two groups in duality:
`Z(𝓡^*) ≅ Hom(Z(𝓡), ℚ/ℤ)`. -/
noncomputable def zGroupFlipEquivDual : zGroup P.flip ≃ₗ[ℤ] (zGroup P →ₗ[ℤ] RatModInt) :=
  LinearEquiv.ofBijective (isogenyPairing (adToSc P) isIsogeny_adToSc)
    (isogenyPairing_bijective _ _)

end SGA.SGA3.ExposeXXI
