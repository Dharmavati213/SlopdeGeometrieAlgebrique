/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Morphisms
import SGA.SGA3.ExposeXXI.WeylChambers

/-!
# SGA 3, Exposé XXI, 6.1.3 for Weyl chambers

Let `f : 𝓡' → 𝓡` be a morphism of root data (mathlib's `RootPairing.Hom P Q`, `P = 𝓡'`, `Q = 𝓡`).
Its real transpose `ᵗf ⊗ ℝ` sends a linear form `φ : M → ℝ` to `φ ∘ f`.

* `preimage_chamber`: `(ᵗf ⊗ ℝ)⁻¹(C(R'₊)) = C(f(R'₊))`.
* `existsUnique_chamber_preimage`: `C' ↦ (ᵗf ⊗ ℝ)⁻¹(C')` is a bijection from the Weyl chambers of
  `𝓡'` to those of `𝓡`, compatible with `R'₊ ↦ f(R'₊)` (`isPositiveSystem_image_iff`) and with
  `R₊ ↦ C(R₊)`.

The chambers are those of `WeylChambers` (3.6.8): `chamber P s` for a system of positive roots `s`.
The data are reduced, as there.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M N ι₂ M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootDatum ι M N} {Q : RootDatum ι₂ M₂ N₂} (f : RootPairing.Hom P Q)

/-- The real transpose `ᵗf ⊗ ℝ : φ ↦ φ ∘ f` on linear forms. -/
def realTranspose (φ : M₂ →ₗ[ℤ] ℝ) : M →ₗ[ℤ] ℝ := φ ∘ₗ f.weightMap

/-- **XXI.6.1.3**: the inverse image of the chamber of `R'₊` under `ᵗf ⊗ ℝ` is the chamber of
`f(R'₊)`. -/
theorem preimage_chamber (s : Set ι) :
    realTranspose f ⁻¹' chamber P s = chamber Q (f.indexEquiv '' s) := by
  ext φ
  constructor
  · rintro hφ _ ⟨i, hi, rfl⟩
    have h := hφ i hi
    rwa [realTranspose, LinearMap.comp_apply, RootPairing.Hom.root_weightMap_apply] at h
  · intro hφ i hi
    have h := hφ (f.indexEquiv i) ⟨i, hi, rfl⟩
    rwa [realTranspose, LinearMap.comp_apply, RootPairing.Hom.root_weightMap_apply]

variable [Finite ι] [Finite ι₂] [Q.IsReduced] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]
  [Module.Free ℤ N₂] [Module.Finite ℤ N₂]

/-- **XXI.6.1.3**: every Weyl chamber of `𝓡` is `(ᵗf ⊗ ℝ)⁻¹(C')` for a unique Weyl chamber `C'` of
`𝓡'`; with `C' = C(R'₊)`, the system `R'₊` is unique. -/
theorem existsUnique_chamber_preimage {t : Set ι₂} (ht : IsPositiveSystem Q t) :
    ∃! s : Set ι, IsPositiveSystem P s ∧ realTranspose f ⁻¹' chamber P s = chamber Q t := by
  refine ⟨f.indexEquiv.symm '' t, ⟨?_, ?_⟩, fun s ⟨hs, hst⟩ ↦ ?_⟩
  · rw [← isPositiveSystem_image_iff f, Equiv.image_symm_image]
    exact ht
  · rw [preimage_chamber, Equiv.image_symm_image]
  · rw [preimage_chamber] at hst
    have hs' : IsPositiveSystem Q (f.indexEquiv '' s) := (isPositiveSystem_image_iff f s).mpr hs
    have e := chamber_injective hs' ht hst
    rw [← e, Equiv.symm_image_image]

end SGA.SGA3.ExposeXXI
