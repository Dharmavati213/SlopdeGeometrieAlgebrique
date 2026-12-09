/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Quotient.Pi
import SGA.SGA3.ExposeXXI.CenterDuality
import SGA.SGA3.ExposeXXI.PiProducts

/-!
# SGA 3, Exposé XXI, 6.6.12: `M / Γ₀(R)` for a product

SGA: for `𝓡 = 𝓡₀ × 𝓡₁ × ⋯ × 𝓡_n`, `𝓡₀` trivial and the `𝓡_i` simply connected,
`M / Γ₀(R) ≅ M₀ × Z(𝓡₁) × ⋯ × Z(𝓡_n)`. Here, for a finite product `piDatum P`:

* `quotientRootSpanPiEquiv`: `M / Γ₀(R) ≅ ∏_k M_k / Γ₀(R_k)`.
* `zGroupEquivQuotientOfIsSimplyConnected`: for a simply connected factor, `M_k / Γ₀(R_k) ≅ Z(𝓡_k)`.
* `quotientRootSpanEquivOfIsEmpty`: for a trivial factor, `M_k / Γ₀(R_k) = M_k`.
-/

namespace SGA.SGA3.ExposeXXI

section Pi

variable {K : Type*} [Fintype K] [DecidableEq K] {ι M N : K → Type*} [∀ k, AddCommGroup (M k)]
  [∀ k, AddCommGroup (N k)] (P : ∀ k, RootDatum (ι k) (M k) (N k))

/-- **XXI.6.6.12**, for a product: `M / Γ₀(R) ≅ ∏_k M_k / Γ₀(R_k)`. -/
noncomputable def quotientRootSpanPiEquiv :
    ((∀ k, M k) ⧸ (piDatum P).rootSpan ℤ) ≃ₗ[ℤ] ∀ k, M k ⧸ (P k).rootSpan ℤ :=
  (Submodule.quotEquivOfEq _ _ (rootSpan_piDatum P)).trans (Submodule.quotientPi _)

end Pi

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

/-- XXI.6.6.12: for a trivial datum (no roots), `M / Γ₀(R) = M`. -/
noncomputable def quotientRootSpanEquivOfIsEmpty [IsEmpty ι] : (M ⧸ P.rootSpan ℤ) ≃ₗ[ℤ] M :=
  Submodule.quotEquivOfEqBot _ (by
    rw [RootPairing.rootSpan, Set.range_eq_empty, Submodule.span_empty])

variable [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- XXI.6.6.12: for a simply connected datum, `M = Λ(𝓡)`, so `M / Γ₀(R) ≅ Z(𝓡) = Λ(𝓡) / Γ₀(R)`. -/
noncomputable def zGroupEquivQuotientOfIsSimplyConnected (hP : IsSimplyConnected P) :
    (M ⧸ P.rootSpan ℤ) ≃ₗ[ℤ] zGroup P :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofBijective (toWeights P) (isSimplyConnected_iff_bijective_toWeights.mp hP)) (by
      change (P.rootSpan ℤ).map (toWeights P) = LinearMap.range (toWeights P ∘ₗ (P.rootSpan ℤ).subtype)
      rw [LinearMap.range_comp, Submodule.range_subtype])

end SGA.SGA3.ExposeXXI
