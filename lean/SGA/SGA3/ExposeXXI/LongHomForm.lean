/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Decomposition

/-!
# SGA 3, Exposé XXI, 7.2.8 and 7.2.9: the form `(u(x), y)`

Let `u : Γ₀(R) → Γ₀(R^*)` be the homomorphism of 7.2.7 with `u(α) = (ℓ(α) / ℓ₀) α^*`, where `ℓ` is
mathlib's `RootForm` and `ℓ₀ > 0` divides every `ℓ(α)` (`exists_longHom`; for an irreducible datum
and `ℓ₀` the smallest `ℓ(α)`, `ℓ(α) / ℓ₀` is SGA's `long(α)`).

* `toLinearMap_longHom_comm` (7.2.8): `(u(α), β) = (u(β), α)` for roots `α, β`.
* `smul_longHom_eq`, `mul_toLinearMap_longHom`: `ℓ₀ u(x) = 2 p(x)` on `Γ₀(R)`, so
  `ℓ₀ (u(x), y) = 2 ℓ(x, y)`.
* `toLinearMap_longHom_symm`, `toLinearMap_longHom_self_pos` (7.2.9): the bilinear form
  `(u(x), y)` on `Γ₀(R)` is symmetric and positive definite, so nondegenerate.

How this differs from SGA: SGA's `long` is taken in each irreducible component (7.2.6); here one
`ℓ₀` is used for all roots, as in `exists_longHom`. For an irreducible datum the two agree.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  {l₀ : ℤ} {u : P.rootSpan ℤ →+ M'}
  (hu : ∀ i, u (P.rootSpanMem ℤ i) = (P.RootForm (P.root i) (P.root i) / l₀) • P.coroot i)
  (hdvd : ∀ i, l₀ ∣ P.RootForm (P.root i) (P.root i))

include hu hdvd in
/-- **XXI.7.2.8**: `(u(α), β) = (u(β), α)` for roots `α, β`. -/
theorem toLinearMap_longHom_comm (h₀ : l₀ ≠ 0) (i j : ι) :
    P.toLinearMap (P.root j) (u (P.rootSpanMem ℤ i)) =
      P.toLinearMap (P.root i) (u (P.rootSpanMem ℤ j)) := by
  rw [hu, hu, map_zsmul, map_zsmul, P.root_coroot_eq_pairing, P.root_coroot_eq_pairing,
    smul_eq_mul, smul_eq_mul]
  refine mul_left_cancel₀ h₀ ?_
  rw [← mul_assoc, ← mul_assoc, Int.mul_ediv_cancel' (hdvd i), Int.mul_ediv_cancel' (hdvd j)]
  exact ell_mul_pairing (P := P) i j

include hu hdvd in
/-- `ℓ₀ u(x) = 2 p(x)` on `Γ₀(R)`: by 1.2.1 (10), `ℓ(α) α^* = 2 p(α)`. -/
theorem smul_longHom_eq (x : P.rootSpan ℤ) : l₀ • u x = 2 • p P (x : M) := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have e : (⟨P.root i, _⟩ : P.rootSpan ℤ) = P.rootSpanMem ℤ i := rfl
    rw [e, hu, smul_smul, Int.mul_ediv_cancel' (hdvd i)]
    exact ell_smul_coroot P i
  | zero =>
    have e : (⟨0, _⟩ : P.rootSpan ℤ) = 0 := rfl
    rw [e, map_zero, smul_zero, ZeroMemClass.coe_zero, map_zero, smul_zero]
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, Submodule.add_mem _ hy hz⟩ : P.rootSpan ℤ) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e, map_add, smul_add, ihy, ihz, Submodule.coe_add, map_add, smul_add]
  | smul a y hy ih =>
    have e : (⟨a • y, Submodule.smul_mem _ a hy⟩ : P.rootSpan ℤ) = a • ⟨y, hy⟩ := rfl
    rw [e, map_zsmul, smul_comm, ih, Submodule.coe_smul, map_zsmul, smul_comm]

include hu hdvd in
/-- `ℓ₀ (u(x), y) = 2 ℓ(x, y)`, where `ℓ` is mathlib's `RootForm`. -/
theorem mul_toLinearMap_longHom (x y : P.rootSpan ℤ) :
    l₀ * P.toLinearMap (y : M) (u x) = 2 * P.RootForm x y := by
  calc l₀ * P.toLinearMap (y : M) (u x) = P.toLinearMap (y : M) (l₀ • u x) := by
        rw [map_zsmul, smul_eq_mul]
    _ = P.toLinearMap (y : M) (2 • p P (x : M)) := by rw [smul_longHom_eq hu hdvd]
    _ = 2 * P.RootForm x y := by
        rw [map_nsmul, p, P.toLinearMap_apply_apply_Polarization, nsmul_eq_mul]
        rfl

include hu hdvd in
/-- **XXI.7.2.9**: the bilinear form `(u(x), y)` on `Γ₀(R)` is symmetric. -/
theorem toLinearMap_longHom_symm (h₀ : l₀ ≠ 0) (x y : P.rootSpan ℤ) :
    P.toLinearMap (y : M) (u x) = P.toLinearMap (x : M) (u y) := by
  refine mul_left_cancel₀ h₀ ?_
  rw [mul_toLinearMap_longHom hu hdvd, mul_toLinearMap_longHom hu hdvd]
  have e := P.rootForm_symmetric.eq (x : M) (y : M)
  simp only [RingHom.id_apply] at e
  rw [e]

include hu hdvd in
/-- **XXI.7.2.9**: the bilinear form `(u(x), y)` on `Γ₀(R)` is positive definite, for `ℓ₀ > 0`. In
particular it is nondegenerate. -/
theorem toLinearMap_longHom_self_pos (h₀ : 0 < l₀) {x : P.rootSpan ℤ} (hx : x ≠ 0) :
    0 < P.toLinearMap (x : M) (u x) := by
  have h₁ := mul_toLinearMap_longHom hu hdvd x x
  have h₂ : 0 < P.RootForm x x :=
    P.rootForm_pos_of_ne_zero x.2 fun h ↦ hx (Subtype.ext h)
  nlinarith

end SGA.SGA3.ExposeXXI
