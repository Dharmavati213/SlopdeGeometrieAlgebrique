/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SimpleRoots

/-!
# SGA 3, Exposé XXI, 4.0: the half-sums of the positive roots in rank 2

Let `{α, β}` be a base of a reduced root datum of semisimple rank 2, with
`(α, β^*) = q` and `(β, α^*) = p`. Writing `2ρ = c α + d β` for the sum of the positive roots,
3.5.1 (`pairing_two_rho`) gives `2c + p d = 2` and `q c + 2d = 2` (`two_rho_eq`). So, with SGA's
conventions (`ℓ(α) ≤ ℓ(β)`):

* `A₁ × A₁`: `2ρ = α + β`;
* `A₂`: `ρ = α + β`;
* `B₂`: `ρ = (4α + 3β)/2`;
* `G₂`: `ρ = 5α + 3β`.

The sums are written for `2ρ`, which lies in `M`.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [P.IsReduced] (b : P.Base) {i j : ι} (hb : (b.support : Set ι) = {i, j})

include hb in
/-- In rank 2, `2ρ = c α + d β` with `2c + (β, α^*) d = 2` and `(α, β^*) c + 2d = 2`. -/
theorem two_rho_eq : ∃ c d : ℤ, ∑ k ∈ posFinset b, P.root k = c • P.root i + d • P.root j ∧
    2 * c + P.pairing j i * d = 2 ∧ P.pairing i j * c + 2 * d = 2 := by
  have hspan : ∑ k ∈ posFinset b, P.root k ∈ Submodule.span ℤ {P.root i, P.root j} := by
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have h := b.root_mem_span_int k
    rwa [hb, Set.image_pair] at h
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hspan
  have hi : i ∈ b.support := by
    rw [← Finset.mem_coe, hb]
    exact Set.mem_insert _ _
  have hj : j ∈ b.support := by
    rw [← Finset.mem_coe, hb]
    exact Set.mem_insert_of_mem _ rfl
  have key (l : ι) (hl : l ∈ b.support) :
      P.toLinearMap (∑ k ∈ posFinset b, P.root k) (P.coroot l) = 2 := by
    rw [map_sum, LinearMap.sum_apply]
    simp only [P.root_coroot_eq_pairing]
    exact pairing_two_rho b hl
  refine ⟨c, d, hcd.symm, ?_, ?_⟩
  · have h := key i hi
    rw [← hcd, map_add, map_zsmul, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, P.pairing_same,
      smul_eq_mul, smul_eq_mul] at h
    linarith
  · have h := key j hj
    rw [← hcd, map_add, map_zsmul, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, P.pairing_same,
      smul_eq_mul, smul_eq_mul] at h
    linarith

include hb in
/-- **XXI.4.0, type `A₁ × A₁`**: `2ρ = α + β`. -/
theorem two_rho_A₁A₁ (hq : P.pairing i j = 0) (hp : P.pairing j i = 0) :
    ∑ k ∈ posFinset b, P.root k = P.root i + P.root j := by
  obtain ⟨c, d, h, h₁, h₂⟩ := two_rho_eq b hb
  rw [hp] at h₁
  rw [hq] at h₂
  obtain rfl : c = 1 := by omega
  obtain rfl : d = 1 := by omega
  simpa using h

include hb in
/-- **XXI.4.0, type `A₂`**: `ρ = α + β`, that is, `2ρ = 2α + 2β`. -/
theorem two_rho_A₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -1) :
    ∑ k ∈ posFinset b, P.root k = (2 : ℤ) • P.root i + (2 : ℤ) • P.root j := by
  obtain ⟨c, d, h, h₁, h₂⟩ := two_rho_eq b hb
  rw [hp] at h₁
  rw [hq] at h₂
  obtain rfl : c = 2 := by omega
  obtain rfl : d = 2 := by omega
  exact h

include hb in
/-- **XXI.4.0, type `B₂`**: `ρ = (4α + 3β)/2`, that is, `2ρ = 4α + 3β`. -/
theorem two_rho_B₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -2) :
    ∑ k ∈ posFinset b, P.root k = (4 : ℤ) • P.root i + (3 : ℤ) • P.root j := by
  obtain ⟨c, d, h, h₁, h₂⟩ := two_rho_eq b hb
  rw [hp] at h₁
  rw [hq] at h₂
  obtain rfl : c = 4 := by omega
  obtain rfl : d = 3 := by omega
  exact h

include hb in
/-- **XXI.4.0, type `G₂`**: `ρ = 5α + 3β`, that is, `2ρ = 10α + 6β`. -/
theorem two_rho_G₂ (hq : P.pairing i j = -1) (hp : P.pairing j i = -3) :
    ∑ k ∈ posFinset b, P.root k = (10 : ℤ) • P.root i + (6 : ℤ) • P.root j := by
  obtain ⟨c, d, h, h₁, h₂⟩ := two_rho_eq b hb
  rw [hp] at h₁
  rw [hq] at h₂
  obtain rfl : c = 10 := by omega
  obtain rfl : d = 6 := by omega
  exact h

end SGA.SGA3.ExposeXXI
