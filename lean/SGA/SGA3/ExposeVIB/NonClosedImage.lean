/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Polynomial.Roots

/-!
# SGA 3, Exposé VI_B, 1.2.2 and 1.4.3: a homomorphism `ℤ → G_a` with non-closed image

Let `k` be a field of characteristic `0` and `a ∈ k` nonzero. The homomorphism `u : ℤ_k → G_{a,k}`,
`n ↦ n a`, has kernel `0` (`injective_multiplesPoint`), but its image, the set of the points
`n a` of the affine line, is not closed: its closure contains the generic point, since a polynomial
vanishing at all `n a` is `0` (`not_isClosed_range_multiplesPoint`). So `u(G)` is not closed in `H`
(1.2.2), and `u` is not a closed immersion (1.4.3).

The repository has no group scheme `G_a`; the statement is on the points of `𝔸¹_k = Spec k[T]`,
that is, on the prime ideals `ker(ev_{n a})` of `k[T]`. A morphism of `k`-groups `ℤ_k → G_{a,k}`
is `n ↦ n a` with `a = u(1)`, and its image is this set of points.
-/

universe u

open Polynomial

namespace SGA.SGA3.ExposeVIB

variable {k : Type u} [Field k] [CharZero k] {a : k}

/-- The points `n a`, `n ∈ ℤ`, of the affine line, as prime ideals of `k[T]`. -/
noncomputable def multiplesPoint (a : k) (n : ℤ) : PrimeSpectrum k[X] :=
  ⟨RingHom.ker (evalRingHom ((n : k) * a)), RingHom.ker_isPrime _⟩

/-- **VI_B 1.4.3**: the points `n a` are pairwise distinct (the map `n ↦ n a` has kernel `0`). -/
theorem injective_multiplesPoint (ha : a ≠ 0) : Function.Injective (multiplesPoint a) := by
  intro n m h
  have h1 : X - C ((n : k) * a) ∈ (multiplesPoint a m).asIdeal := by
    rw [← h]
    change X - C ((n : k) * a) ∈ RingHom.ker (evalRingHom ((n : k) * a))
    rw [RingHom.mem_ker, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self]
  change X - C ((n : k) * a) ∈ RingHom.ker (evalRingHom ((m : k) * a)) at h1
  rw [RingHom.mem_ker, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_eq_zero] at h1
  exact_mod_cast mul_right_cancel₀ ha h1.symm

/-- **VI_B 1.2.2**: in characteristic `0`, for `a ≠ 0`, the set of the points `n a` (`n ∈ ℤ`) of the
affine line is not closed: its closure contains the generic point. -/
theorem not_isClosed_range_multiplesPoint (ha : a ≠ 0) :
    ¬ IsClosed (Set.range (multiplesPoint a)) := by
  intro hc
  have hinj : Function.Injective fun n : ℤ ↦ (n : k) * a := fun n m h ↦ by
    simpa [ha] using h
  have hmem : (⟨⊥, inferInstance⟩ : PrimeSpectrum k[X]) ∈
      closure (Set.range (multiplesPoint a)) := by
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
    intro p hp
    rw [SetLike.mem_coe, PrimeSpectrum.mem_vanishingIdeal] at hp
    have : p = 0 := by
      refine eq_zero_of_infinite_isRoot p (Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_)
      have := hp (multiplesPoint a n) ⟨n, rfl⟩
      simpa [multiplesPoint] using this
    simp [this]
  rw [hc.closure_eq] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h1 : X - C ((n : k) * a) ∈ (multiplesPoint a n).asIdeal := by
    change X - C ((n : k) * a) ∈ RingHom.ker (evalRingHom ((n : k) * a))
    rw [RingHom.mem_ker, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self]
  rw [hn] at h1
  exact X_sub_C_ne_zero ((n : k) * a) ((Submodule.mem_bot _).1 h1)

end SGA.SGA3.ExposeVIB
