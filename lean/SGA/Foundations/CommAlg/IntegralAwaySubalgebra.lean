/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.FiniteType

/-!
# An algebraic algebra becomes integral after inverting one element

Let `A` be a ring and `K` a field which is algebraic over `A`.

* `Subalgebra.exists_isIntegral_away`: a finitely generated `A`-subalgebra of `K` lies in a finitely generated subalgebra `D'` such that some `a ∈ A` is
  invertible in `D'`, and `D'` is integral over `A[1/a]`.
-/

universe u v

open Polynomial

namespace Subalgebra

variable {A : Type u} {K : Type v} [CommRing A] [Field K] [Algebra A K]

/-- An element which is algebraic over `A` becomes integral after multiplication by an element of `A` which is not zero in `K`. -/
lemma exists_isIntegral_smul {z : K} (hz : ∃ p : A[X], p.map (algebraMap A K) ≠ 0 ∧ aeval z p = 0) :
    ∃ a : A, algebraMap A K a ≠ 0 ∧ IsIntegral A (algebraMap A K a * z) := by
  obtain ⟨p, hp, hpz⟩ := hz
  have hl : p.map (algebraMap A K) ∈ lifts (algebraMap A K) := ⟨p, rfl⟩
  obtain ⟨q, hq, hqd⟩ := exists_degree_eq_of_mem_lifts hl
  have hq0 : q.map (algebraMap A K) ≠ 0 := by rw [hq]; exact hp
  have hqz : q.eval₂ (algebraMap A K) z = 0 := by
    rw [← eval_map, hq, eval_map]
    exact hpz
  refine ⟨q.leadingCoeff, fun h0 ↦ hq0 ?_, RingHom.isIntegralElem_leadingCoeff_mul (algebraMap A K) q z hqz⟩
  have hd : (q.map (algebraMap A K)).degree = q.degree := by rw [hq, ← hqd]
  by_contra hne
  have h1 : (q.map (algebraMap A K)).natDegree = q.natDegree := natDegree_eq_natDegree hd
  have h2 : (q.map (algebraMap A K)).leadingCoeff = 0 := by rw [leadingCoeff, h1, coeff_map, coeff_natDegree, h0]
  exact hne (leadingCoeff_eq_zero.1 h2)

/-- Let `K` be a field which is algebraic over `A`, and `D` a finitely generated subalgebra of `K`. There are `a ∈ A`, not zero in `K`, and a finitely
generated subalgebra `D'` which contains `D`, such that `a` is invertible in `D'` and `D'` is integral over `A[1/a]`. -/
theorem exists_isIntegral_away (halg : ∀ z : K, ∃ p : A[X], p.map (algebraMap A K) ≠ 0 ∧ aeval z p = 0) (D : Subalgebra A K) (hD : D.FG) :
    ∃ (a : A) (D' : Subalgebra A K), algebraMap A K a ≠ 0 ∧ D ≤ D' ∧ D'.FG ∧ ∃ φ : Localization.Away a →+* D',
      φ.comp (algebraMap A (Localization.Away a)) = algebraMap A D' ∧ φ.IsIntegral := by
  classical
  obtain ⟨T, rfl⟩ := hD
  choose b hb hbi using fun z : K ↦ exists_isIntegral_smul (halg z)
  let a : A := ∏ z ∈ T, b z
  have ha : algebraMap A K a ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun z _ ↦ hb z
  let D' : Subalgebra A K := Algebra.adjoin A (↑(insert (algebraMap A K a)⁻¹ T) : Set K)
  have hinv : (algebraMap A K a)⁻¹ ∈ D' := Algebra.subset_adjoin (by simp)
  have hu : IsUnit (algebraMap A D' a) := by
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
    exact mul_inv_cancel₀ ha
  let φ : Localization.Away a →+* D' := IsLocalization.Away.lift a hu
  have hφ : φ.comp (algebraMap A (Localization.Away a)) = algebraMap A D' := IsLocalization.Away.lift_comp a hu
  refine ⟨a, D', ha, Algebra.adjoin_mono (by simp), ⟨_, rfl⟩, φ, hφ, ?_⟩
  -- all elements of `K` which are integral over the localization
  let ψ : Localization.Away a →+* K := D'.val.toRingHom.comp φ
  have hψ (r : A) : ψ (algebraMap A (Localization.Away a) r) = algebraMap A K r := by
    have h1 := congr($hφ r)
    exact congrArg D'.val h1
  let _ : Algebra (Localization.Away a) K := ψ.toAlgebra
  have : IsScalarTower A (Localization.Away a) K := .of_algebraMap_eq fun r ↦ (hψ r).symm
  have hle : D' ≤ (integralClosure (Localization.Away a) K).restrictScalars A := by
    refine Algebra.adjoin_le fun z hz ↦ ?_
    have hinvi : IsIntegral (Localization.Away a) ((algebraMap A K a)⁻¹) := by
      have h1 : ψ (IsLocalization.Away.invSelf a) = (algebraMap A K a)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← hψ a, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [← h1]
      exact isIntegral_algebraMap (R := Localization.Away a) (A := K)
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with h1 | h1
    · rw [h1]
      exact hinvi
    · -- `a z` is integral over `A`
      have h2 : IsIntegral A (algebraMap A K a * z) := by
        have h3 : algebraMap A K a * z = algebraMap A K (∏ w ∈ T.erase z, b w) * (algebraMap A K (b z) * z) := by
          rw [← mul_assoc, ← map_mul, mul_comm (∏ w ∈ T.erase z, b w), Finset.mul_prod_erase T b h1]
        rw [h3]
        exact isIntegral_algebraMap.mul (hbi z)
      have h4 : IsIntegral (Localization.Away a) (algebraMap A K a * z) := h2.tower_top
      have h5 : z = (algebraMap A K a)⁻¹ * (algebraMap A K a * z) := by rw [inv_mul_cancel_left₀ ha]
      change IsIntegral (Localization.Away a) z
      rw [h5]
      exact hinvi.mul h4
  intro d
  obtain ⟨p, hp, hpd⟩ := hle d.2
  refine ⟨p, hp, Subtype.ext ?_⟩
  have h1 : D'.val.toRingHom (p.eval₂ φ d) = p.eval₂ ψ (d : K) := hom_eval₂ p φ D'.val.toRingHom d
  exact h1.trans hpd

end Subalgebra
