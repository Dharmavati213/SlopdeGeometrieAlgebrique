/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra


/-!
# Standard étale neighbourhoods with large residue fields

`exists_standardEtalePair_le_card`: at a point `s` of `Spec A` with finite residue field, for every
`N` there is a standard étale `A`-algebra `A[X, 1/f'] / (f)` with a point `Q` over `s` whose
residue field has at least `N` elements. Take a finite extension `K` of `k(s)` with at least `N`
elements (`FiniteField.Extension`), a primitive element `α`, and a monic lift `f` of its minimal
polynomial (`A → k(s)` is surjective, `s` being maximal); `Q` is the kernel of the map to `K`
sending `X` to `α`, which is onto.
-/

universe u

open Polynomial IntermediateField

namespace SGA.Foundations

variable {A : Type u} [CommRing A]

/-- At a point `s` with finite residue field, for every `N` there is a standard étale `A`-algebra
with a point above `s` whose residue field has at least `N` elements: adjoin a root of a lift of
the minimal polynomial of a primitive element of a large extension of `k(s)`. -/
theorem exists_standardEtalePair_le_card (s : PrimeSpectrum A) [Finite s.asIdeal.ResidueField]
    (N : ℕ) : ∃ P : StandardEtalePair A, ∃ Q : PrimeSpectrum P.Ring,
      Q.asIdeal.comap (algebraMap A P.Ring) = s.asIdeal ∧ N ≤ Nat.card Q.asIdeal.ResidueField := by
  set k := s.asIdeal.ResidueField
  -- `s` is maximal and `A → k(s)` is surjective
  have hfin : Finite (A ⧸ s.asIdeal) :=
    Finite.of_injective _ s.asIdeal.injective_algebraMap_quotient_residueField
  have hmax : s.asIdeal.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  have hsurj : Function.Surjective (algebraMap A k) := by
    intro y
    obtain ⟨x, rfl⟩ := s.asIdeal.bijective_algebraMap_quotient_residueField.2 y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, rfl⟩
  -- a finite extension `K` of `k` with at least `N` elements, and a primitive element `α`
  obtain ⟨p, hchar⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let K := FiniteField.Extension k p (N + 1)
  have hK : N ≤ Nat.card K := by
    rw [FiniteField.natCard_extension]
    have h2 : 2 ≤ Nat.card k := by
      have := Finite.one_lt_card (α := k)
      omega
    calc N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Nat.card k ^ (N + 1) := Nat.pow_le_pow_left h2 _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k K
  have hαint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hsep : (minpoly k α).Separable := Algebra.IsSeparable.isSeparable k α
  have hlifts : minpoly k α ∈ Polynomial.lifts (algebraMap A k) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n ↦ hsurj _
  obtain ⟨f, hf, -, hfmon⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts (minpoly.monic hαint)
  let P : StandardEtalePair A := ⟨f, hfmon, derivative f, ⟨1, 0, 1, by ring⟩⟩
  let : Algebra A K := ((algebraMap k K).comp (algebraMap A k)).toAlgebra
  have : IsScalarTower A k K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfα : aeval α f = 0 := by
    rw [← Polynomial.aeval_map_algebraMap k, hf, minpoly.aeval]
  have hf'α : aeval α (derivative f) ≠ 0 := by
    rw [← Polynomial.aeval_map_algebraMap k, ← Polynomial.derivative_map, hf]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval k α)
  have hmap : P.HasMap α := ⟨hfα, isUnit_iff_ne_zero.2 hf'α⟩
  let φ := P.lift α hmap
  -- `φ` is surjective: its image contains `k` and `α`
  have hφsurj : Function.Surjective φ := by
    intro y
    have hy : y ∈ (k⟮α⟯ : IntermediateField k K) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    have hqlifts : q ∈ Polynomial.lifts (algebraMap A k) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n ↦ hsurj _
    obtain ⟨q', hq'⟩ := hqlifts
    refine ⟨aeval P.X q', ?_⟩
    change φ (aeval P.X q') = aeval α q
    rw [← Polynomial.aeval_algHom_apply, StandardEtalePair.lift_X, ← hq',
      Polynomial.coe_mapRingHom, Polynomial.aeval_map_algebraMap]
  let Q : PrimeSpectrum P.Ring := ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  have hQmax : Q.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hφsurj
  refine ⟨P, Q, ?_, ?_⟩
  · ext a
    change φ (algebraMap A P.Ring a) = 0 ↔ a ∈ s.asIdeal
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A k K,
      map_eq_zero_iff _ (algebraMap k K).injective, Ideal.algebraMap_residueField_eq_zero]
  · have e1 : P.Ring ⧸ Q.asIdeal ≃ K := (RingHom.quotientKerEquivOfSurjective hφsurj).toEquiv
    have e2 : P.Ring ⧸ Q.asIdeal ≃ Q.asIdeal.ResidueField :=
      Equiv.ofBijective _ Q.asIdeal.bijective_algebraMap_quotient_residueField
    rw [← Nat.card_congr (e2.symm.trans e1)] at hK
    exact hK

end SGA.Foundations
