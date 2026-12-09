/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.IntegralDomain


/-!
# `A⟨X⟩`: a faithfully flat extension with infinite residue fields

`MonicLocalization A` is `A[X]` localized at the monic polynomials (Nagata's `A⟨X⟩`). It is
faithfully flat over `A` (`faithfullyFlat_monicLocalization`): `p A[X]` contains no monic
polynomial. All its residue fields are infinite (`infinite_residueField_monicLocalization`): over
a maximal ideal `p` of `A` the only prime is `p A[X]`, because a nonzero prime of `k(p)[X]` contains
a monic polynomial, which lifts to a monic polynomial over `A`
(`le_map_C_of_disjoint_monicSubmonoid`); over a prime that is not maximal, the residue field
contains `A / p`, an infinite domain.

This is the usual way to reduce statements about local rings to the case of an infinite residue
field (SGA 3 XIV 2.9, (C₂) ⇒ (C₁)).
-/

open Polynomial

namespace SGA.Foundations

variable (A : Type*) [CommRing A]

/-- The submonoid of monic polynomials. -/
def monicSubmonoid : Submonoid A[X] where
  carrier := {p | p.Monic}
  one_mem' := monic_one
  mul_mem' := Monic.mul

/-- `A[X]` localized at the monic polynomials. -/
abbrev MonicLocalization := Localization (monicSubmonoid A)

variable {A}

lemma mem_monicSubmonoid {p : A[X]} : p ∈ monicSubmonoid A ↔ p.Monic := Iff.rfl

/-- A prime ideal of `A[X]` which contains no monic polynomial, and lies over a maximal ideal `p`
of `A`, is `p A[X]`. -/
lemma le_map_C_of_disjoint_monicSubmonoid {Q : Ideal A[X]} [Q.IsPrime]
    (hQ : Disjoint (monicSubmonoid A : Set A[X]) Q) (hp : (Q.comap C).IsMaximal) :
    Q ≤ Ideal.map C (Q.comap C) := by
  set p := Q.comap (C : A →+* A[X])
  intro f hf
  by_contra hfp
  let k := A ⧸ p
  let φ : A[X] →+* k[X] := Polynomial.mapRingHom (Ideal.Quotient.mk p)
  have hφ : Function.Surjective φ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = Ideal.map C p := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hkerQ : RingHom.ker φ ≤ Q := by
    rw [hker, Ideal.map_le_iff_le_comap]
  have hQ' : (Q.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hkerQ
  have hne : Q.map φ ≠ ⊥ := by
    intro h
    apply hfp
    rw [← hker]
    rw [RingHom.mem_ker, ← Ideal.mem_bot, ← h]
    exact Ideal.mem_map_of_mem φ hf
  let : Field k := Ideal.Quotient.field p
  obtain ⟨g, hgQ, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmon : (g * C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg0
  have hmem : g * C g.leadingCoeff⁻¹ ∈ Q.map φ := Ideal.mul_mem_right _ _ hgQ
  obtain ⟨G, hG, -, hGmon⟩ := lifts_and_natDegree_eq_and_monic (f := Ideal.Quotient.mk p)
    (p := g * C g.leadingCoeff⁻¹)
    (by rw [lifts_iff_coeff_lifts]; exact fun n ↦ Ideal.Quotient.mk_surjective _) hmon
  have hGQ : G ∈ Q := by
    have : G ∈ (Q.map φ).comap φ := by
      rw [Ideal.mem_comap]
      change Polynomial.map _ G ∈ _
      rw [hG]
      exact hmem
    rwa [Ideal.comap_map_of_surjective _ hφ, sup_eq_left.2 (by
      rw [← RingHom.ker_eq_comap_bot]; exact hkerQ)] at this
  exact Set.disjoint_left.1 hQ hGmon hGQ


/-- No monic polynomial lies in `p A[X]`. -/
lemma disjoint_monicSubmonoid_map_C (p : Ideal A) [p.IsPrime] :
    Disjoint (monicSubmonoid A : Set A[X]) (Ideal.map C p) := by
  rw [Set.disjoint_left]
  intro f hf hfp
  have := Ideal.mem_map_C_iff.1 hfp f.natDegree
  rw [Monic.coeff_natDegree hf] at this
  exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 this)

variable (A) in
/-- `A⟨X⟩` is flat over `A`. -/
instance flat_monicLocalization : Module.Flat A (MonicLocalization A) :=
  Module.Flat.trans A A[X] _

variable (A) in
/-- `A⟨X⟩` is faithfully flat over `A`: the prime `p A[X]` contains no monic polynomial. -/
instance faithfullyFlat_monicLocalization : Module.FaithfullyFlat A (MonicLocalization A) := by
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ?_
  let Q' := Ideal.map C p.asIdeal
  have hQ' : Q'.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hdisj := disjoint_monicSubmonoid_map_C p.asIdeal
  let J := Q'.map (algebraMap A[X] (MonicLocalization A))
  have hJ : J.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (monicSubmonoid A) _ Q' hQ' hdisj
  refine ⟨⟨J, hJ⟩, PrimeSpectrum.ext ?_⟩
  change J.comap (algebraMap A _) = p.asIdeal
  have hJQ : J.comap (algebraMap A[X] (MonicLocalization A)) = Q' :=
    IsLocalization.under_map_of_isPrime_disjoint (monicSubmonoid A) (MonicLocalization A) hQ' hdisj
  rw [IsScalarTower.algebraMap_eq A A[X] (MonicLocalization A), ← Ideal.comap_comap, hJQ]
  ext a
  rw [Ideal.mem_comap, Polynomial.algebraMap_eq, Ideal.mem_map_C_iff]
  refine ⟨fun h ↦ by simpa using h 0, fun h n ↦ ?_⟩
  rw [coeff_C]
  split_ifs
  · exact h
  · exact p.asIdeal.zero_mem

/-- The residue fields of `A⟨X⟩` are infinite. Over a maximal ideal `p` of `A`, the only prime is
`p A[X]` (`le_map_C_of_disjoint_monicSubmonoid`), and the powers of `X` stay distinct; over a prime
`p` which is not maximal, the residue field contains `A / p`, an infinite domain. -/
theorem infinite_residueField_monicLocalization (Q : PrimeSpectrum (MonicLocalization A)) :
    Infinite Q.asIdeal.ResidueField := by
  set B := MonicLocalization A
  set K := Q.asIdeal.ResidueField
  set Q' := Q.asIdeal.comap (algebraMap A[X] B)
  obtain ⟨hQ'p, hdisj⟩ :=
    (IsLocalization.isPrime_iff_isPrime_disjoint (monicSubmonoid A) B Q.asIdeal).1 Q.isPrime
  have hres (f : A[X]) : algebraMap B K (algebraMap A[X] B f) = 0 ↔ f ∈ Q' := by
    rw [Ideal.algebraMap_residueField_eq_zero, Ideal.mem_comap]
  set p := Q'.comap (C : A →+* A[X])
  have hpp : p.IsPrime := Ideal.comap_isPrime _ _
  by_cases hmax : p.IsMaximal
  · have hle := le_map_C_of_disjoint_monicSubmonoid hdisj hmax
    refine Infinite.of_injective (fun n : ℕ ↦ algebraMap B K (algebraMap A[X] B (X ^ n)))
      fun n m hnm ↦ ?_
    by_contra hne
    have hmem : X ^ n - X ^ m ∈ Q' := (hres _).1 (by
      rw [map_sub, map_sub, sub_eq_zero]
      exact hnm)
    have h2 := Ideal.mem_map_C_iff.1 (hle hmem) n
    rw [coeff_sub, coeff_X_pow_self, coeff_X_pow, ite_eq_right_iff.2 fun h ↦ absurd h hne,
      sub_zero] at h2
    exact hpp.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  · have hinf : Infinite (A ⧸ p) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hmax (Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _))
    let g : A →+* K := (algebraMap B K).comp ((algebraMap A[X] B).comp C)
    have hg (a : A) : g a = 0 ↔ a ∈ p := by
      change algebraMap B K (algebraMap A[X] B (C a)) = 0 ↔ _
      rw [hres]
      rfl
    refine Infinite.of_injective (Ideal.Quotient.lift p g fun a ha ↦ (hg a).2 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.lift_mk, hg] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx

end SGA.Foundations
