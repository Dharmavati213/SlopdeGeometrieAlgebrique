/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Height
import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Defs

/-!
# SGA 4, Exposé XVIII, 2.5: linking two systems of parameters

Any two systems of parameters of a noetherian local ring are the ends of a chain of systems of
parameters, in which each step changes only one element (`reflTransGen_oneParameterChange`).

The proof. Let `u` and `v` be the two systems and fix a place `k`. Choose `x` in the maximal ideal
outside the finitely many minimal primes over `(uᵢ)_{i ≠ k}` and over `(vᵢ)_{i ≠ k}`. We may put `x`
at the place `k`, in `u` and in `v`. After doing this for every `k` the two systems are equal.
-/

universe u

namespace SGA.SGA4.ExposeXVIII

open IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] {d : ℕ}

/-- The systems `u` and `v` of `d` elements differ in at most one place, and both are systems of
parameters. -/
def OneParameterChange (u v : Fin d → A) : Prop :=
  IsSystemOfParameters (List.ofFn u) ∧ IsSystemOfParameters (List.ofFn v) ∧
    ∃ k, ∀ i, i ≠ k → u i = v i

theorem OneParameterChange.symm {u v : Fin d → A} (h : OneParameterChange u v) :
    OneParameterChange v u :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ hk i hi => (hk i hi).symm⟩

omit [IsLocalRing A] in
theorem ofList_ofFn (u : Fin d → A) : Ideal.ofList (List.ofFn u) = Ideal.span (Set.range u) := by
  simp [Ideal.ofList, Set.range, List.mem_ofFn]

theorem isSystemOfParameters_ofFn_iff (u : Fin d → A) :
    IsSystemOfParameters (List.ofFn u) ↔
      (Ideal.span (Set.range u)).radical = maximalIdeal A ∧ ringKrullDim A = d := by
  rw [IsSystemOfParameters, ofList_ofFn, List.length_ofFn]

omit [CommRing A] [IsLocalRing A] in
theorem range_eq_insert (u : Fin d → A) (k : Fin d) :
    Set.range u = insert (u k) (u '' {k}ᶜ) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i = k
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨i, h, rfl⟩
  · rintro (rfl | ⟨i, -, rfl⟩) <;> exact ⟨_, rfl⟩

variable [IsNoetherianRing A]

/-- The maximal ideal is not minimal over `d - 1` elements, if `d` is the dimension. -/
theorem maximalIdeal_notMem_minimalPrimes {u : Fin d → A} (hd : ringKrullDim A = d) (k : Fin d) :
    maximalIdeal A ∉ (Ideal.span (u '' {k}ᶜ)).minimalPrimes := by
  intro h
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.toFinite _) h
  have h2 : ((maximalIdeal A).height : WithBot ℕ∞) = d := by
    rw [maximalIdeal_height_eq_ringKrullDim, hd]
  have h3 : (u '' {k}ᶜ).ncard ≤ d - 1 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_)
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  have h4 : (maximalIdeal A).height = d := by exact_mod_cast h2
  rw [h4] at h1
  have h6 : d ≤ d - 1 := (by exact_mod_cast h1 : d ≤ _).trans h3
  have := k.pos
  omega

/-- We may replace one element of a system of parameters by any `x` of the maximal ideal outside
the minimal primes over the other elements. -/
theorem isSystemOfParameters_update {u : Fin d → A} (hu : IsSystemOfParameters (List.ofFn u))
    (k : Fin d) {x : A} (hx : x ∈ maximalIdeal A)
    (hx' : ∀ P ∈ (Ideal.span (u '' {k}ᶜ)).minimalPrimes, x ∉ P) :
    IsSystemOfParameters (List.ofFn (Function.update u k x)) := by
  rw [isSystemOfParameters_ofFn_iff] at hu ⊢
  refine ⟨?_, hu.2⟩
  have himg : Function.update u k x '' {k}ᶜ = u '' {k}ᶜ :=
    Set.image_congr fun i hi => Function.update_of_ne hi _ _
  rw [range_eq_insert _ k, Function.update_self, himg]
  have hle : Ideal.span (Set.range u) ≤ maximalIdeal A := hu.1 ▸ Ideal.le_radical
  have hmin : maximalIdeal A ∈ (Ideal.span (insert (u k) (u '' {k}ᶜ))).minimalPrimes := by
    rw [← range_eq_insert]
    refine ⟨⟨inferInstance, hle⟩, fun Q hQ _ => ?_⟩
    rw [← hu.1]
    exact hQ.1.radical_le_iff.2 hQ.2
  apply le_antisymm
  · refine (maximalIdeal.isMaximal A).isPrime.radical_le_iff.2 (Ideal.span_le.2 ?_)
    rintro y (rfl | hy)
    · exact hx
    · exact hle (Ideal.subset_span (by rw [range_eq_insert u k]; exact Or.inr hy))
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q hQ => ?_
    have := hQ.2
    by_contra hne
    have hlt : Q < maximalIdeal A :=
      lt_of_le_of_ne (le_maximalIdeal hQ.2.ne_top) fun h => hne h.ge
    refine hx' Q ?_ (hQ.1 (Ideal.subset_span (Or.inl rfl)))
    exact Ideal.mem_minimalPrimes_span_of_mem_minimalPrimes_span_insert hlt _ _ hmin _
      (fun y hy => hQ.1 (Ideal.subset_span (Or.inr hy)))
      (fun y hy => Ideal.le_radical (Ideal.subset_span (Or.inr hy)))

/-- For two systems of parameters and a place `k`, some `x` may be put at the place `k` in both. -/
theorem exists_isSystemOfParameters_update {u v : Fin d → A}
    (hu : IsSystemOfParameters (List.ofFn u)) (hv : IsSystemOfParameters (List.ofFn v))
    (k : Fin d) : ∃ x : A, IsSystemOfParameters (List.ofFn (Function.update u k x)) ∧
      IsSystemOfParameters (List.ofFn (Function.update v k x)) := by
  have hd := ((isSystemOfParameters_ofFn_iff u).1 hu).2
  let S : Set (Ideal A) := (Ideal.span (u '' {k}ᶜ)).minimalPrimes ∪
    (Ideal.span (v '' {k}ᶜ)).minimalPrimes
  have hS : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing A _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A _)
  have hprime : ∀ P ∈ S, P.IsPrime := by rintro P (hP | hP) <;> exact hP.1.1
  have hnot : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ P ∈ S, (P : Set A)) := by
    intro h
    obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime_finite hS (f := id) ⊥ ⊥
      (fun P hP _ _ => hprime P hP)).1 h
    have : P = maximalIdeal A := le_antisymm (le_maximalIdeal (hprime P hP).ne_top) hle
    subst this
    rcases hP with hP | hP
    · exact maximalIdeal_notMem_minimalPrimes hd k hP
    · exact maximalIdeal_notMem_minimalPrimes hd k hP
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.1 hnot
  simp only [Set.mem_iUnion, not_exists] at hxS
  exact ⟨x, isSystemOfParameters_update hu k hx fun P hP => hxS P (Or.inl hP),
    isSystemOfParameters_update hv k hx fun P hP => hxS P (Or.inr hP)⟩

/-- XVIII.2.5: two systems of parameters `u` and `v` of a local ring are the ends of a chain of
systems of parameters, each of which differs from the one before in only one place.

More general than SGA: the noetherian local ring `A` need not be Cohen–Macaulay. The chain is written
as the reflexive-transitive closure of the relation `OneParameterChange`. -/
theorem reflTransGen_oneParameterChange {u v : Fin d → A}
    (hu : IsSystemOfParameters (List.ofFn u)) (hv : IsSystemOfParameters (List.ofFn v)) :
    Relation.ReflTransGen OneParameterChange u v := by
  have key : ∀ S : Finset (Fin d), ∃ u' v' : Fin d → A,
      IsSystemOfParameters (List.ofFn u') ∧ IsSystemOfParameters (List.ofFn v') ∧
      Relation.ReflTransGen OneParameterChange u u' ∧
      Relation.ReflTransGen OneParameterChange v' v ∧ ∀ i ∈ S, u' i = v' i := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨u, v, hu, hv, .refl, .refl, by simp⟩
    | insert k S hk ih =>
      obtain ⟨u', v', hu', hv', h1, h2, h3⟩ := ih
      obtain ⟨x, hx1, hx2⟩ := exists_isSystemOfParameters_update hu' hv' k
      refine ⟨_, _, hx1, hx2, h1.tail ⟨hu', hx1, k, fun i hi => ?_⟩,
        .head ⟨hx2, hv', k, fun i hi => ?_⟩ h2, fun i hi => ?_⟩
      · rw [Function.update_of_ne hi]
      · rw [Function.update_of_ne hi]
      · by_cases hik : i = k
        · subst hik; simp
        · rw [Function.update_of_ne hik, Function.update_of_ne hik]
          exact h3 i ((Finset.mem_insert.1 hi).resolve_left hik)
  obtain ⟨u', v', -, -, h1, h2, h3⟩ := key Finset.univ
  obtain rfl : u' = v' := funext fun i => h3 i (Finset.mem_univ i)
  exact h1.trans h2

end SGA.SGA4.ExposeXVIII
