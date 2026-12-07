/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersection
import StacksFrontier.RingTheory.CompleteIntersection.FaithfullyFlatDescent
import StacksFrontier.RingTheory.RegularRing.GlobalDimension

/-!
# Quotients of regular local rings by regular sequences

`IsRegularQuotient A n` says that the ring `A` is `R/(f₁, …, f_c)`, where `R` is a regular local
ring of dimension `n + c` and `f₁, …, f_c` is a regular sequence. Such a ring is a complete
intersection (`IsRegularQuotient.isCompleteIntersectionRing`) of dimension `n`
(`IsRegularQuotient.ringKrullDim_eq`), and its depth is `n`
(`IsRegularQuotient.depth_eq`). Dividing by one more regular element lowers `n` by one
(`IsRegularQuotient.of_ker_eq_span`).
-/

universe u

open IsLocalRing RingTheory.Sequence

/-- `A` is the quotient of a regular local ring of dimension `n + c` by a regular sequence of
length `c`. -/
def IsRegularQuotient (A : Type u) [CommRing A] (n : ℕ) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (φ : R →+* A) (rs : List R),
    Function.Surjective φ ∧ IsRegular R rs ∧ Ideal.ofList rs = RingHom.ker φ ∧
      ringKrullDim R = (n + rs.length : ℕ)

namespace IsRegularQuotient

variable {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}

theorem of_isRegularLocalRing [IsRegularLocalRing A] (h : ringKrullDim A = n) :
    IsRegularQuotient A n :=
  ⟨A, inferInstance, inferInstance, RingHom.id A, [], Function.surjective_id, IsRegular.nil A A,
    by rw [Ideal.ofList_nil]; exact ((RingHom.injective_iff_ker_eq_bot _).mp
      Function.injective_id).symm, by simpa using h⟩

theorem of_ringEquiv (e : A ≃+* B) (h : IsRegularQuotient A n) : IsRegularQuotient B n := by
  obtain ⟨R, _, _, φ, rs, hφ, hrs, hker, hdim⟩ := h
  refine ⟨R, _, ‹_›, e.toRingHom.comp φ, rs, e.surjective.comp hφ, hrs, ?_, hdim⟩
  rw [hker]
  ext x
  simp [RingHom.mem_ker]

/-- The quotient of `A` by a regular element is a quotient of the same kind, of dimension one
less. -/
theorem of_ker_eq_span [Nontrivial B] (h : IsRegularQuotient A (n + 1)) (ψ : A →+* B)
    (hψ : Function.Surjective ψ) (a : A) (ha : IsSMulRegular A a)
    (hker : RingHom.ker ψ = Ideal.span {a}) : IsRegularQuotient B n := by
  obtain ⟨R, _, _, φ, rs, hφ, hrs, hkerφ, hdim⟩ := h
  obtain ⟨t, rfl⟩ := hφ a
  have hkerc : Ideal.ofList (rs ++ [t]) = RingHom.ker (ψ.comp φ) := by
    rw [Ideal.ofList_append, Ideal.ofList_singleton, hkerφ, ← RingHom.comap_ker, hker,
      ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective _ hφ, sup_comm]
    rfl
  have hne : Ideal.ofList (rs ++ [t]) ≠ ⊤ := by
    rw [hkerc]
    exact RingHom.ker_ne_top _
  refine ⟨R, _, ‹_›, ψ.comp φ, rs ++ [t], hψ.comp hφ, ⟨?_, ?_⟩, hkerc, ?_⟩
  · refine (isWeaklyRegular_append_iff R rs [t]).mpr ⟨hrs.1, ?_⟩
    refine (isWeaklyRegular_singleton_iff _ t).mpr ?_
    have hI : (Ideal.ofList rs • ⊤ : Ideal R) = RingHom.ker φ := by simp [hkerφ]
    intro x y hxy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hxy' : t * x - t * y ∈ RingHom.ker φ := by
      rw [← hI]
      exact (Submodule.Quotient.eq _).mp hxy
    refine (Submodule.Quotient.eq _).mpr ?_
    show x - y ∈ (Ideal.ofList rs • ⊤ : Ideal R)
    rw [hI, RingHom.mem_ker, map_sub, sub_eq_zero]
    refine ha ?_
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero] at hxy'
    exact hxy'
  · rw [smul_eq_mul, Ideal.mul_top]
    exact hne.symm
  · rw [hdim, List.length_append, List.length_singleton]
    congr 1
    omega

theorem ringKrullDim_eq (h : IsRegularQuotient A n) : ringKrullDim A = n := by
  obtain ⟨R, _, _, φ, rs, hφ, hrs, hker, hdim⟩ := h
  have e : (R ⧸ Ideal.ofList rs) ≃+* A :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs
  rw [ringKrullDim_eq_of_ringEquiv e, hdim] at h
  push_cast at h
  exact (ENat.WithBot.add_natCast_cancel).mp h

variable [IsNoetherianRing A] [IsLocalRing A]

theorem isCompleteIntersectionRing (h : IsRegularQuotient A n) :
    LocalCompleteIntersection.IsCompleteIntersectionRing A := by
  obtain ⟨R, _, _, φ, rs, hφ, hrs, hker, hdim⟩ := h
  have hmem : ∀ x ∈ rs, x ∈ maximalIdeal R := fun x hx ↦
    le_maximalIdeal (show Ideal.ofList rs ≠ ⊤ by rw [hker]; exact RingHom.ker_ne_top φ)
      (Ideal.subset_span hx)
  have : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp ‹_›
  let Rp := Localization.AtPrime (maximalIdeal R)
  let I : Ideal Rp := Ideal.ofList (rs.map (algebraMap R Rp))
  have key : LocalCompleteIntersection.IsCompleteIntersectionCompleteLocalRing
      (AdicCompletion ((maximalIdeal Rp).map (Ideal.Quotient.mk I)) (Rp ⧸ I)) :=
    LocalCompleteIntersection.isCompleteIntersectionCompleteLocalRing_adicCompletion_quotientAtPrime
      R (maximalIdeal R) rs hrs hmem
  let e : R ≃ₐ[R] Rp := IsLocalization.atUnits R (maximalIdeal R).primeCompl (fun x ↦ by
    simpa using! fun a ↦ a)
  have hI : I = (RingHom.ker φ).map e.toRingEquiv.toRingHom := by
    rw [← hker, Ideal.map_ofList]
    rfl
  let e' : A ≃+* Rp ⧸ I := (RingHom.quotientKerEquivOfSurjective hφ).symm.trans
    (Ideal.quotientEquiv _ _ e.toRingEquiv hI)
  have : IsLocalRing (Rp ⧸ I) := e'.isLocalRing
  have hmax : (maximalIdeal Rp).map (Ideal.Quotient.mk I) = maximalIdeal (Rp ⧸ I) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [hmax] at key
  exact LocalCompleteIntersection.isCompleteIntersectionRing_of_ringEquiv e'.symm
    ((LocalCompleteIntersection.isCompleteIntersectionRing_iff_adicCompletion _).mpr key)

theorem depth_eq (h : IsRegularQuotient A n) : Module.depth A (maximalIdeal A) A = n := by
  have h1 : (Module.depth A (maximalIdeal A) A : WithBot ℕ∞) = ringKrullDim A :=
    Stacks.PuncturedSpectrumPicard.isMaximalCohenMacaulay_of_isCompleteIntersectionRing A
      h.isCompleteIntersectionRing
  rw [h.ringKrullDim_eq] at h1
  exact_mod_cast h1

end IsRegularQuotient
