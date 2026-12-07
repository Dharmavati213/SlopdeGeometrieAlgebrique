/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The fibre over a prime as a total ring of fractions

Let `S` be a flat `R`-algebra and `p` a prime of `R`. Write `A = S ⧸ pS`. The fibre `κ(p) ⊗_R S` receives a ring map from `A`
(`Ideal.fiberQuotientHom`), which is injective (`Ideal.fiberQuotientHom_injective`). If the fibre has dimension zero (for example if
`S` is ind-étale over `R`), then the fibre is the total ring of fractions of `A` (`Ideal.isFractionRing_fiber`).

We also prove `dim (R ⧸ p) + ht p ≤ dim R` (`Ideal.ringKrullDim_quotient_add_height_le`).
-/

open TensorProduct

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime]

/-- The ring map `S ⧸ pS → κ(p) ⊗_R S`. -/
noncomputable def fiberQuotientHom : S ⧸ p.map (algebraMap R S) →+* p.Fiber S :=
  Ideal.Quotient.lift _ (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom fun a ha => by
    have h : p.map (algebraMap R S) ≤ RingHom.ker (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom := by
      refine Ideal.map_le_iff_le_comap.2 fun r hr => ?_
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        Algebra.TensorProduct.algebraMap_apply, Ideal.algebraMap_residueField_eq_zero.2 hr, TensorProduct.zero_tmul]
    exact h ha

@[simp]
theorem fiberQuotientHom_mk (s : S) : fiberQuotientHom p (Ideal.Quotient.mk _ s) = (1 : p.ResidueField) ⊗ₜ[R] s :=
  rfl

/-- The image of `r ∈ R` in the fibre is the image of `r` in `S ⧸ pS`. -/
theorem fiberQuotientHom_algebraMap (r : R) :
    fiberQuotientHom p (Ideal.Quotient.mk _ (algebraMap R S r)) = algebraMap R (p.Fiber S) r := by
  rw [fiberQuotientHom_mk, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]

/-- If `S` is flat over `R`, the map `S ⧸ pS → κ(p) ⊗_R S` is injective. -/
theorem fiberQuotientHom_injective [Module.Flat R S] : Function.Injective (fiberQuotientHom (S := S) p) := by
  let g : (R ⧸ p) →ₗ[R] p.ResidueField := (IsScalarTower.toAlgHom R (R ⧸ p) p.ResidueField).toLinearMap
  have hg : Function.Injective g := Ideal.injective_algebraMap_quotient_residueField p
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S) g hg
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S p).toLinearEquiv.restrictScalars R
  have he : ∀ s : S, e (Ideal.Quotient.mk _ s) = s ⊗ₜ[R] (1 : R ⧸ p) := fun _ => rfl
  have heq : ⇑(fiberQuotientHom (S := S) p) = (TensorProduct.comm R S p.ResidueField) ∘ (g.lTensor S) ∘ e := by
    funext a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [Function.comp_apply, he, LinearMap.lTensor_tmul, fiberQuotientHom_mk, TensorProduct.comm_tmul, g,
      AlgHom.toLinearMap_apply, map_one]
  rw [heq]
  exact (TensorProduct.comm R S _).injective.comp (h.comp e.injective)

/-- In a ring of dimension zero, a nonzerodivisor is a unit. -/
theorem isUnit_of_mem_nonZeroDivisors_of_krullDimLE_zero {T : Type*} [CommRing T] [Ring.KrullDimLE 0 T] {t : T}
    (ht : t ∈ nonZeroDivisors T) : IsUnit t := by
  by_contra hu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  have := hm.isPrime
  have hmin : m ∈ minimalPrimes T := Ideal.mem_minimalPrimes_of_krullDimLE_zero m
  exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hmin) hmem ht

/-- Let `f : C → T` be injective, with `T` of dimension zero. Suppose that every `t` in `T` can be written `f(c) / f(m)` with `f(m)` a
unit. Then `T` is the total ring of fractions of `C`. -/
theorem _root_.IsFractionRing.of_injective_of_krullDimLE_zero {C T : Type*} [CommRing C] [CommRing T] [Ring.KrullDimLE 0 T]
    (f : C →+* T) (hf : Function.Injective f) (h : ∀ t : T, ∃ m c : C, IsUnit (f m) ∧ f m * t = f c) :
    letI := f.toAlgebra
    IsFractionRing C T := by
  let := f.toAlgebra
  have hnzd : ∀ a ∈ nonZeroDivisors C, IsUnit (f a) := fun a ha => by
    refine isUnit_of_mem_nonZeroDivisors_of_krullDimLE_zero (mem_nonZeroDivisors_iff_right.2 fun t ht => ?_)
    obtain ⟨m, b, hm, hb⟩ := h t
    have hba : b * a = 0 := hf (by rw [map_mul, ← hb, mul_assoc, ht, mul_zero, map_zero])
    rw [mem_nonZeroDivisors_iff_right.1 ha b hba, map_zero] at hb
    exact hm.mul_right_eq_zero.1 hb
  refine { map_units := fun a => hnzd a a.2, surj := fun t => ?_, exists_of_eq := fun {a b} hab => ⟨1, by rw [hf hab]⟩ }
  obtain ⟨m, c, hm, hc⟩ := h t
  have hmem : m ∈ nonZeroDivisors C := mem_nonZeroDivisors_iff_right.2 fun b hb => hf (by
    rw [map_zero]
    exact hm.mul_left_eq_zero.1 (by rw [← map_mul, hb, map_zero]))
  refine ⟨⟨c, ⟨m, hmem⟩⟩, ?_⟩
  change t * f m = f c
  rw [mul_comm, hc]

/-- The elements of `R` outside `p` become units in the fibre. -/
theorem isUnit_algebraMap_fiber {r : R} (hr : r ∉ p) : IsUnit (algebraMap R (p.Fiber S) r) := by
  rw [IsScalarTower.algebraMap_apply R p.ResidueField (p.Fiber S)]
  exact (isUnit_iff_ne_zero.2 (mt Ideal.algebraMap_residueField_eq_zero.1 hr)).map _

/-- Let `S` be flat over `R`, and `p` a prime of `R` whose fibre `κ(p) ⊗_R S` has dimension zero. Then the fibre is the total ring of
fractions of `S ⧸ pS`. -/
theorem isFractionRing_fiber [Module.Flat R S] [Ring.KrullDimLE 0 (p.Fiber S)] :
    letI := (fiberQuotientHom (S := S) p).toAlgebra
    IsFractionRing (S ⧸ p.map (algebraMap R S)) (p.Fiber S) := by
  refine IsFractionRing.of_injective_of_krullDimLE_zero _ (fiberQuotientHom_injective p) fun t => ?_
  obtain ⟨r, hr, s, hs⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p t
  refine ⟨Ideal.Quotient.mk _ (algebraMap R S r), Ideal.Quotient.mk _ s, ?_, ?_⟩
  · rw [fiberQuotientHom_algebraMap]
    exact isUnit_algebraMap_fiber p hr
  · rw [fiberQuotientHom_algebraMap, ← Algebra.smul_def, hs, fiberQuotientHom_mk]

/-- If `pS = 0`, the fibre `κ(p) ⊗_R S` is the total ring of fractions of `S` itself (same hypotheses as `isFractionRing_fiber`). -/
theorem isFractionRing_fiber_of_map_eq_bot [Module.Flat R S] [Ring.KrullDimLE 0 (p.Fiber S)] (hp : p.map (algebraMap R S) = ⊥) :
    letI := (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom.toAlgebra
    IsFractionRing S (p.Fiber S) := by
  refine IsFractionRing.of_injective_of_krullDimLE_zero _ (fun a b hab => ?_) fun t => ?_
  · have h := fiberQuotientHom_injective (S := S) p
      (show fiberQuotientHom p (Ideal.Quotient.mk _ a) = fiberQuotientHom p (Ideal.Quotient.mk _ b) from hab)
    rwa [Ideal.Quotient.eq, hp, Ideal.mem_bot, sub_eq_zero] at h
  · obtain ⟨r, hr, s, hs⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p t
    have h : (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) (algebraMap R S r) = algebraMap R (p.Fiber S) r :=
      AlgHom.commutes _ r
    refine ⟨algebraMap R S r, s, ?_, ?_⟩
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h]
      exact isUnit_algebraMap_fiber p hr
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h]
      rw [← Algebra.smul_def, hs]
      rfl

/-- If `S` is flat over `R` and the fibre `κ(p) ⊗_R S` is reduced, then `S ⧸ pS` is reduced. -/
theorem isReduced_quotient_of_isReduced_fiber [Module.Flat R S] [IsReduced (p.Fiber S)] :
    IsReduced (S ⧸ p.map (algebraMap R S)) :=
  isReduced_of_injective _ (fiberQuotientHom_injective p)

/-- `dim (R ⧸ p) + ht p ≤ dim R` for a prime `p`. -/
theorem ringKrullDim_quotient_add_height_le : ringKrullDim (R ⧸ p) + (p.height : WithBot ℕ∞) ≤ ringKrullDim R := by
  let P : PrimeSpectrum R := ⟨p, inferInstance⟩
  have hset : PrimeSpectrum.zeroLocus (R := R) p = Set.Ici P := by
    ext q
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, SetLike.coe_subset_coe]
    exact Iff.rfl
  have hq : ringKrullDim (R ⧸ p) = Order.coheight P := by
    rw [ringKrullDim_quotient, hset, Order.coheight_eq_krullDim_Ici]
  have hh : p.height = Order.height P := PrimeSpectrum.height_eq_orderHeight P
  have : Nonempty (PrimeSpectrum R) := ⟨P⟩
  rw [hq, hh, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, add_comm]
  exact_mod_cast le_iSup (fun a : PrimeSpectrum R => Order.height a + Order.coheight a) P

end Ideal
