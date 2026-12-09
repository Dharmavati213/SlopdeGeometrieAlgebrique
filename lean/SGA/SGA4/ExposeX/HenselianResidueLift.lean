/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/QuasiCoherentSheaves/ZeroDimensionalLocalRing.lean
-- They were changed for this repository.
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.Henselian.FiniteEtale
import StacksFrontier.RingTheory.Henselian.QuasiFinite
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-!
# Lifting a finite separable residue extension of a henselian discrete valuation ring

Let `A` be a henselian discrete valuation ring with residue field `k`, and `L/k` a finite separable
extension. Then `L` is the residue field of a henselian discrete valuation ring `S` which is finite
étale over `A`, with `A → S` injective
(`SGA.SGA4.ExposeX.exists_isDiscreteValuationRing_quotient_maximalIdeal_ringEquiv`).

Proof: base change to `k` is an equivalence from finite étale `A`-algebras to finite étale
`k`-algebras (Stacks 04GK, `CommAlgCat.FiniteEtale.isEquivalence_baseChange_residueField`), so there
is a finite étale `S` with `k ⊗_A S ≅ L` (`exists_finite_etale_quotient_ringEquiv`, for any
henselian local `A`). Then `S / 𝔪S` is a field, and every maximal ideal of `S` lies over `𝔪`, so `S`
is local with maximal ideal `𝔪S`. A finite local algebra over a henselian local ring is henselian
(Stacks 04GH), and a local, flat, unramified algebra of finite type over a discrete valuation ring
is one (`IsDiscreteValuationRing.of_formallyUnramified`).

This is the lifting used in SGA 4 X 2.2 to replace `k` by a finite separable extension; SGA uses it
without comment.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA4.ExposeX

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- Over a henselian local ring `A` with residue field `k`, a finite separable extension `L` of `k`
is `S / 𝔪S` for a finite étale `A`-algebra `S` (Stacks 04GK). -/
theorem exists_finite_etale_quotient_ringEquiv (L : Type u) [Field L] [Algebra (ResidueField A) L]
    [FiniteDimensional (ResidueField A) L] [Algebra.IsSeparable (ResidueField A) L] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S), Module.Finite A S ∧ Algebra.Etale A S ∧
      Nonempty (S ⧸ (maximalIdeal A).map (algebraMap A S) ≃+* L) := by
  have : Algebra.FormallyEtale (ResidueField A) L := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FinitePresentation (ResidueField A) L :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (ResidueField A) L := ⟨inferInstance, inferInstance⟩
  let E := CommAlgCat.FiniteEtale.baseChange A (ResidueField A)
  let L' := CommAlgCat.FiniteEtale.of (ResidueField A) L
  let S := E.objPreimage L'
  let e : ResidueField A ⊗[A] S.obj ≃ₐ[ResidueField A] L :=
    CommAlgCat.algEquivOfIso
      ((CommAlgCat.finiteEtale (ResidueField A)).ι.mapIso (E.objObjPreimageIso L'))
  exact ⟨S.obj, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(Algebra.TensorProduct.quotIdealMapEquivQuotTensor S.obj (maximalIdeal A)).toRingEquiv.trans
      e.toRingEquiv⟩⟩

/-- Let `S` be an algebra over a local ring `A`, integral over `A`, such that `S / 𝔪S` is a field.
Then `S` is local with maximal ideal `𝔪S`. -/
theorem isLocalRing_of_isField_quotient_map_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    (S : Type*) [CommRing S] [Algebra A S] [Algebra.IsIntegral A S]
    (h : IsField (S ⧸ (maximalIdeal A).map (algebraMap A S))) :
    IsLocalRing S ∧ ∀ M : Ideal S, M.IsMaximal → M = (maximalIdeal A).map (algebraMap A S) := by
  have hI := Ideal.Quotient.maximal_of_isField _ h
  have huniq : ∀ M : Ideal S, M.IsMaximal → M = (maximalIdeal A).map (algebraMap A S) := by
    intro M hM
    have hc : M.comap (algebraMap A S) = maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hle : (maximalIdeal A).map (algebraMap A S) ≤ M := hc ▸ Ideal.map_comap_le
    exact (hI.eq_of_le hM.ne_top hle).symm
  exact ⟨IsLocalRing.of_unique_max_ideal ⟨_, hI, fun M hM ↦ huniq M hM⟩, huniq⟩

variable [IsDomain A] [IsDiscreteValuationRing A]

/-- **A finite separable extension of the residue field of a henselian discrete valuation ring `A`
is the residue field of a henselian discrete valuation ring finite étale over `A`.** Let `L/k` be
finite separable, `k` the residue field of `A`. There is an `A`-algebra `S`, finite and étale over
`A`, with `A → S` injective, which is a henselian discrete valuation ring with residue field
isomorphic to `L`. -/
theorem exists_isDiscreteValuationRing_quotient_maximalIdeal_ringEquiv (L : Type u) [Field L]
    [Algebra (ResidueField A) L] [FiniteDimensional (ResidueField A) L]
    [Algebra.IsSeparable (ResidueField A) L] :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : HenselianLocalRing S) (_ : Algebra A S),
      Module.Finite A S ∧ Algebra.Etale A S ∧ Function.Injective (algebraMap A S) ∧
        Nonempty (S ⧸ maximalIdeal S ≃+* L) := by
  obtain ⟨S, _, _, hfin, het, ⟨e⟩⟩ := exists_finite_etale_quotient_ringEquiv A L
  have hfield : IsField (S ⧸ (maximalIdeal A).map (algebraMap A S)) :=
    MulEquiv.isField (Field.toIsField L) e.toMulEquiv
  obtain ⟨hloc, -⟩ := isLocalRing_of_isField_quotient_map_maximalIdeal S hfield
  obtain ⟨hhens, hlocal⟩ := (Stacks.Henselian.QuasiFiniteAlgebras.solution.{u, u, u} A).2.1 S hfin
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨hdom, hdvr, hirr, -⟩ := IsDiscreteValuationRing.of_formallyUnramified (A := A) (S := S) hπ
  have hmax : (maximalIdeal A).map (algebraMap A S) = maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal
  refine ⟨S, inferInstance, hdom, hdvr, hhens, inferInstance, hfin, het, ?_,
    ⟨(Ideal.quotEquivOfEq hmax.symm).trans e⟩⟩
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ by_contra fun ha0 ↦ ?_
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  rw [map_mul, map_pow] at ha
  exact pow_ne_zero n hirr.ne_zero ((v.isUnit.map (algebraMap A S)).mul_right_eq_zero.1 ha)

end SGA.SGA4.ExposeX
