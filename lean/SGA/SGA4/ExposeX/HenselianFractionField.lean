/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianLowerBoundKummer
import SGA.SGA4.ExposeX.HenselianResidueLift
import SGA.SGA4.ExposeX.HenselianUpperBound
import SGA.Foundations.Etale.TopDegreeNonvanishing
import SGA.Foundations.Etale.FiniteEtaleTraceSurjective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.PullbackSheafSystem

/-!
# SGA 4 X 2.2 (i): `cd_ℓ K = cd_ℓ k + 1` for a henselian discrete valuation ring

Let `A` be a henselian discrete valuation ring with fraction field `K` and residue field `k`, and
let `ℓ` be a prime invertible in `A`. If `cd_ℓ k` is finite, then `cd_ℓ K = cd_ℓ k + 1`
(`SGA.SGA4.ExposeX.etaleCohomologicalDimensionAt_fractionField_eq`).

`≤` is `etaleCohomologicalDimensionAt_fractionField_le`. For `≥`, let `c = cd_ℓ k`:

1. there is a finite separable `L/k` with `H^c(L, ℤ/ℓ) ≠ 0`
   (`SGA.Foundations.TopDegree.exists_nontrivial_sheafH_constantSheaf`; for `c = 0`, `L = k`);
2. `L` is the residue field of a henselian discrete valuation ring `A_L`, finite étale over `A`
   (`exists_isDiscreteValuationRing_quotient_maximalIdeal_ringEquiv`), and `cd_ℓ L = c`;
3. so `cd_ℓ Frac(A_L) ≥ c + 1`
   (`le_etaleCohomologicalDimensionAt_of_nontrivial_sheafH_torsionConstantSheaf`, which uses the
   Kummer class of a uniformizer);
4. `Frac(A_L)` is algebraic over `K`, so `cd_ℓ Frac(A_L) ≤ cd_ℓ K`
   (`etaleCohomologicalDimensionAt_residueField_bot_le`).

This is SGA's proof, with sheaves in place of the inertia group. Step 4 is SGA's passage from `k` to
a finite separable extension.

Not done: SGA's case (i) also covers `cd_ℓ k = ∞` (then `cd_ℓ K = ∞`), and case (ii), `ℓ` the
characteristic of `k`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity IsLocalRing

namespace SGA.SGA4.ExposeX

/-- Isomorphic rings have the same `H^c(-, ℤ/ℓ)`: if `R ≃ L` and `H^c(Spec L, ℤ/ℓ) ≠ 0`, then
`H^c(Spec R, ℤ/ℓ) ≠ 0`. -/
theorem nontrivial_sheafH_torsionConstantSheaf_of_ringEquiv {R L : Type u} [CommRing R] [CommRing L]
    (e : R ≃+* L) {ℓ c : ℕ}
    (h : Nontrivial (Sheaf.H.{u + 1} (torsionConstantSheaf (Spec (.of L)) ℓ) c)) :
    Nontrivial (Sheaf.H.{u + 1} (torsionConstantSheaf (Spec (.of R)) ℓ) c) := by
  let f : Spec (.of L) ⟶ Spec (.of R) := (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom
  have hb := bijective_etaleCohomologyPullback_of_isIso f
    ((smallEtalePullbackAbConstantIso f).hom.app (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) c
  exact (Equiv.ofBijective _ hb).nontrivial_congr.2 h

/-- `cd_ℓ` does not grow from the fraction field of `A` to the fraction field of a domain `S`
integral over `A` and containing it: `Frac S` is algebraic over `Frac A` (Stacks'
`isTorsionVanishingBound_spec_of_isAlgebraic`). -/
theorem etaleCohomologicalDimensionAt_residueField_bot_le {A S : Type u} [CommRing A] [IsDomain A]
    [CommRing S] [IsDomain S] [Algebra A S] [Algebra.IsIntegral A S]
    (hinj : Function.Injective (algebraMap A S)) (ℓ : ℕ) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal S).ResidueField)) ≤
      etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal A).ResidueField)) := by
  have hbot : (⊥ : Ideal A) = (⊥ : Ideal S).comap (algebraMap A S) :=
    ((RingHom.injective_iff_ker_eq_bot _).1 hinj).symm.trans (RingHom.ker_eq_comap_bot _)
  let : Algebra (⊥ : Ideal A).ResidueField (⊥ : Ideal S).ResidueField :=
    (Ideal.ResidueField.map ⊥ ⊥ (algebraMap A S) hbot).toAlgebra
  have : IsScalarTower A (⊥ : Ideal A).ResidueField (⊥ : Ideal S).ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsScalarTower.algebraMap_apply A S _ a).trans
        (Ideal.ResidueField.map_algebraMap ⊥ ⊥ (algebraMap A S) hbot a).symm
  have : Algebra.IsAlgebraic (⊥ : Ideal A).ResidueField (⊥ : Ideal S).ResidueField :=
    isAlgebraic_of_isFractionRing A S _ _
  refine (etaleCohomologicalDimensionAt_le_iff _).2 fun k ↦ ?_
  exact isTorsionVanishingBound_spec_of_isAlgebraic _ _
    (isTorsionVanishingBound_etaleCohomologicalDimensionAt k)

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A]

/-- For a prime `ℓ` and `cd_ℓ k = c`, there is a finite separable extension `L` of `k` with
`H^c(L, ℤ/ℓ) ≠ 0`. For `c ≥ 1` this is `exists_nontrivial_sheafH_constantSheaf`; for `c = 0` take
`L = k`. -/
theorem exists_nontrivial_sheafH_torsionConstantSheaf (k : Type u) [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {c : ℕ} (hc : etaleCohomologicalDimensionAt ℓ (Spec (.of k)) = c) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
      Algebra.IsSeparable k L ∧
        Nontrivial (Sheaf.H.{u + 1} (torsionConstantSheaf (Spec (.of L)) ℓ) c) := by
  have : Fact (1 < ℓ) := ⟨hℓ.one_lt⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · exact ⟨k, inferInstance, Algebra.id k, inferInstance, inferInstance,
      nontrivial_sheafH_zero_constantSheaf _⟩
  · exact SGA.Foundations.TopDegree.exists_nontrivial_sheafH_constantSheaf k hℓ hc0 hc
      (ULift.{u + 1} (ZMod ℓ)) (k := 1) fun x ↦ ULift.ext _ _ (by simp)

/-- SGA 4 X 2.2 (i), the inequality `cd_ℓ K ≥ cd_ℓ k + 1`. Let `A` be a henselian discrete valuation
ring with fraction field `K = κ(0)` and residue field `k`, and `ℓ` a prime invertible in `A`. If
`cd_ℓ k = c`, then `cd_ℓ K ≥ c + 1`.

How this differs from SGA: `cd_ℓ k` is finite here. -/
theorem le_etaleCohomologicalDimensionAt_fractionField {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓA : IsUnit (ℓ : A))
    {c : ℕ} (hc : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) = c) :
    ((c + 1 : ℕ) : ℕ∞) ≤
      etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal A).ResidueField)) := by
  obtain ⟨L, _, _, _, _, hne⟩ :=
    exists_nontrivial_sheafH_torsionConstantSheaf (ResidueField A) hℓ hc
  obtain ⟨S, _, _, _, _, _, _, _, hinj, ⟨e⟩⟩ :=
    exists_isDiscreteValuationRing_quotient_maximalIdeal_ringEquiv A L
  have hℓS : IsUnit (ℓ : S) := by simpa using hℓA.map (algebraMap A S)
  -- `cd_ℓ` of the residue field of `S` is `cd_ℓ L = c`
  have hcS : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField S))) ≤ c := by
    have h1 := etaleCohomologicalDimensionAt_spec_eq_of_isSeparable (ResidueField A) L hc
    have h2 := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
      (Scheme.Spec.mapIso (e.toCommRingCatIso).op)
    exact (h2.symm.trans h1).le
  have h3 := le_etaleCohomologicalDimensionAt_of_nontrivial_sheafH_torsionConstantSheaf S
    hℓ.ne_zero hℓS hcS (nontrivial_sheafH_torsionConstantSheaf_of_ringEquiv e hne)
  exact h3.trans (etaleCohomologicalDimensionAt_residueField_bot_le hinj ℓ)

/-- **SGA 4 X 2.2 (i).** Let `A` be a henselian discrete valuation ring with fraction field `K` and
residue field `k`, and `ℓ` a prime invertible in `A`. If `cd_ℓ k` is finite, then
`cd_ℓ K = cd_ℓ k + 1`.

How this differs from SGA: SGA does not ask `cd_ℓ k < ∞`; when `cd_ℓ k = ∞` it also says
`cd_ℓ K = ∞`. -/
theorem etaleCohomologicalDimensionAt_fractionField_eq (K : Type u) [Field K] [Algebra A K]
    [IsFractionRing A K] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓA : IsUnit (ℓ : A))
    (hk : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) ≠ ⊤) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of K)) =
      etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) + 1 := by
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hk
  refine le_antisymm (etaleCohomologicalDimensionAt_fractionField_le A K hℓA
    (IsDiscreteValuationRing.ringKrullDim_eq_one A).le) ?_
  let e : (⊥ : Ideal A).ResidueField ≃+* K :=
    IsFractionRing.ringEquivOfRingEquiv (A := A ⧸ (⊥ : Ideal A)) (B := A) (RingEquiv.quotientBot A)
  have h := etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ)
    (Scheme.Spec.mapIso e.toCommRingCatIso.op)
  refine le_of_eq_of_le ?_ ((le_etaleCohomologicalDimensionAt_fractionField A hℓ hℓA hc.symm).trans
    (le_of_eq h.symm))
  rw [← hc]
  push_cast
  rfl

end SGA.SGA4.ExposeX
