/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianLowerBoundReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.Theorem

/-!
# SGA 4 X 2.2, the lower bound: the nonvanishing can be read on the closed point

Let `A` be a noetherian henselian local domain of dimension at most one, with fraction field `K`, residue field
`k`, and `ℓ` invertible in `A`. Let `j : Spec K ⟶ Spec A` and `i : Spec k ⟶ Spec A`. Suppose `cd_ℓ k = c`.

`le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one`: if some sheaf `F` on `Spec K`,
killed by a power of `ℓ`, has `H^c(Spec k, i^* R¹j_* F) ≠ 0`, then `cd_ℓ K ≥ c + 1`.

This is step 1 of the plan for the nonvanishing (log of sga2-next22). It follows from
`le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one` and Gabber's theorem: restriction to the
closed point is bijective on the cohomology of torsion sheaves (Stacks 09ZI). So the nonvanishing that is still
missing is a statement about a sheaf on `Spec k`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
  IsLocalRing

namespace SGA.SGA4.ExposeX

variable (A : Type u) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A] [IsDomain A]

/-- SGA 4 X 2.2, the inequality `cd_ℓ K ≥ cd_ℓ k + 1`, reduced to one nonvanishing statement on `Spec k`. Let `A`
be a noetherian henselian local domain of dimension at most one, with fraction field `K = κ(0)`, residue field
`k`, and `ℓ` invertible in `A`, with `cd_ℓ k = c`. Let `j : Spec K ⟶ Spec A` and `i : Spec k ⟶ Spec A`. If a
sheaf `F` on `Spec K`, killed by `ℓ^m`, has `H^c(Spec k, i^* R¹j_* F) ≠ 0`, then `cd_ℓ K ≥ c + 1`.

This is not yet SGA's statement: the nonvanishing is a hypothesis. SGA takes a henselian discrete valuation
ring; here `A` is any noetherian henselian local domain of dimension at most one. -/
theorem le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one
    (hdim : ringKrullDim A ≤ 1) {ℓ : ℕ} (hℓ : IsUnit (ℓ : A)) {c : ℕ}
    (hc : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) = c) (m : ℕ)
    (F : Sheaf (Spec (.of (⊥ : Ideal A).ResidueField)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : ∀ (T : (Spec (.of (⊥ : Ideal A).ResidueField)).Etale) (x : F.obj.obj (op T)), (ℓ ^ m) • x = 0)
    (h : Nontrivial (Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0}
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A))))).obj
        (((smallEtaleDirectImageAb.{u + 1}
          (Spec.map (CommRingCat.ofHom (algebraMap A (⊥ : Ideal A).ResidueField)))).rightDerived 1).obj F)) c)) :
    ((c + 1 : ℕ) : ℕ∞) ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal A).ResidueField)) := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (⊥ : Ideal A).ResidueField))
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    simp at hℓ
  have hn : 0 < ℓ ^ m := pos_of_ne_zero (pow_ne_zero m hℓ0)
  -- `R¹j_* F` is killed by `ℓ ^ m`, so it is a torsion sheaf
  have hG := (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2
    (nsmul_id_obj_eq_zero ((smallEtaleDirectImageAb.{u + 1} j).rightDerived 1)
      ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero F).1 hF))
  -- Gabber: restriction to the closed point is bijective
  have hb := etaleCohomologyRestrictionMap_bijective_of_henselianPair A (maximalIdeal A)
    (henselianPair_maximalIdeal A) (((smallEtaleDirectImageAb.{u + 1} j).rightDerived 1).obj F)
    (torsionSheafProperty_of_forall_nsmul_eq_zero hn hG) c
  have h' : Nontrivial (Sheaf.H.{u + 1}
      (((smallEtaleDirectImageAb.{u + 1} j).rightDerived 1).obj F) c) :=
    (Equiv.ofBijective _ hb).nontrivial_congr.2 h
  exact le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one A hdim hℓ hc m F hF h'

end SGA.SGA4.ExposeX
