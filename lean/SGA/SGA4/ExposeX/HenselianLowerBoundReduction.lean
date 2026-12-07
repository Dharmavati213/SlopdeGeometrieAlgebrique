/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianUpperBound
import SGA.SGA4.ExposeX.LerayTwoDegrees

/-!
# SGA 4 X 2.2, the lower bound, reduced to one nonvanishing statement

Let `A` be a noetherian henselian local domain of dimension at most one (for instance a henselian discrete
valuation ring), with fraction field `K` and residue field `k`, and `ℓ` invertible in `A`. Let
`j : Spec K ⟶ Spec A`. Suppose `cd_ℓ k = c` is finite.

`le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one`: if some sheaf `F` on `Spec K`, killed by a
power of `ℓ`, has `H^c(Spec A, R¹j_* F) ≠ 0`, then `cd_ℓ K ≥ c + 1`.

This puts together steps 1 to 3 of the plan for the lower bound (log of sga2-next21):

1. `H^q(Spec A, G) = 0` for `q > c` and `G` killed by a power of `ℓ` (Gabber's theorem, from Stacks:
   `isTorsionVanishingBound_spec_of_henselianLocalRing`);
2. `R^q j_* F = 0` for `q ≥ 2` (Gabber's bound for strictly henselian rings, from Stacks:
   `isZero_rightDerived_spec_residueField_of_lt`);
3. the Leray spectral sequence with two rows (`nontrivial_sheafH_succ_of_nontrivial_rightDerived_one`).

Step 4 is missing: a sheaf `F` (after a finite étale extension of `A`) with `H^c(Spec A, R¹j_* F) ≠ 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
  IsLocalRing

namespace SGA.SGA4.ExposeX

variable (A : Type u) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A] [IsDomain A]

/-- SGA 4 X 2.2, the inequality `cd_ℓ K ≥ cd_ℓ k + 1`, reduced to one nonvanishing statement. Let `A` be a
noetherian henselian local domain of dimension at most one, with fraction field `K = κ(0)` and residue field
`k`, and `ℓ` invertible in `A`, with `cd_ℓ k = c`. Let `j : Spec K ⟶ Spec A`. If a sheaf `F` on `Spec K`, killed
by `ℓ^m`, has `H^c(Spec A, R¹j_* F) ≠ 0`, then `cd_ℓ K ≥ c + 1`.

This is not yet SGA's statement: the nonvanishing is a hypothesis. SGA takes a henselian discrete valuation
ring; here `A` is any noetherian henselian local domain of dimension at most one. -/
theorem le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one (hdim : ringKrullDim A ≤ 1)
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : A)) {c : ℕ}
    (hc : etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) = c) (m : ℕ)
    (F : Sheaf (Spec (.of (⊥ : Ideal A).ResidueField)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : ∀ (T : (Spec (.of (⊥ : Ideal A).ResidueField)).Etale) (x : F.obj.obj (op T)), (ℓ ^ m) • x = 0)
    (h : Nontrivial (Sheaf.H.{u + 1} (((smallEtaleDirectImageAb.{u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap A (⊥ : Ideal A).ResidueField)))).rightDerived 1).obj F) c)) :
    ((c + 1 : ℕ) : ℕ∞) ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal A).ResidueField)) := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (⊥ : Ideal A).ResidueField))
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    simp at hℓ
  have hn : 0 < ℓ ^ m := pos_of_ne_zero (pow_ne_zero m hℓ0)
  have hnA : IsUnit ((ℓ ^ m : ℕ) : A) := by
    rw [Nat.cast_pow]
    exact hℓ.pow m
  -- step 2: `R^q j_* F = 0` for `q ≥ 2`
  have h₂ (q : ℕ) (hq : 2 ≤ q) : IsZero (((smallEtaleDirectImageAb.{u + 1} j).rightDerived q).obj F) :=
    isZero_rightDerived_spec_residueField_of_lt A hn (ZariskiRiemann.fractionFieldVanishingBound (ℓ ^ m)) ⊥
      le_rfl (by exact_mod_cast hdim) hnA F hF (by lia)
  -- step 1: `H^{c+2}(Spec A, j_* F) = 0`
  have hk := isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ)
    (X := Spec (.of (ResidueField A))) m
  rw [hc] at hk
  have hA := isTorsionVanishingBound_spec_of_henselianLocalRing A hn hk
  have h₀ := hA ((smallEtaleDirectImageAb.{u + 1} j).obj F)
    ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2
      (nsmul_id_obj_eq_zero _ ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero F).1 hF)))
    (c + 2) (WithBot.coe_lt_coe.2 (by exact_mod_cast (by lia : c < c + 2)))
  -- step 3
  have hF' := nontrivial_sheafH_succ_of_nontrivial_rightDerived_one j F c h₂ h₀ h
  by_contra hlt
  rw [not_le] at hlt
  have hle : etaleCohomologicalDimensionAt ℓ (Spec (.of (⊥ : Ideal A).ResidueField)) ≤ (c : ℕ∞) :=
    Order.le_of_lt_add_one (by exact_mod_cast hlt)
  have hs := (etaleCohomologicalDimensionAt_le_iff (c : ℕ∞)).1 hle m F hF (c + 1)
    (WithBot.coe_lt_coe.2 (by exact_mod_cast (by lia : c < c + 1)))
  exact not_subsingleton _ hs

end SGA.SGA4.ExposeX
