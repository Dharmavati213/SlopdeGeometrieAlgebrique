/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.TorsionSheavesDefinition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.HenselianNonClosedPoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.LocallyFiniteTypeSiteGabberUnconditional

/-!
# SGA 4, Exposé X, 2.2 and 2.3: upper bounds over a henselian local ring of dimension one

Let `A` be a noetherian henselian local ring of dimension at most one, with residue field `k`. Let `ℓ` be invertible in `A`.

* 2.3, the inequality: `cd_ℓ R(A) ≤ cd_ℓ k + 1`. Here `R(A)` is the ring of rational functions (`RationalFunctionRing`), that is, the product of the
  local rings at the minimal primes (`etaleCohomologicalDimensionAt_rationalFunctionRing_le`).
* 2.2, the inequality `cd_ℓ K ≤ cd_ℓ k + 1`, for a henselian discrete valuation ring with fraction field `K`
  (`etaleCohomologicalDimensionAt_fractionField_le`).

Missing: the opposite inequalities, and case (ii) of 2.2 (`ℓ` is the characteristic of `k`).

SGA uses the cohomology of Galois groups. The proof here uses the Leray spectral sequence for `Spec K ⟶ Spec A`. Higher direct images vanish in degrees
above one by Gabber's bound for strictly henselian rings, which the Stacks library proves. The cohomology of `Spec A` is that of `Spec k`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology IsLocalRing

namespace SGA.SGA4.ExposeX

section UniversalHomeomorphism

variable {X Y : Scheme.{u}}

/-- If `X ⟶ Y` is a universal homeomorphism, a vanishing bound for `X` is one for `Y`. -/
theorem isTorsionVanishingBound_of_universalHomeomorphism (f : X ⟶ Y) [UniversalHomeomorphism f] {n : ℕ} {d : WithBot ℕ∞}
    (h : IsTorsionVanishingBound X n d) : IsTorsionVanishingBound Y n d := by
  intro G hG p hp
  have hG' : ∀ (T : X.Etale) (x : ((etaleAbelianInverseImage.{u, 0} f).obj G).obj.obj (op T)), n • x = 0 :=
    (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2 (nsmul_id_obj_eq_zero _ ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero G).1 hG))
  have := h _ hG' p hp
  exact (etaleCohomologyRestrictionMap_bijective_of_universalHomeomorphism.{u, 0, u + 1} f G p).1.subsingleton

/-- If `X ⟶ Y` is a universal homeomorphism, then `cd_ℓ X = cd_ℓ Y`. -/
theorem etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism (f : X ⟶ Y) [UniversalHomeomorphism f] {ℓ : ℕ} :
    etaleCohomologicalDimensionAt ℓ X = etaleCohomologicalDimensionAt ℓ Y := by
  have : IsIntegralHom f := ((universalHomeomorphism_iff_integral_universallyInjective_surjective f).1 inferInstance).1
  refine le_antisymm (etaleCohomologicalDimensionAt_le_of_isIntegralHom f) ?_
  exact (etaleCohomologicalDimensionAt_le_iff _).2 fun k ↦
    isTorsionVanishingBound_of_universalHomeomorphism f (isTorsionVanishingBound_etaleCohomologicalDimensionAt k)

end UniversalHomeomorphism

section Henselian

variable (A : Type u) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A]

/-- Let `A` be a noetherian henselian local ring of dimension at most `D ≥ 1`, let `n` be invertible in `A`, and let `P` be a prime of `A`. If `c` is a
vanishing bound for the residue field of `A`, then `c + (2D - 1)` is one for the residue field of `P`. -/
theorem isTorsionVanishingBound_residueField_of_henselian {n : ℕ} (hnA : IsUnit (n : A)) (P : Ideal A) [P.IsPrime] {D : ℕ} (hD : 1 ≤ D)
    (hdim : ringKrullDim A ≤ D) {c : ℕ} (hk : IsTorsionVanishingBound (Spec (.of (ResidueField A))) n c) :
    IsTorsionVanishingBound (Spec (.of P.ResidueField)) n ((c + (2 * D - 1) : ℕ) : WithBot ℕ∞) := by
  intro F hF m hm
  have hm' : c + (2 * D - 1) < m := by exact_mod_cast hm
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hnA
  have hA := isTorsionVanishingBound_spec_of_henselianLocalRing A hn hk
  refine LerayVanishing.subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived
    (Spec.map (CommRingCat.ofHom (algebraMap A P.ResidueField))) F m fun q hq ↦ ?_
  rcases le_or_gt q (2 * D - 1) with hq' | hq'
  · refine hA _ ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2 (nsmul_id_obj_eq_zero _ ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero F).1 hF)))
      (m - q) ?_
    exact_mod_cast (by omega : c < m - q)
  · exact Sheaf.subsingleton_H_of_isZero (isZero_rightDerived_spec_residueField_of_lt A hn (ZariskiRiemann.fractionFieldVanishingBound n) P hD hdim
      hnA F hF hq') _

/-- X.2.3, for one prime: let `A` be a noetherian henselian local ring of dimension at most one, with residue field `k`. Let `ℓ` be invertible in `A`.
Then `cd_ℓ κ(P) ≤ cd_ℓ k + 1` for every prime `P` of `A`. -/
theorem etaleCohomologicalDimensionAt_residueField_le {ℓ : ℕ} (hℓ : IsUnit (ℓ : A)) (P : Ideal A) [P.IsPrime] (hdim : ringKrullDim A ≤ 1) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of P.ResidueField)) ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) + 1 := by
  rcases eq_or_ne (etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A)))) ⊤ with h | h
  · rw [h, top_add]
    exact le_top
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 h
    refine (etaleCohomologicalDimensionAt_le_iff _).2 fun m ↦ ?_
    have hm : IsUnit ((ℓ ^ m : ℕ) : A) := by
      rw [Nat.cast_pow]
      exact hℓ.pow m
    have h₁ := isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ) (X := Spec (.of (ResidueField A))) m
    rw [← hc] at h₁ ⊢
    exact isTorsionVanishingBound_residueField_of_henselian A hm P le_rfl (by exact_mod_cast hdim) h₁

/-- X.2.2, the inequality in case (i): let `R` be a henselian discrete valuation ring with residue field `k` and fraction field `K`. Let `ℓ` be
invertible in `R`. Then `cd_ℓ K ≤ cd_ℓ k + 1`. (SGA has an equality. Our hypothesis is a little weaker: `R` is any noetherian henselian local domain
of dimension at most one.) -/
theorem etaleCohomologicalDimensionAt_fractionField_le [IsDomain A] (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : A)) (hdim : ringKrullDim A ≤ 1) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of K)) ≤ etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) + 1 := by
  let e : (⊥ : Ideal A).ResidueField ≃+* K :=
    IsFractionRing.ringEquivOfRingEquiv (A := A ⧸ (⊥ : Ideal A)) (B := A) (RingEquiv.quotientBot A)
  let i : Spec (.of K) ≅ Spec (.of (⊥ : Ideal A).ResidueField) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  exact (etaleCohomologicalDimensionAt_eq_of_iso i).le.trans (etaleCohomologicalDimensionAt_residueField_le A hℓ ⊥ hdim)

end Henselian

section RationalFunctions

/-- The ring of rational functions `R(A)` on `Spec A`, for `A` noetherian: the product of the local rings of `A` at its minimal primes. -/
abbrev RationalFunctionRing (A : Type u) [CommRing A] : Type u := ∀ p : minimalPrimes A, Localization.AtPrime p.1

variable (A : Type u) [CommRing A]

/-- The local ring of `A` at a minimal prime `p` has the same `cd_ℓ` as its residue field. -/
theorem etaleCohomologicalDimensionAt_localization_minimalPrime (p : minimalPrimes A) (ℓ : ℕ) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of (Localization.AtPrime p.1))) = etaleCohomologicalDimensionAt ℓ (Spec (.of p.1.ResidueField)) := by
  let f : Spec (.of p.1.ResidueField) ⟶ Spec (.of (Localization.AtPrime p.1)) :=
    Spec.map (CommRingCat.ofHom (residue (Localization.AtPrime p.1)))
  have hf : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hs : Surjective f := by
    refine ⟨fun x ↦ ?_⟩
    have hx (q : Ideal (Localization.AtPrime p.1)) [q.IsPrime] : q = maximalIdeal (Localization.AtPrime p.1) := by
      refine le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top') ?_
      have h₁ : q.comap (algebraMap A (Localization.AtPrime p.1)) ≤ p.1 :=
        (Ideal.comap_mono (le_maximalIdeal Ideal.IsPrime.ne_top')).trans
          (Localization.AtPrime.under_maximalIdeal (I := p.1)).le
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      exact p.2.2 ⟨Ideal.IsPrime.comap _, bot_le⟩ h₁
    refine ⟨closedPoint p.1.ResidueField, PrimeSpectrum.ext ?_⟩
    have hp : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x
    refine Eq.trans ?_ (hx x.asIdeal).symm
    change Ideal.comap (residue (Localization.AtPrime p.1)) (maximalIdeal p.1.ResidueField) = _
    rw [maximalIdeal_eq_bot]
    exact ker_residue
  have : UniversalHomeomorphism f := (universalHomeomorphism_iff_integral_universallyInjective_surjective f).2 ⟨inferInstance, inferInstance, hs⟩
  exact (etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism f).symm

/-- `cd_ℓ R(A)` is at most any common bound for the residue fields of the minimal primes of `A`. -/
theorem etaleCohomologicalDimensionAt_rationalFunctionRing_le_of_forall [IsNoetherianRing A] {ℓ : ℕ} {d : ℕ∞}
    (h : ∀ p : minimalPrimes A, etaleCohomologicalDimensionAt ℓ (Spec (.of p.1.ResidueField)) ≤ d) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of (RationalFunctionRing A))) ≤ d := by
  have : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  refine (etaleCohomologicalDimensionAt_le_iff _).2 fun m ↦ isTorsionVanishingBound_spec_pi _ fun p ↦ ?_
  exact (etaleCohomologicalDimensionAt_le_iff _).1 ((etaleCohomologicalDimensionAt_localization_minimalPrime A p ℓ).le.trans (h p)) m

/-- X.2.3, the inequality: let `A` be a noetherian henselian local ring of dimension at most one, with residue field `k`. Let `ℓ` be invertible in `A`.
Then `cd_ℓ R(A) ≤ cd_ℓ k + 1`. (SGA also says when this is an equality.) -/
theorem etaleCohomologicalDimensionAt_rationalFunctionRing_le [HenselianLocalRing A] [IsNoetherianRing A] {ℓ : ℕ} (hℓ : IsUnit (ℓ : A))
    (hdim : ringKrullDim A ≤ 1) : etaleCohomologicalDimensionAt ℓ (Spec (.of (RationalFunctionRing A))) ≤
      etaleCohomologicalDimensionAt ℓ (Spec (.of (ResidueField A))) + 1 :=
  etaleCohomologicalDimensionAt_rationalFunctionRing_le_of_forall A fun p ↦ etaleCohomologicalDimensionAt_residueField_le A hℓ p.1 hdim

end RationalFunctions

end SGA.SGA4.ExposeX
