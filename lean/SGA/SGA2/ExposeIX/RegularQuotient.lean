/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import StacksFrontier.RingTheory.RegularRing.Defs
import StacksFrontier.AlgebraicGeometry.Algebraization.PuncturedSpectrumPicardInjectivitySGA2
import StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.DepthDimensionCriterionPoints

/-!
# SGA 2, Exposé IX: the hypotheses of IX.1.4–IX.2.3

The local statements of SGA 2 IX (1.4, 1.5, 2.2, 2.3) work on `X = Spec A ∖ T` for a noetherian
ring `A` which is a quotient of a regular ring, and state their depth conditions on the set
`T' = {x | codim({x}‾ ∩ T, {x}‾) = 1}` (IX (1.33)). This file translates them into the
vocabulary of SGA 2 VIII (`TopologicalSpace.codimInClosure`) and of the Stacks Project:

* `isLocallyImmersibleInRegular_spec`: `Spec A` is locally immersible in a regular scheme when
  `A` is a quotient of a regular ring, so the finiteness theorem VIII.2.3 applies to it;
* `exists_isDualizingComplex_of_surjective`: a noetherian local ring which is a quotient of a
  regular ring has a dualizing complex ([Stacks, Tag 0FIX] (1)), the hypothesis the Stacks
  Project uses in place of SGA's;
* `codimInClosure_eq_ringKrullDim`: for `A` local and `T = {𝔪}`, `c(x) = dim A/𝔭_x`, so that
  `T' = {x | dim A/𝔭_x = 1}` as SGA says after IX.1.5 and IX.2.3.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)

namespace SGA.SGA2.ExposeIX

/-- If `A` is a quotient of a regular ring `R`, then `Spec A` is locally immersible in a regular
scheme (SGA 2 VIII.2.1): `Spec A ⟶ Spec R` is a closed immersion and the local rings of
`Spec R` are the localizations of `R`, which are regular. -/
theorem isLocallyImmersibleInRegular_spec {A R : Type u} [CommRing A] [CommRing R]
    [IsRegularRing R] (π : R →+* A) (hπ : Function.Surjective π) :
    (Spec (.of A)).IsLocallyImmersibleInRegular := by
  intro x
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  refine ⟨⊤, trivial, Spec (.of R), inferInstance,
    (⊤ : (Spec (.of A)).Opens).ι ≫ Spec.map (CommRingCat.ofHom π), inferInstance, fun y ↦ ?_⟩
  let q : PrimeSpectrum R := y
  exact IsRegularRing.isRegularLocalRing_of_isLocalization q.asIdeal
    ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk q)

/-- A noetherian local ring which is a quotient of a regular ring has a dualizing complex
([Stacks, Tag 0FIX] (1)). -/
theorem exists_isDualizingComplex_of_surjective {A R : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing R] [IsRegularRing R] (π : R →+* A)
    (hπ : Function.Surjective π) :
    ∃ K : DerivedCategory (ModuleCat.{u} A), Dualizing.IsDualizingComplex K :=
  Stacks.Algebraization.hasDualizingComplexOfRegularQuotient A R π hπ

section Local

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- For a prime `𝔭` of a local ring `A`, the height of `𝔪/𝔭` in `A/𝔭` is `dim A/𝔭`. -/
theorem height_map_maximalIdeal_eq_ringKrullDim (p : Ideal A) [p.IsPrime] :
    (((maximalIdeal A).map (Ideal.Quotient.mk p)).height : WithBot ℕ∞) = ringKrullDim (A ⧸ p) := by
  have hpne : p ≠ ⊤ := Ideal.IsPrime.ne_top ‹_›
  have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hpne
  have : IsLocalRing (A ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hmaxmap : ((maximalIdeal A).map (Ideal.Quotient.mk p)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact le_maximalIdeal hpne)
  rw [IsLocalRing.eq_maximalIdeal hmaxmap, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

/-- The closed point of `Spec A`, as a point of the scheme. -/
private noncomputable abbrev closedPt : Spec (.of A) := closedPoint A

/-- The closed point of `Spec A` is in the closure of every point. -/
private lemma closedPt_mem_closure (x : Spec (.of A)) :
    closedPt A ∈ closure ({x} : Set (Spec (.of A))) :=
  specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes x (closedPoint A)).mp
    (IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime x).ne_top))

/-- For `A` local and `T = {𝔪}`, the codimension `c(x) = codim({x}‾ ∩ T, {x}‾)` of SGA 2 VIII
(2.1) and IX (1.33) is `dim A/𝔭_x`. -/
theorem codimInClosure_eq_ringKrullDim {T : Set (Spec (.of A))}
    (hT : ∀ z, z ∈ T ↔ (z : PrimeSpectrum A).asIdeal = maximalIdeal A) (x : Spec (.of A)) :
    (codimInClosure T x : WithBot ℕ∞) = ringKrullDim (A ⧸ (x : PrimeSpectrum A).asIdeal) := by
  obtain ⟨z, hz, hzx, heq⟩ := exists_codimInClosure_eq (Y := T)
    ⟨closedPt A, (hT _).2 rfl, closedPt_mem_closure A x⟩
  obtain rfl : z = closedPt A := PrimeSpectrum.ext ((hT z).1 hz)
  rw [← heq, Stacks.LocalCohomologySequence.topCodim_closureSingleton_eq_height_of_coe_eq x
    (closedPt A) x (closedPoint A) rfl rfl
    (IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime x).ne_top)]
  exact @height_map_maximalIdeal_eq_ringKrullDim A _ _ _ (PrimeSpectrum.isPrime x)

/-- The complement of the open `U = Spec A ∖ V(𝔪)` of an algebraization situation with `𝔞 = 𝔪`
is the closed point. -/
theorem mem_compl_U_iff (S : Stacks.Algebraization.AlgebraizationSituation.{u}) [IsLocalRing S.A]
    (ha : S.a = maximalIdeal S.A) (z : S.X) :
    z ∈ (S.U : Set S.X)ᶜ ↔ (z : PrimeSpectrum S.A).asIdeal = maximalIdeal S.A := by
  change ¬¬ ((S.a : Set S.A) ⊆ (z : PrimeSpectrum S.A).asIdeal) ↔ _
  rw [not_not, SetLike.coe_subset_coe, ha]
  exact ⟨fun h ↦
    (le_antisymm h (IsLocalRing.le_maximalIdeal (PrimeSpectrum.isPrime z).ne_top)).symm,
    fun h ↦ h.symm.le⟩

end Local

end SGA.SGA2.ExposeIX
