/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Factorial
import SGA.SGA2.ExposeXI.ParafactorialDepth
import StacksFrontier.AlgebraicGeometry.CodimensionOneDivisor.Basic
import StacksFrontier.RingTheory.LocalCompleteIntersection.Localization

/-!
# SGA 2, Exposé XI, 3.9, 3.10 and 3.14: factorial local rings and Samuel's conjecture

`SGA.SGA2.ExposeXI.Factorial` states XI.3.9, XI.3.10 and XI.3.14 and proves the implications
"factorial ⇒ …". This file proves the converses.

* `uniqueFactorizationMonoid_of_puncturedSpectrum`, `factorialPuncturedStatement`: XI.3.9. For
  `dim A ≥ 2`, `Cl(Spec A) ≅ Cl(U) ≅ Pic(U) = 0` (XI.3.8), and `Cl(Spec A) = 0` makes the normal
  ring `A` factorial ([Stacks, Tag 0BE9]); a normal local ring of dimension `≤ 1` is a field or a
  discrete valuation ring.
* `isDomain_and_isIntegrallyClosed_of_two_le_depth`: a noetherian local ring of dimension and depth
  `≥ 2` whose localizations at the primes `≠ 𝔪` are integrally closed domains is an integrally
  closed domain (Serre's criterion XI.3.11, [Stacks, Tag 031S]).
* `factorialCriterionStatement`: XI.3.10.
* `samuelStatement`: XI.3.14 for complete intersections in the sense of [Stacks, Tag 09Q3] (a
  localization of one is one, [Stacks, Tag 09Q4]).
* `isCompleteIntersectionRing_of_regularSequence`: SGA's complete intersections (a regular local
  ring modulo a regular sequence) are complete intersections in that sense
  ([Stacks, Tag 09Q1]), whence `isParafactorial_of_regularSequence` (XI.3.13 (ii)) and
  `factorial_of_regularSequence` (XI.3.14) for them.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeXI

attribute [local instance] schemePicardGroupAddCommGroup

/-! ### XI.3.9 -/

/-- In an integrally closed noetherian local domain `B`: `B` is regular if `dim B ≤ 1`, and
`depth B ≥ min(2, dim B)` (XI.3.11 at the maximal ideal). -/
theorem isRegularLocalRing_and_min_two_le_depth (B : Type u) [CommRing B] [IsDomain B]
    [IsLocalRing B] [IsNoetherianRing B] [IsIntegrallyClosed B] :
    (ringKrullDim B ≤ 1 → IsRegularLocalRing B) ∧
      min 2 (ringKrullDim B) ≤ (Module.depth B (maximalIdeal B) B : WithBot ℕ∞) := by
  let e := ringEquivLocalizationMaximalIdeal B
  have h := (isDomain_and_isIntegrallyClosed_atPrime_iff (R := B)).1 fun p _ ↦
    ⟨inferInstance, isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
      p.primeCompl_le_nonZeroDivisors⟩
  refine ⟨fun hdim ↦ ?_, ?_⟩
  · have := h.1 (maximalIdeal B) (by
      rw [← maximalIdeal_height_eq_ringKrullDim] at hdim
      exact_mod_cast hdim)
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · have := h.2 (maximalIdeal B)
    rwa [← ringKrullDim_eq_of_ringEquiv e, ← Module.depth_self_eq_of_ringEquiv e] at this

section Punctured

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]

/-- A noetherian normal local domain of dimension `≤ 1` (a field or a discrete valuation ring) is
factorial. -/
theorem uniqueFactorizationMonoid_of_ringKrullDim_le_one [IsIntegrallyClosed A]
    (hdim : ringKrullDim A ≤ 1) : UniqueFactorizationMonoid A :=
  have := (isRegularLocalRing_and_min_two_le_depth A).1 hdim
  uniqueFactorizationMonoid_of_isRegularLocalRing A

/-- XI.3.9, "⇐", in dimension `≥ 2`: a noetherian normal local domain `A` whose punctured spectrum
`U` has factorial local rings and `Pic(U) = 0` is factorial:
`Cl(Spec A) ≅ Cl(U) ≅ Pic(U) = 0` ([Stacks, Tag 0BE9]). -/
theorem uniqueFactorizationMonoid_of_puncturedSpectrum [IsIntegrallyClosed A]
    (hdim : 2 ≤ ringKrullDim A)
    (hpic : Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup)
    (hfac : ∀ (p : Ideal A) [p.IsPrime], p ≠ maximalIdeal A →
      UniqueFactorizationMonoid (Localization.AtPrime p)) : UniqueFactorizationMonoid A := by
  let X : Scheme.{u} := Spec (.of A)
  let U : X.Opens := Stacks.puncturedSpectrum A
  have hmem : ∀ x : X, x ∈ U ↔ x ≠ closedPoint A := fun x ↦ Iff.rfl
  have : IsIntegral X := inferInstance
  have : IsNormal X := isNormal_spec_of_isIntegrallyClosed A
  have hdim' : (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton
      (closedPoint A : X)) := by
    have h := open Stacks.AlgebraicGeometry.CodimensionOneDivisor in
      ringKrullDim_stalk_eq_codimension_closureSingleton (X := X) (closedPoint A)
    rw [ringKrullDim_eq_of_ringEquiv
      (stalkClosedPointIso (CommRingCat.of A)).commRingCatIsoToRingEquiv] at h
    have h2 := hdim.trans_eq h
    exact WithBot.coe_le_coe.1 h2
  have hU : ∀ x : X, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
    intro x hx
    rw [hmem, not_not] at hx
    rwa [hx]
  have hne : Nonempty U := by
    refine ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A), fun h ↦ ?_⟩⟩
    have h0 : maximalIdeal A = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
    have hf : IsField A := IsLocalRing.isField_iff_maximalIdeal_eq.2 h0
    have := ringKrullDim_eq_zero_of_isField hf
    rw [this] at hdim
    exact absurd hdim (by norm_num)
  have hstalk : ∀ x : X, x ∈ U → UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    intro x hx
    have hp : (PrimeSpectrum.asIdeal x).IsPrime := PrimeSpectrum.isPrime x
    have := hfac (PrimeSpectrum.asIdeal x) fun h ↦ hx (PrimeSpectrum.ext h)
    exact (Spec.stalkIso (CommRingCat.of A) x).symm.commRingCatIsoToRingEquiv.toMulEquiv
      |>.uniqueFactorizationMonoid inferInstance
  have hbij := bijective_picardToWeilDivisorClassGroup_of_codim_two U hstalk
  have hClU : Subsingleton (weilDivisorClassGroup U.toScheme) := by
    have : Subsingleton (Stacks.SheafOfModules.PicardGroup U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property) := hpic
    exact hbij.2.subsingleton
  have hCl : Subsingleton (weilDivisorClassGroup X) :=
    (weilDivisorClassEquivOfCodimTwo U hU).toEquiv.subsingleton
  have hsurj : Function.Surjective (picardToWeilDivisorClassGroup X) :=
    fun c ↦ ⟨0, Subsingleton.elim _ _⟩
  have := uniqueFactorizationMonoid_stalk_of_surjective_picardToWeilDivisorClassGroup hsurj
    (closedPoint A : X)
  exact (stalkClosedPointIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.toMulEquiv
    |>.uniqueFactorizationMonoid this

end Punctured

/-- **SGA 2 XI.3.9**: a noetherian normal local domain `A` is factorial if and only if the
punctured spectrum `U` has trivial Picard group and `A_𝔭` is factorial for every prime `𝔭 ≠ 𝔪`.
As stated in SGA. -/
theorem factorialPuncturedStatement : FactorialPuncturedStatement.{u} := by
  intro A _ _ _ _ _
  refine ⟨fun _ ↦ ⟨Stacks.PicardUFD.subsingleton_picardGroup_open_spectrum A _,
    fun p _ _ ↦ inferInstance⟩, fun ⟨hpic, hfac⟩ ↦ ?_⟩
  by_cases h1 : ringKrullDim A ≤ 1
  · exact uniqueFactorizationMonoid_of_ringKrullDim_le_one A h1
  · refine uniqueFactorizationMonoid_of_puncturedSpectrum A ?_ hpic hfac
    rw [← maximalIdeal_height_eq_ringKrullDim] at h1 ⊢
    have h' : (1 : ℕ∞) < (maximalIdeal A).height := by
      by_contra hc
      exact h1 (WithBot.coe_le_coe.2 (not_lt.1 hc))
    exact WithBot.coe_le_coe.2 (Order.add_one_le_of_lt h' : (2 : ℕ∞) ≤ _)

/-! ### XI.3.10 -/

section Criterion

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- The step "`A` is normal" of XI.3.10, (ii) ⇒ (i): a noetherian local ring `A` with
`dim A ≥ 2` and `depth A ≥ 2` whose localizations at the primes `𝔭 ≠ 𝔪` are integrally closed
domains is an integrally closed domain (Serre's criterion XI.3.11). -/
theorem isDomain_and_isIntegrallyClosed_of_two_le_depth (hdim : 2 ≤ ringKrullDim A)
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A)
    (hloc : ∀ (p : Ideal A) [p.IsPrime], p ≠ maximalIdeal A →
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    IsDomain A ∧ IsIntegrallyClosed A := by
  let e := ringEquivLocalizationMaximalIdeal A
  have h := (isDomain_and_isIntegrallyClosed_atPrime_iff (R := A)).2 ⟨fun p _ hp ↦ ?_,
    fun p _ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h (maximalIdeal A)
    exact ⟨MulEquiv.isDomain _ e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩
  · have hpm : p ≠ maximalIdeal A := by
      rintro rfl
      rw [← maximalIdeal_height_eq_ringKrullDim] at hdim
      have h2 : (2 : ℕ∞) ≤ (maximalIdeal A).height := WithBot.coe_le_coe.1 hdim
      exact absurd (h2.trans hp) (by norm_num)
    obtain ⟨h1, h2⟩ := hloc p hpm
    refine (isRegularLocalRing_and_min_two_le_depth (Localization.AtPrime p)).1 ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact_mod_cast hp
  · by_cases hpm : p = maximalIdeal A
    · subst hpm
      rw [← Module.depth_self_eq_of_ringEquiv e]
      exact (min_le_left _ _).trans (WithBot.coe_le_coe.2 hdepth)
    · obtain ⟨h1, h2⟩ := hloc p hpm
      exact (isRegularLocalRing_and_min_two_le_depth (Localization.AtPrime p)).2

end Criterion

/-- **SGA 2 XI.3.10**: a noetherian local ring `A` of dimension `≥ 2` is factorial if and only if
(a) `A_𝔭` is factorial for every prime `𝔭 ≠ 𝔪` and (b) `A` is parafactorial. As stated in SGA. -/
theorem factorialCriterionStatement : FactorialCriterionStatement.{u} := by
  intro A _ _ _ hdim
  refine ⟨fun ⟨_, _⟩ ↦ ⟨fun p _ _ ↦ ⟨inferInstance, inferInstance⟩,
    isParafactorial_of_uniqueFactorizationMonoid A hdim⟩, fun ⟨hloc, hpara⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := isDomain_and_isIntegrallyClosed_of_two_le_depth A hdim hpara.two_le_depth
    fun p _ hp ↦ by
      obtain ⟨h1, h2⟩ := hloc p hp
      exact ⟨h1, inferInstance⟩
  exact ⟨h1, (factorialPuncturedStatement A).2 ⟨hpara.subsingleton_picardGroup,
    fun p _ hp ↦ (hloc p hp).2⟩⟩

/-! ### XI.3.14 -/

/-- **SGA 2 XI.3.14, Samuel's conjecture**: a noetherian local ring `A` which is a complete
intersection and is factorial in codimension `≤ 3` (`A_𝔭` factorial whenever `dim A_𝔭 ≤ 3`) is
factorial. "Complete intersection" is the Stacks Project's notion (Tag 09Q3), which contains SGA's
(`factorial_of_regularSequence`). SGA's "factorial in codimension `≥ 3` (i.e.
`dim A_𝔭 ≤ 3` implies …)" is a slip for `≤ 3`. -/
theorem samuelStatement : SamuelStatement.{u} :=
  samuelStatement_of_factorialCriterion factorialCriterionStatement fun A _ _ _ hA p _ ↦
    LocalCompleteIntersection.isCompleteIntersectionRing_localizationAtPrime A p hA

/-- SGA's complete intersections are complete intersections in the sense of [Stacks, Tag 09Q3]: let
`R` be a regular local ring, `f : R → A` a surjection onto a noetherian local ring whose kernel is
generated by an `R`-regular sequence; then `A` is a complete intersection ([Stacks, Tag 09Q1]). -/
theorem isCompleteIntersectionRing_of_regularSequence {R A : Type u} [CommRing R]
    [IsRegularLocalRing R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (f : R →+* A)
    (hf : Function.Surjective f) (rs : List R) (hrs : RingTheory.Sequence.IsRegular R rs)
    (hker : Ideal.ofList rs = RingHom.ker f) :
    LocalCompleteIntersection.IsCompleteIntersectionRing A := by
  have : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp ‹_›
  have hle : RingHom.ker f ≤ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top f)
  have : IsLocalization.AtPrime R (maximalIdeal R) :=
    IsLocalization.of_le_isUnit fun _ hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx
  exact (((LocalCompleteIntersection.quotient_regular_ring_tfae (maximalIdeal R) (RingHom.ker f)
    hle R A f hf (by simp)).out 2 1 rfl rfl).mp ⟨rs, hrs, by simpa using hker⟩).2

/-- **SGA 2 XI.3.13 (ii)** for SGA's complete intersections: let `R` be a regular local ring,
`f : R → A` a surjection onto a noetherian local ring of dimension `≥ 4` whose kernel is generated
by an `R`-regular sequence; then `A` is parafactorial. As stated in SGA. -/
theorem isParafactorial_of_regularSequence {R A : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (f : R →+* A)
    (hf : Function.Surjective f) (rs : List R) (hrs : RingTheory.Sequence.IsRegular R rs)
    (hker : Ideal.ofList rs = RingHom.ker f) (hdim : 4 ≤ ringKrullDim A) : IsParafactorial A :=
  isParafactorial_of_isCompleteIntersectionRing A
    (isCompleteIntersectionRing_of_regularSequence f hf rs hrs hker) hdim

/-- **SGA 2 XI.3.14 (Samuel's conjecture)** for SGA's complete intersections: let `R` be a regular
local ring and `f : R → A` a surjection onto a noetherian local ring whose kernel is generated by
an `R`-regular sequence. If `A_𝔭` is factorial for every prime `𝔭` with `dim A_𝔭 ≤ 3`, then `A` is
factorial. As stated in SGA, with its slip "codimension `≥ 3`" read as `≤ 3`. -/
theorem factorial_of_regularSequence {R A : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (f : R →+* A)
    (hf : Function.Surjective f) (rs : List R) (hrs : RingTheory.Sequence.IsRegular R rs)
    (hker : Ideal.ofList rs = RingHom.ker f)
    (hfac : ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (Localization.AtPrime p) ≤ 3 →
      IsDomain (Localization.AtPrime p) ∧ UniqueFactorizationMonoid (Localization.AtPrime p)) :
    IsDomain A ∧ UniqueFactorizationMonoid A :=
  samuelStatement A (isCompleteIntersectionRing_of_regularSequence f hf rs hrs hker) hfac

end SGA.SGA2.ExposeXI
