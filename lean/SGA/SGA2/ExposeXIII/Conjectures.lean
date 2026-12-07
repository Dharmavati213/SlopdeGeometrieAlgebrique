/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.PuncturedSpectrum
import SGA.SGA1.ExposeIX.DescentFiniteGeneration
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# SGA 2, XIII.2.5, XIII.2.6 and XIII.3.1: three conjectures

They are recorded as statements. Let `A` be a complete noetherian local ring, `X = Spec A` and
`X' = X ∖ {𝔪}`.

* `LocalBertiniNormalStatement` (XIII.2.5): if `A` is normal, some `f ≠ 0` in `𝔪` makes
  `X' ∩ V(f)` normal. The case of dimension 1 is `localBertiniNormal_of_isDiscreteValuationRing`:
  there `X' ∩ V(f)` is empty.
* `LocalBertiniRegularStatement` (XIII.2.6): if an open `U` of `X` is regular and `F` is a finite
  subset of `X'`, some `f ∈ 𝔪` makes `V(f) ∩ U` regular and vanishes nowhere on `F`.
* `PuncturedSpectrumFiniteGenerationStatement` (XIII.3.1 (i)): if the residue field is algebraically
  closed, the components of `X` have dimension `≥ 2` and `X'` is connected, then `π₁(X')` is
  topologically finitely generated.

None of them is proved here in general.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXIII

open SGA.SGA1.ExposeV

/-- XIII.2.5 for one ring and one element: `f ≠ 0` is in the maximal ideal and the local rings of
`V(f)` at the points other than the closed point are normal domains. -/
def IsNormalSection (A : Type u) [CommRing A] [IsLocalRing A] (f : A) : Prop :=
  f ≠ 0 ∧ f ∈ maximalIdeal A ∧ ∀ (p : Ideal A) [p.IsPrime], p ≠ maximalIdeal A → f ∈ p →
    IsDomain (Localization.AtPrime p ⧸ Ideal.span {algebraMap A (Localization.AtPrime p) f}) ∧
      IsIntegrallyClosed
        (Localization.AtPrime p ⧸ Ideal.span {algebraMap A (Localization.AtPrime p) f})

/-- SGA 2 XIII.2.5 (conjecture, statement only): a complete normal noetherian local ring `A` has an
`f ≠ 0` in its maximal ideal such that `Spec (A/f)` without its closed point is normal.

Compared with SGA: "`A` is not a field" is added, as a field has no such `f`. -/
def LocalBertiniNormalStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A], ¬ IsField A → ∃ f : A, IsNormalSection A f

/-- SGA 2 XIII.2.6 (conjecture, statement only): let `A` be a complete noetherian local ring, `U` an
open subset of `Spec A` whose local rings are regular, and `F` a finite set of points other than the
closed point. There is an `f` in the maximal ideal such that `V(f) ∩ U` is regular and
`V(f) ∩ F = ∅`. -/
def LocalBertiniRegularStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (U : TopologicalSpace.Opens (PrimeSpectrum A))
    (F : Finset (PrimeSpectrum A)), closedPoint A ∉ F →
    (∀ p ∈ U, IsRegularLocalRing (Localization.AtPrime p.asIdeal)) →
      ∃ f ∈ maximalIdeal A, (∀ p ∈ F, f ∉ p.asIdeal) ∧
        ∀ p ∈ U, f ∈ p.asIdeal → IsRegularLocalRing (Localization.AtPrime p.asIdeal ⧸
          Ideal.span {algebraMap A (Localization.AtPrime p.asIdeal) f})

/-- SGA 2 XIII.3.1 (i) (conjecture, statement only): let `A` be a complete noetherian local ring
with algebraically closed residue field, whose spectrum `X` has irreducible components of dimension `≥ 2`
only and `X' = X ∖ {𝔪}` connected. Then `π₁(X')` is topologically finitely generated, for every
geometric base point. -/
def PuncturedSpectrumFiniteGenerationStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    (∀ q ∈ minimalPrimes A, 2 ≤ ringKrullDim (A ⧸ q)) →
    ConnectedSpace (puncturedSpectrum (.of A)).toScheme →
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
      (x : Spec (.of Ω) ⟶ (puncturedSpectrum (.of A)).toScheme),
      SGA.SGA1.ExposeXIII.IsTopologicallyFG (etaleFundamentalGroup Ω x)

/-- XIII.2.5 in dimension 1: in a discrete valuation ring every uniformizer is such an `f`, because
`V(f)` is the closed point. -/
theorem localBertiniNormal_of_isDiscreteValuationRing (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] : ∃ f : A, IsNormalSection A f := by
  obtain ⟨f, hf⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hm : maximalIdeal A = Ideal.span {f} := hf.maximalIdeal_eq
  refine ⟨f, hf.ne_zero, hm ▸ Ideal.mem_span_singleton_self f, fun p _ hp hfp => ?_⟩
  refine absurd (le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top') ?_) hp
  rw [hm]
  exact (Ideal.span_singleton_le_iff_mem p).mpr hfp

end SGA.SGA2.ExposeXIII
