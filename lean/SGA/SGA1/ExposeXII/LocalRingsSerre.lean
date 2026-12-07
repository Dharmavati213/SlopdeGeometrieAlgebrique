/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.LocalRingsScheme
import StacksFrontier.RingTheory.Serre.FlatAscent
import StacksFrontier.RingTheory.Serre.FaithfullyFlatDescent
import StacksFrontier.RingTheory.Regular.AscentAlongRegularRingHom
import StacksFrontier.RingTheory.FormalFibres.Examples.SerreCondition
import StacksFrontier.RingTheory.GRing.Henselization
import StacksFrontier.RingTheory.GRing.Criteria
import StacksFrontier.RingTheory.Smooth.RegularRing

/-!
# SGA 1, Exposé XII, 2.1 (iii), (v): `(Sₙ)` and `(Rₙ)` for `𝒪_{X, φ(x)}` and `𝒪_{X^an, x}`

SGA's argument for XII.2.1 (ii)–(vii): `𝒪_{X, φ(x)}` is excellent, so it has property `P` iff its
completion has it, and `Ô_{X, φ(x)} ≅ Ô_{X^an, x}`. For `P = (Sₙ)` and `P = (Rₙ)` (properties of
all the localizations of the local ring at its primes):

* `hasPropertyRk_of_isRegularRingHom`, `hasSerreCondition_of_isRegularRingHom`: `(Rₖ)` and
  `(Sₖ)` ascend along a regular homomorphism of noetherian rings (EGA IV 6.4.1, 6.5.3; Stacks,
  Tags 0339, 033A), in particular from an excellent local ring to its completion;
* `IsComparisonHom.hasPropertyRk_iff`, `IsComparisonHom.hasSerreCondition_iff`: for a comparison
  homomorphism `A → A'` of noetherian local rings with `A` excellent;
* XII.2.1 (v), (iii) at a point, for `X = Spec 𝕜[x]/(g)`
  (`AffineAnalytification.hasPropertyRk_stalk_analytification_iff`,
  `AffineAnalytification.hasSerreCondition_stalk_analytification_iff`) and for separated `X`
  (`AnalyticGluing.hasPropertyRk_stalk_analyticSpace_iff`,
  `AnalyticGluing.hasSerreCondition_stalk_analyticSpace_iff`).

`HasPropertyRk` and `HasSerreCondition` are the Stacks Project library's `(Rₖ)` and `(Sₖ)`
(Tag 031P). SGA's global statement "`X` is `(Sₙ)` (resp. `(Rₙ)`) iff `X^an` is" is not
formalized: it needs these properties for analytic spaces and the passage from the closed points
of `X` to all points.
-/

universe u v

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry IsLocalRing

namespace SGA.SGA1.ExposeXII

section RegularRingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsNoetherianRing R]
  [IsNoetherianRing S] (f : R →+* S) (hf : IsRegularRingHom f)

include hf

/-- `(Rₖ)` ascends along a regular homomorphism of noetherian rings (EGA IV 6.5.3 (ii); Stacks,
Tag 033A, whose hypothesis on the fibres holds because they are regular). -/
theorem hasPropertyRk_of_isRegularRingHom {k : ℕ} (hR : HasPropertyRk R k) :
    HasPropertyRk S k := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf.1
  refine property_Rk_of_flat_of_fibre_of_base R S k (fun p _ ↦ ?_) hR
  have : IsNoetherianRing (p.Fiber S) := (hf.2 p).1
  have : IsRegularRing (p.Fiber S) := isRegularRing_of_isGeometricallyRegular (hf.2 p).2
  have hFibreRing : IsRegularRing (fibreRing R S p) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm R p.ResidueField S).toRingEquiv
  exact @Stacks.Smooth.RegularRingAscent.hasPropertyRk_of_isRegularRing (fibreRing R S p) _
    hFibreRing k

/-- `(Sₖ)` ascends along a regular homomorphism of noetherian rings (EGA IV 6.4.1 (ii); Stacks,
Tag 0339, whose hypothesis on the fibres holds because they are regular). -/
theorem hasSerreCondition_of_isRegularRingHom {k : ℕ} (hR : HasSerreCondition R k) :
    HasSerreCondition S k := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf.1
  refine min_le_depth_atPrime_of_flat (R := R) (fun p _ Q _ ↦ ?_) hR
  have : IsRegularRing (p.Fiber S) := isRegularRing_of_isGeometricallyRegular (hf.2 p).2
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularRing.isRegularLocalRing_localization Q
  rw [depth_eq_ringKrullDim_of_isRegularLocalRing]
  exact min_le_right _ _

end RegularRingHom

namespace IsComparisonHom

variable {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
  {a : A →+* A'} [IsLocalHom a] [IsNoetherianRing A] [IsNoetherianRing A']

/-- The composite `A' → Â' ≅ Â` of the completion map of `A'` with the inverse of the isomorphism
of completions induced by a comparison homomorphism `A → A'`. It is faithfully flat. -/
def toCompletion (h : IsComparisonHom a) : A' →+* AdicCompletion (maximalIdeal A) A :=
  h.completionEquiv.symm.toRingHom.comp (algebraMap A' (AdicCompletion (maximalIdeal A') A'))

lemma faithfullyFlat_toCompletion (h : IsComparisonHom a) : h.toCompletion.FaithfullyFlat := by
  have : Module.FaithfullyFlat A' (AdicCompletion (maximalIdeal A') A') :=
    AdicCompletion.faithfullyFlat_of_le_ringJacobson _
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    ((RingHom.faithfullyFlat_algebraMap_iff).mpr this)
    (.of_bijective h.completionEquiv.symm.bijective)

/-- XII.2.1 (v), algebraic form: for a comparison homomorphism `A → A'` of noetherian local rings
with `A` excellent, `A` satisfies `(Rₖ)` if and only if `A'` does. -/
theorem hasPropertyRk_iff (h : IsComparisonHom a) (hA : IsExcellent A) (k : ℕ) :
    HasPropertyRk A k ↔ HasPropertyRk A' k := by
  constructor
  · intro hR
    have hÂ : HasPropertyRk (AdicCompletion (maximalIdeal A) A) k :=
      hasPropertyRk_of_isRegularRingHom _
        (isRegularRingHom_algebraMap_adicCompletion hA.1.2.1 (maximalIdeal A)) hR
    algebraize [h.toCompletion]
    have : Module.FaithfullyFlat A' (AdicCompletion (maximalIdeal A) A) := by
      rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
      exact h.faithfullyFlat_toCompletion
    exact (isNoetherianRing_and_isRegularLocalRing_atPrime_of_faithfullyFlat (R := A')
      (S := AdicCompletion (maximalIdeal A) A) (k := k) hÂ).2
  · intro hR
    algebraize [a]
    have : Module.FaithfullyFlat A A' := by
      rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
      exact h.faithfullyFlat
    exact (isNoetherianRing_and_isRegularLocalRing_atPrime_of_faithfullyFlat (R := A) (S := A')
      (k := k) hR).2

/-- XII.2.1 (iii), algebraic form: for a comparison homomorphism `A → A'` of noetherian local
rings with `A` excellent, `A` satisfies `(Sₖ)` if and only if `A'` does. -/
theorem hasSerreCondition_iff (h : IsComparisonHom a) (hA : IsExcellent A) (k : ℕ) :
    HasSerreCondition A k ↔ HasSerreCondition A' k := by
  constructor
  · intro hR
    have hÂ : HasSerreCondition (AdicCompletion (maximalIdeal A) A) k :=
      hasSerreCondition_of_isRegularRingHom _
        (isRegularRingHom_algebraMap_adicCompletion hA.1.2.1 (maximalIdeal A)) hR
    algebraize [h.toCompletion]
    have : Module.FaithfullyFlat A' (AdicCompletion (maximalIdeal A) A) := by
      rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
      exact h.faithfullyFlat_toCompletion
    exact (isNoetherianRing_and_min_le_depth_atPrime_of_faithfullyFlat (R := A')
      (S := AdicCompletion (maximalIdeal A) A) (k := k) hÂ).2
  · intro hR
    algebraize [a]
    have : Module.FaithfullyFlat A A' := by
      rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
      exact h.faithfullyFlat
    exact (isNoetherianRing_and_min_le_depth_atPrime_of_faithfullyFlat (R := A) (S := A')
      (k := k) hR).2

end IsComparisonHom

namespace AffineAnalytification

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n k : ℕ}
  (g : Fin k → MvPolynomial (Fin n) 𝕜) (x : (polynomialModel g).zeroSet)

/-- XII.2.1 (v), local form: `𝒪_{X, φ(x)}` satisfies `(R_m)` if and only if `𝒪_{X^an, x}` does.
Here `X = Spec 𝕜[x]/(g)` over a complete nontrivially normed field `𝕜`. -/
theorem hasPropertyRk_stalk_analytification_iff (m : ℕ) :
    HasPropertyRk (algStalk g x) m ↔ HasPropertyRk ((analytification g).presheaf.stalk x) m :=
  (isComparisonHom_stalkComparison g x).hasPropertyRk_iff (isExcellent_algStalk g x) m

/-- XII.2.1 (iii), local form: `𝒪_{X, φ(x)}` satisfies `(S_m)` if and only if `𝒪_{X^an, x}`
does. Here `X = Spec 𝕜[x]/(g)` over a complete nontrivially normed field `𝕜`. -/
theorem hasSerreCondition_stalk_analytification_iff (m : ℕ) :
    HasSerreCondition (algStalk g x) m ↔
      HasSerreCondition ((analytification g).presheaf.stalk x) m :=
  (isComparisonHom_stalkComparison g x).hasSerreCondition_iff (isExcellent_algStalk g x) m

end AffineAnalytification

namespace LocallyRingedSpaceComparison

variable {K : Type u} [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) [LocallyOfFiniteType sX]
  {X' : LocallyRingedSpace.{u}} {φ : X' ⟶ X.toLocallyRingedSpace}

include sX

/-- XII.2.1 (v) at a point: for a comparison morphism `φ : X' → X` to a scheme locally of finite
type over a field, `𝒪_{X, φ(x')}` satisfies `(R_m)` if and only if `𝒪_{X', x'}` does. -/
theorem hasPropertyRk_stalk_iff_of_comparison (hφ : IsComparison φ) (x' : X') (m : ℕ) :
    HasPropertyRk (X.presheaf.stalk (φ.base x')) m ↔ HasPropertyRk (X'.presheaf.stalk x') m :=
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  (hφ.isComparisonHom x').hasPropertyRk_iff (isExcellent_stalk_of_field sX (φ.base x')) m

/-- XII.2.1 (iii) at a point: for a comparison morphism `φ : X' → X` to a scheme locally of finite
type over a field, `𝒪_{X, φ(x')}` satisfies `(S_m)` if and only if `𝒪_{X', x'}` does. -/
theorem hasSerreCondition_stalk_iff_of_comparison (hφ : IsComparison φ) (x' : X') (m : ℕ) :
    HasSerreCondition (X.presheaf.stalk (φ.base x')) m ↔
      HasSerreCondition (X'.presheaf.stalk x') m :=
  have := hφ.isNoetherianRing_stalk x'
  have := hφ.isNoetherianRing_stalk_base x'
  (hφ.isComparisonHom x').hasSerreCondition_iff (isExcellent_stalk_of_field sX (φ.base x')) m

end LocallyRingedSpaceComparison

namespace AnalyticGluing

open LocallyRingedSpaceComparison

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- XII.2.1 (v) at a point: `𝒪_{X, φ(x)}` satisfies `(R_m)` if and only if `𝒪_{X^an, x}`
does. -/
theorem hasPropertyRk_stalk_analyticSpace_iff (x : analyticSpace X) (m : ℕ) :
    HasPropertyRk (X.presheaf.stalk ((toScheme X).base x)) m ↔
      HasPropertyRk ((analyticSpace X).presheaf.stalk x) m :=
  hasPropertyRk_stalk_iff_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme x m

/-- XII.2.1 (iii) at a point: `𝒪_{X, φ(x)}` satisfies `(S_m)` if and only if `𝒪_{X^an, x}`
does. -/
theorem hasSerreCondition_stalk_analyticSpace_iff (x : analyticSpace X) (m : ℕ) :
    HasSerreCondition (X.presheaf.stalk ((toScheme X).base x)) m ↔
      HasSerreCondition ((analyticSpace X).presheaf.stalk x) m :=
  hasSerreCondition_stalk_iff_of_comparison (X ↘ Spec (.of ℂ)) isComparison_toScheme x m

end AnalyticGluing

end SGA.SGA1.ExposeXII
