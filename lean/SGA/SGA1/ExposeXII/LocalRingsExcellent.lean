/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.LocalRings
import SGA.SGA1.ExposeXII.MorphismComparison
import StacksFrontier.RingTheory.Excellent.Basic
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Lipman.ExcellentStalks

/-!
# SGA 1, Exposé XII, 2.1 (ii), (vi), (vii): ascent from `𝒪_{X, φ(x)}` to `𝒪_{X^an, x}`

SGA proves XII.2.1 (ii)–(vii) through the isomorphism of completions
`Ô_{X, φ(x)} ≅ Ô_{X^an, x}` and the fact that `𝒪_{X, φ(x)}` is excellent, so that the property
can be read on the completion. `LocalRings.lean` has the directions that need no excellence. With
the Stacks Project library (excellence of algebras essentially of finite type over a field,
Tag 07QW; normality of the completion of an excellent normal local ring, EGA IV 7.8.3 (v); Nagata
rings are analytically unramified, Tag 07NZ; descent of normality from the completion,
Tag 0FIZ) the other directions follow.

* `IsComparisonHom.completionEquiv`: a comparison homomorphism `A → A'` of noetherian local rings
  (flat, `𝔪_A A' = 𝔪_{A'}`, same residue field) induces `Â ≅ Â'`.
* `IsComparisonHom.isReduced_iff`, `IsComparisonHom.isDomain_and_isIntegrallyClosed_iff`,
  `IsComparisonHom.isMaximalCohenMacaulay_iff`: for `A` excellent, `A` is reduced (resp. a
  normal domain) iff `A'` is; `A` is Cohen–Macaulay iff `A'` is (no excellence needed).
* `AffineAnalytification.isExcellent_algStalk`: `𝒪_{X, φ(x)}` is excellent.
* XII.2.1 (vii), (vi), (ii), local forms for `X = Spec 𝕜[x]/(g)`:
  `AffineAnalytification.isReduced_stalk_analytification_iff`,
  `AffineAnalytification.isDomain_and_isIntegrallyClosed_stalk_analytification_iff`,
  `AffineAnalytification.isMaximalCohenMacaulay_stalk_analytification_iff`.

The forms for schemes are in `LocalRingsScheme.lean`.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry IsLocalRing

namespace SGA.SGA1.ExposeXII

namespace IsComparisonHom

variable {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
  {a : A →+* A'} [IsLocalHom a] [IsNoetherianRing A] [IsNoetherianRing A']

/-- I.4.4: the isomorphism of completions `Â ≅ Â'` induced by a comparison homomorphism of
noetherian local rings. -/
def completionEquiv (h : IsComparisonHom a) :
    AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A' :=
  RingEquiv.ofBijective (completionHom a) h.bijective_completionHom

omit [IsNoetherianRing A] [IsNoetherianRing A'] in
/-- Reducedness descends along a comparison homomorphism (it is injective). -/
theorem isReduced_of_isReduced (h : IsComparisonHom a) [IsReduced A'] : IsReduced A := by
  algebraize [a]
  have : Module.FaithfullyFlat A A' := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact h.faithfullyFlat
  exact isReduced_of_injective (algebraMap A A') (FaithfulSMul.algebraMap_injective A A')

/-- XII.2.1 (vii), algebraic form: for a comparison homomorphism `A → A'` of noetherian local
rings with `A` excellent, `A` is reduced if and only if `A'` is. (`A` is a Nagata ring, hence its
completion is reduced, and `A'` embeds in `Â' ≅ Â`.) -/
theorem isReduced_iff (h : IsComparisonHom a) (hA : IsExcellent A) :
    IsReduced A ↔ IsReduced A' := by
  refine ⟨fun hred ↦ ?_, fun _ ↦ h.isReduced_of_isReduced⟩
  have hÂ : IsReduced (AdicCompletion (maximalIdeal A) A) :=
    ((reducedness_and_adicCompletion.{u, 0} A).2.2 (isNagataRing_of_isQuasiExcellent hA.1)).mp
      hred
  have : IsReduced (AdicCompletion (maximalIdeal A') A') :=
    isReduced_of_injective h.completionEquiv.symm.toRingHom h.completionEquiv.symm.injective
  exact (reducedness_and_adicCompletion.{u, 0} A').1 this

omit [IsNoetherianRing A] [IsNoetherianRing A'] in
/-- Normality descends along a comparison homomorphism (faithfully flat descent, Stacks,
Tag 033G). -/
theorem isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed (h : IsComparisonHom a)
    [IsDomain A'] [IsIntegrallyClosed A'] : IsDomain A ∧ IsIntegrallyClosed A := by
  algebraize [a]
  have : Module.FaithfullyFlat A A' := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact h.faithfullyFlat
  have hA : IsNormalRing A := isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat
    (S := A') (IsNormalRing.of_isIntegrallyClosed A')
  exact hA.of_isLocalRing

/-- XII.2.1 (vi), algebraic form: for a comparison homomorphism `A → A'` of noetherian local rings
with `A` excellent, `A` is a normal domain if and only if `A'` is. (The completion of an
excellent normal local ring is normal, and normality descends from `Â' ≅ Â` to `A'`.) -/
theorem isDomain_and_isIntegrallyClosed_iff (h : IsComparisonHom a) (hA : IsExcellent A) :
    IsDomain A ∧ IsIntegrallyClosed A ↔ IsDomain A' ∧ IsIntegrallyClosed A' := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨_, _⟩ ↦ h.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed⟩
  have hÂ : IsNormalRing (AdicCompletion (maximalIdeal A) A) :=
    isNormalRing_adicCompletion_of_isExcellent_of_isNormalRing A hA
      (IsNormalRing.of_isIntegrallyClosed A)
  exact (isNormalRing_of_isNormalRing_adicCompletion A' (hÂ.congr h.completionEquiv)).of_isLocalRing

/-- XII.2.1 (ii), algebraic form: for a comparison homomorphism `A → A'` of noetherian local
rings, `A` is Cohen–Macaulay if and only if `A'` is (both are equivalent to the completion being
Cohen–Macaulay, Stacks, Tag 07NX). -/
theorem isMaximalCohenMacaulay_iff (h : IsComparisonHom a) :
    Module.IsMaximalCohenMacaulay A A ↔ Module.IsMaximalCohenMacaulay A' A' := by
  rw [isMaximalCohenMacaulay_iff_adicCompletion_maximalIdeal (A := A),
    isMaximalCohenMacaulay_iff_adicCompletion_maximalIdeal (A := A')]
  exact Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv h.completionEquiv

end IsComparisonHom

namespace AffineAnalytification

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n k : ℕ}
  (g : Fin k → MvPolynomial (Fin n) 𝕜) (x : (polynomialModel g).zeroSet)

/-- The local ring `𝒪_{X, φ(x)}` of `X = Spec 𝕜[x]/(g)` is excellent (EGA IV 7.8.3 (ii), (iii);
Stacks, Tag 07QW). -/
theorem isExcellent_algStalk : IsExcellent (algStalk g x) := by
  have h𝕜 : IsExcellent 𝕜 := (isExcellent_of_standard_classes_and_finiteType.{0, 0}).1 𝕜
  have hA : IsExcellent (PresentedAlgebra g) :=
    (isExcellent_of_standard_classes_and_finiteType.{0, 0}).2.2.2.2 𝕜 (PresentedAlgebra g) h𝕜
  refine isExcellent_of_essFiniteType (f := algebraMap (PresentedAlgebra g) (algStalk g x)) ?_ hA
  rw [RingHom.essFiniteType_algebraMap]
  exact Algebra.EssFiniteType.of_isLocalization _ (specPt g x).asIdeal.primeCompl

/-- The comparison homomorphism `𝒪_{X, φ(x)} → 𝒪_{X^an, x}` of XII.2.1. -/
theorem isComparisonHom_stalkComparison : IsComparisonHom (stalkComparison g x) :=
  (isComparison_toSpec g).isComparisonHom x

/-- XII.2.1 (vii), local form: `𝒪_{X, φ(x)}` is reduced if and only if `𝒪_{X^an, x}` is. Here
`X = Spec 𝕜[x]/(g)` over a complete nontrivially normed field `𝕜`. -/
theorem isReduced_stalk_analytification_iff :
    IsReduced (algStalk g x) ↔ IsReduced ((analytification g).presheaf.stalk x) :=
  (isComparisonHom_stalkComparison g x).isReduced_iff (isExcellent_algStalk g x)

/-- XII.2.1 (vi), local form: `𝒪_{X, φ(x)}` is a normal domain if and only if `𝒪_{X^an, x}` is.
Here `X = Spec 𝕜[x]/(g)` over a complete nontrivially normed field `𝕜`. -/
theorem isDomain_and_isIntegrallyClosed_stalk_analytification_iff :
    IsDomain (algStalk g x) ∧ IsIntegrallyClosed (algStalk g x) ↔
      IsDomain ((analytification g).presheaf.stalk x) ∧
        IsIntegrallyClosed ((analytification g).presheaf.stalk x) :=
  (isComparisonHom_stalkComparison g x).isDomain_and_isIntegrallyClosed_iff
    (isExcellent_algStalk g x)

/-- XII.2.1 (ii), local form: `𝒪_{X, φ(x)}` is Cohen–Macaulay if and only if `𝒪_{X^an, x}` is.
Here `X = Spec 𝕜[x]/(g)` over a complete nontrivially normed field `𝕜`. -/
theorem isMaximalCohenMacaulay_stalk_analytification_iff :
    Module.IsMaximalCohenMacaulay (algStalk g x) (algStalk g x) ↔
      Module.IsMaximalCohenMacaulay ((analytification g).presheaf.stalk x)
        ((analytification g).presheaf.stalk x) :=
  (isComparisonHom_stalkComparison g x).isMaximalCohenMacaulay_iff

end AffineAnalytification

end SGA.SGA1.ExposeXII
