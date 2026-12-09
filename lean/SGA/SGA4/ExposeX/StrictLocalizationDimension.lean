/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.StrictlyLocalLowerBound
import SGA.SGA4.ExposeX.StrictLocalizationOverField

/-!
# SGA 4 X 3.1–3.2: `cd_ℓ R(A) = dim A` for strict localizations over a field

* `le_etaleCohomologicalDimensionAt_rationalFunctionRing`: for a strictly henselian noetherian local
  ring `A` and a prime `ℓ` invertible in `A`, `cd_ℓ R(A) ≥ dim A` (the inequality `≥` of X (3.1),
  from X 2.5).
* `etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_eq`: X 3.2 over a field. Let
  `X` be locally of finite type over a field `k`, `ℓ` a prime with `ℓ ≠ char k`, and `A` the strict
  localization of `X` at a geometric point. Then `cd_ℓ R(A) = dim A`. The inequality `≤` is
  `etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_le`.

`R(A)` is `RationalFunctionRing A`, the product of the local rings of `A` at its minimal primes.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology IsLocalRing

namespace SGA.SGA4.ExposeX

/-- **SGA 4 X (3.1), the inequality `≥`** (from X 2.5). Let `A` be a strictly henselian noetherian
local ring and `ℓ` a prime invertible in `A`. Then `cd_ℓ R(A) ≥ dim A`. -/
theorem le_etaleCohomologicalDimensionAt_rationalFunctionRing (A : Type u) [CommRing A]
    [IsNoetherianRing A] [StrictlyHenselianLocalRing A] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : IsUnit (ℓ : A)) :
    ringKrullDim A ≤
      (etaleCohomologicalDimensionAt ℓ (Spec (.of (RationalFunctionRing A))) : WithBot ℕ∞) := by
  obtain ⟨P, _, hPmin, hle⟩ := exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt A hℓ hℓA
  refine hle.trans (WithBot.coe_le_coe.2 ?_)
  refine (etaleCohomologicalDimensionAt_localization_minimalPrime A ⟨P, hPmin⟩ ℓ).symm.le.trans ?_
  -- `Spec A_P` is a closed subscheme of `Spec R(A)`
  let π : RationalFunctionRing A →+* Localization.AtPrime P :=
    Pi.evalRingHom (fun p : minimalPrimes A ↦ Localization.AtPrime p.1) ⟨P, hPmin⟩
  have hπ : Function.Surjective π := fun y ↦
    ⟨fun p ↦ if h : p = ⟨P, hPmin⟩ then h ▸ y else 0, by simp [π]⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) :=
    IsClosedImmersion.spec_of_surjective _ hπ
  exact etaleCohomologicalDimensionAt_le_of_isIntegralHom (Spec.map (CommRingCat.ofHom π))

variable (B : BigEtaleSite.{u}) {X : Scheme.{u}} (hS : B.Contains X) (s : GeometricPoint X)

/-- **SGA 4 X 3.2 over a field.** Let `X` be locally of finite type over a field `k`, `ℓ` a prime
with `ℓ ≠ char k`, and `A` the strict localization of `X` at a geometric point. Then
`cd_ℓ R(A) = dim A`.

How this differs from SGA: SGA also treats schemes of finite type over a discrete valuation ring. -/
theorem etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_eq (k : Type u) [Field k]
    (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓk : (ℓ : k) ≠ 0) :
    (etaleCohomologicalDimensionAt ℓ
        (Spec (.of (RationalFunctionRing (etaleLocalRing B X hS s)))) : WithBot ℕ∞) =
      ringKrullDim (etaleLocalRing B X hS s) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherianRing (etaleLocalRing B X hS s) := isNoetherianRing_etaleLocalRing_of_stalk B hS s
  refine le_antisymm
    (etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_le B hS s k g hℓk) ?_
  refine le_etaleCohomologicalDimensionAt_rationalFunctionRing _ hℓ ?_
  let φ : k →+* etaleLocalRing B X hS s :=
    (algebraMap (X.presheaf.stalk (s.hom (closedPoint s.residueField))) _).comp
      ((X.presheaf.germ ⊤ (s.hom (closedPoint s.residueField)) trivial).hom.comp
        (g.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  simpa using (isUnit_iff_ne_zero.2 hℓk).map φ

end SGA.SGA4.ExposeX
