/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.FibreFractionRing
import SGA.SGA4.ExposeX.BoundByPointFunction
import StacksFrontier.RingTheory.Henselian.StrictHenselization.Quotient
import StacksFrontier.RingTheory.Henselian.StrictHenselization.AtPrime
import StacksFrontier.RingTheory.Henselian.HenselizationMinimalPrimes
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.PuncturedStalkBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.EtaleLocalRingBaseChange

/-!
# SGA 4, Exposé X, 4.1: the scheme `Spec K`

Let `x` be a point of a scheme `X`, let `Y` be the closure of `x`, and let `s` be a geometric point of `X` over a point `y` of `Y`. Write
`𝒪^sh` for the strict localization of `X` at `s`, and `𝔭` for the prime of `𝒪_{X,y}` that belongs to `x`.

In X.4.1 (ii), SGA uses the ring `K` of rational functions of a strict localization `A` of `Y` at `y`. Here `A = 𝒪^sh ⧸ 𝔭 𝒪^sh`
(`StrictLocalizationOfClosure`), and `K` is its total ring of fractions.

* `A` is a strict henselization of `𝒪_{X,y} ⧸ 𝔭` (Stacks 05WS; `strictLocalizationOfClosure_isStrictHenselization`). The ring
  `𝒪_{X,y} ⧸ 𝔭` is the local ring of `Y` at `y`, for the reduced structure on `Y`; Lean does not check this last sentence.
* `A` is reduced (`isReduced_strictLocalizationOfClosure`). So its total ring of fractions is its ring of rational functions.
* `Spec k(x) ×_X Spec 𝒪^sh ≅ Spec K` (`nonempty_iso_spec_fractionRing`). This is the scheme that the files `BoundByPointFunction` and
  `CohomologyBoundByPoints` use in place of `Spec K`. So the two have the same `cd_ℓ`
  (`etaleCohomologicalDimensionAt_strictHenselizationBaseChange`).

The proof: `Spec k(x) ×_X Spec 𝒪^sh` is `Spec (k(x) ⊗ 𝒪^sh)`, since both maps to `X` go through `Spec 𝒪_{X,y}`. Then `k(x) = κ(𝔭)`, and the
fibre `κ(𝔭) ⊗ 𝒪^sh` is the total ring of fractions of `A` (`Ideal.isFractionRing_fiber`): `𝒪^sh` is flat over `𝒪_{X,y}`, and its fibres have
dimension zero (Stacks).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeX

variable {X : Scheme.{u}} (B : BigEtaleSite.{u}) (hX : B.Contains X) {x : X} {s : GeometricPoint X}

/-- The prime ideal of `𝒪_{X,y}` that belongs to a point `x` whose closure contains `y`. -/
noncomputable def closurePrime (h : x ⤳ underlyingPoint s) : Ideal (X.presheaf.stalk (underlyingPoint s)) :=
  (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom

instance (h : x ⤳ underlyingPoint s) : (closurePrime h).IsPrime :=
  Ideal.comap_isPrime _ _

/-- The ring `A = 𝒪^sh ⧸ 𝔭 𝒪^sh`: a strict localization at `s` of the closure of `x`. -/
abbrev StrictLocalizationOfClosure (h : x ⤳ underlyingPoint s) : Type u :=
  ↥(etaleLocalRing B X hX s) ⧸
    (closurePrime h).map (algebraMap (X.presheaf.stalk (underlyingPoint s)) ↥(etaleLocalRing B X hX s))

/-- `A` is a strict henselization of `𝒪_{X,y} ⧸ 𝔭` (Stacks 05WS): it is a henselian local ring, ind-étale over `𝒪_{X,y} ⧸ 𝔭`, its maximal
ideal comes from that of `𝒪_{X,y} ⧸ 𝔭`, and its residue field is a separable closure of the residue field of `𝒪_{X,y} ⧸ 𝔭`. -/
theorem strictLocalizationOfClosure_isStrictHenselization (h : x ⤳ underlyingPoint s) :
    ∃ (_ : IsLocalRing (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h))
      (_ : IsLocalRing (StrictLocalizationOfClosure B hX h))
      (_ : IsLocalHom (algebraMap (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h) (StrictLocalizationOfClosure B hX h))),
      HenselianLocalRing (StrictLocalizationOfClosure B hX h) ∧
      (CommAlgCat.etale.{u} (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h)).ind.{u}
        (CommAlgCat.of (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h) (StrictLocalizationOfClosure B hX h)) ∧
      (maximalIdeal (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h)).map
          (algebraMap (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h) (StrictLocalizationOfClosure B hX h)) =
        maximalIdeal (StrictLocalizationOfClosure B hX h) ∧
      IsSepClosure (ResidueField (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h))
        (ResidueField (StrictLocalizationOfClosure B hX h)) := by
  have := etaleLocalRing_strictHenselian B X hX s
  exact IsLocalRing.strictHenselization_quotient (StacksDraft.indEtale_iff.mp (indEtale_etaleLocalRing B X hX s))
    (map_maximalIdeal_stalk_eq_maximalIdeal_etaleLocalRing B hX s) (closurePrime h) (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top')

/-- `A` is reduced. -/
theorem isReduced_strictLocalizationOfClosure (h : x ⤳ underlyingPoint s) : IsReduced (StrictLocalizationOfClosure B hX h) := by
  have hind := indEtale_etaleLocalRing B X hX s
  have : Module.Flat (X.presheaf.stalk (underlyingPoint s)) (etaleLocalRing B X hX s) := StacksDraft.flat_of_indEtale hind
  have : IsReduced ((closurePrime h).Fiber (etaleLocalRing B X hX s)) :=
    (StacksDraft.fiber_reduced_and_krullDimLE_zero hind (closurePrime h)).1
  exact Ideal.isReduced_quotient_of_isReduced_fiber (closurePrime h)

/-- X.4.1 (ii), the scheme `Spec K`: `Spec k(x) ×_X Spec 𝒪^sh` is isomorphic to the spectrum of the total ring of fractions `K` of
`A = 𝒪^sh ⧸ 𝔭 𝒪^sh`. -/
theorem nonempty_iso_spec_fractionRing (h : x ⤳ underlyingPoint s) :
    Nonempty (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s ≅
      Spec (.of (FractionRing (StrictLocalizationOfClosure B hX h)))) := by
  let R := X.presheaf.stalk (underlyingPoint s)
  let O := ↥(etaleLocalRing B X hX s)
  let p := closurePrime h
  -- the scheme is `Spec (k(x) ⊗ 𝒪^sh)`
  let: Algebra R (X.residueField x) := (X.presheaf.stalkSpecializes h ≫ X.residue x).hom.toAlgebra
  have h1 : X.fromSpecResidueField x =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.residueField x))) ≫ X.fromSpecStalk (underlyingPoint s) := by
    rw [AlgebraicGeometry.Scheme.fromSpecResidueField, ← AlgebraicGeometry.Scheme.SpecMap_stalkSpecializes_fromSpecStalk h,
      ← Category.assoc, ← Spec.map_comp]
    rfl
  have h2 : strictHenselizationToBase B X hX s =
      Spec.map (CommRingCat.ofHom (algebraMap R O)) ≫ X.fromSpecStalk (underlyingPoint s) := rfl
  let i1 := pullback.congrHom h1 h2 ≪≫
    ((pullbackIsPullbackOfCompMono _ _ (X.fromSpecStalk (underlyingPoint s))).conePointUniqueUpToIso (limit.isLimit _)).symm
  let i2 := pullbackSpecIso R (X.residueField x) O
  -- `k(x)` is the residue field of `𝔭`
  let: Algebra R (X.presheaf.stalk x) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have: IsLocalization.AtPrime (X.presheaf.stalk x) p := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  let e₀ := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (X.presheaf.stalk x)
  let ε : p.ResidueField ≃ₐ[R] X.residueField x := AlgEquiv.ofRingEquiv (f := ResidueField.mapEquiv e₀.toRingEquiv) fun r => by
    rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField, ResidueField.algebraMap_eq]
    change ResidueField.map _ (residue _ _) = _
    rw [ResidueField.map_residue]
    change residue _ (e₀ (algebraMap R (Localization.AtPrime p) r)) = _
    rw [AlgEquiv.commutes]
    rfl
  -- the fibre is the total ring of fractions of `A`
  have hind := indEtale_etaleLocalRing B X hX s
  have: Module.Flat R O := StacksDraft.flat_of_indEtale hind
  have: Ring.KrullDimLE 0 (p.Fiber O) := (StacksDraft.fiber_reduced_and_krullDimLE_zero hind p).2
  let:= (Ideal.fiberQuotientHom (S := O) p).toAlgebra
  have:= Ideal.isFractionRing_fiber (S := O) p
  let e : TensorProduct (↑R) (↑(X.residueField x)) O ≃+* FractionRing (StrictLocalizationOfClosure B hX h) :=
    (Algebra.TensorProduct.congr ε.symm AlgEquiv.refl).toRingEquiv.trans
      (IsLocalization.algEquiv (nonZeroDivisors (StrictLocalizationOfClosure B hX h)) (p.Fiber O) _).toRingEquiv
  exact ⟨i1 ≪≫ i2 ≪≫ AlgebraicGeometry.Scheme.Spec.mapIso e.symm.toCommRingCatIso.op⟩

open AlgebraicGeometry.Scheme (etaleCohomologicalDimensionAt)

/-- `Spec k(x) ×_X Spec 𝒪^sh` and `Spec K` have the same `cd_ℓ`, where `K` is the total ring of fractions of `A`. -/
theorem etaleCohomologicalDimensionAt_strictHenselizationBaseChange (h : x ⤳ underlyingPoint s) (ℓ : ℕ) :
    etaleCohomologicalDimensionAt ℓ (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s) =
      etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing (StrictLocalizationOfClosure B hX h)))) :=
  etaleCohomologicalDimensionAt_eq_of_iso (ℓ := ℓ) (nonempty_iso_spec_fractionRing B hX h).some

end SGA.SGA4.ExposeX
