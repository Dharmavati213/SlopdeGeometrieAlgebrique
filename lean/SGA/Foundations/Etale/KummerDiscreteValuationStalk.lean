/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.KummerSpecAway
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.StrictHenselizationCohomologyIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDiscreteValuation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PuncturedDiscreteValuationSpectrum
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineStalkCount
import StacksFrontier.RingTheory.DiscreteValuationRing.StrictlyHenselianKummerUnits

/-!
# The stalk of `R¹j_*μ_ℓ` at a point whose local ring is a discrete valuation ring

Let `S` be an irreducible scheme, `s` a geometric point of `S` over a point `x` whose local ring is a discrete
valuation ring, and `j : U ⟶ S` a quasi-compact open immersion with `U` nonempty and `x ∉ j(U)`. Let `ℓ > 0` be
invertible at `x` and on `U`. Then the stalk at `s` of `R¹j_*μ_ℓ` has exactly `ℓ` elements
(`AlgebraicGeometry.natCard_stalk_rightDerived_one_rootsOfUnity_of_isDiscreteValuationRing`).

Proof: by Stacks 03Q9 the stalk is `H¹(U ×_S Spec 𝒪^{sh}, μ_ℓ)`. The strict henselization `𝒪^{sh}` is a discrete
valuation ring, and `U ×_S Spec 𝒪^{sh}` is the spectrum of its fraction field `L = 𝒪^{sh}[1/ϖ]`. Units of
`𝒪^{sh}` are `ℓ`-th powers (Hensel), so `H¹(Spec L, μ_ℓ) = L^×/ℓ ≅ ℤ/ℓ` (`sheafHOneRootsOfUnitySpecAwayEquiv`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Stacks.EtaleCohomology IsLocalRing

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

include B hS in
set_option linter.overlappingInstances false in
/-- The stalk of `R¹j_*μ_ℓ` at a geometric point `s` over a point `x ∉ j(U)` whose local ring is a discrete
valuation ring has `ℓ` elements, when `ℓ > 0` is invertible at `x` and on `U`. -/
theorem natCard_stalk_rightDerived_one_rootsOfUnity_of_isDiscreteValuationRing [IrreducibleSpace S]
    [IsNoetherianRing ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))]
    [IsDomain ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))]
    [IsDiscreteValuationRing ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField)))]
    {U : Scheme.{u}} (j : U ⟶ S) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U]
    (hx : s.hom (closedPoint s.residueField) ∉ Set.range j) {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ : IsUnit (ℓ : S.presheaf.stalk (s.hom (closedPoint s.residueField))))
    (hℓU : IsUnit ((ℓ : ℕ) : Γ(U, ⊤))) :
    Nat.card ((smallEtaleStalkAb s.hom).obj (((smallEtalePushforwardAb j).rightDerived 1).obj
      (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} U ℓ))) = ℓ := by
  set R := ↥(etaleLocalRing B S hS s) with hR
  obtain ⟨hdom, hdvr⟩ := isDomain_and_isDiscreteValuationRing_etaleLocalRing B S hS s
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ↥(etaleLocalRing B S hS s)
  have hgen := strictHenselizationToBase_bot_mem B S hS s j.opensRange
    (by obtain ⟨u⟩ := ‹Nonempty U›; exact ⟨j u, u, rfl⟩)
  obtain ⟨e, -⟩ := exists_pullback_iso_spec_away_of_isDiscreteValuationRing
    ↥(etaleLocalRing B S hS s) hϖ j (strictHenselizationToBase B S hS s) hgen
    (by rw [strictHenselizationToBase_closedPoint]; exact hx)
  -- the fraction field `L` of the strict henselization `R`
  have : IsFractionRing R (Localization.Away ϖ) :=
    isFractionRing_localizationAway_of_irreducible R hϖ
  let L := FractionRing R
  let eL : Localization.Away ϖ ≃ₐ[R] L := IsLocalization.algEquiv (nonZeroDivisors R) _ _
  have : IsLocalization.Away ϖ L :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ϖ) eL
  let φ : strictHenselizationBaseChange B hS j s ≅ Spec (.of L) :=
    e ≪≫ Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso eL.symm.toRingEquiv).op
  let p := strictHenselizationBaseChangeToSource B hS j s
  let a' : Spec (.of L) ⟶ U := φ.inv ≫ p
  have hφ : φ.hom ≫ a' = p := φ.hom_inv_id_assoc p
  let F := Stacks.Kummer.rootsOfUnitySheaf.{u, 0} U ℓ
  haveI := isGrothendieckAbelian_sheaf_smallEtale_objectUniverse (Spec (.of L))
  -- Stacks 03Q9, moved to `Spec L`
  let i : (smallEtaleStalkAb s.hom).obj (((smallEtalePushforwardAb j).rightDerived 1).obj F) ≅
      ((Sheaf.Γ (Spec (.of L)).smallEtaleTopology Ab.{u + 1}).rightDerived 1).obj
        ((smallEtalePullbackAb a').obj F) :=
    stalkRightDerivedPushforwardIsoStrictHenselization B hS j s F 1 ≪≫
      homologyDerivedSectionsPullbackIsoOfIso φ hφ ((DerivedCategory.singleFunctor _ 0).obj F)
        ((1 : ℕ) : ℤ) ≪≫
      (DerivedCategory.homologyFunctor Ab.{u + 1} ((1 : ℕ) : ℤ)).mapIso
        ((smallEtaleDerivedGlobalSections (Spec (.of L))).mapIso
          (((smallEtalePullbackAb a').mapDerivedCategorySingleFunctor 0).app F)) ≪≫
      Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
        (Sheaf.Γ (Spec (.of L)).smallEtaleTopology Ab.{u + 1})
        (smallEtaleDerivedGlobalSections (Spec (.of L)))
        (smallEtaleDerivedGlobalSectionsUnit (Spec (.of L)))
        (Stacks.DerivedFunctor.exists_quasiIso_isKInjective.{u + 1, u + 2})
        ((smallEtalePullbackAb a').obj F) 1
  let i' := i ≪≫ ((Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0, u, u + 1} _ 1).app _) ≪≫
    (Sheaf.functorH _ 1).mapIso (Purity.pullbackRootsOfUnityIso a' ℓ hℓU)
  -- units of the strictly henselian ring `R` are `ℓ`-th powers
  have hℓR : IsUnit (ℓ : R) := by simpa using hℓ.map (algebraMap _ R)
  have hroot : ∀ a : Rˣ, ∃ b : Rˣ, b ^ ℓ = a := by
    intro a
    obtain ⟨b, hb⟩ := Stacks.StrictlyHenselianKummer.exists_pow_eq_of_isUnit R hℓR a.isUnit
    have hbu : IsUnit b := (isUnit_pow_iff hℓ0.ne').1 (hb ▸ a.isUnit)
    exact ⟨hbu.unit, Units.ext (by simpa using hb)⟩
  have hℓL : IsUnit (ℓ : L) := by simpa using hℓR.map (algebraMap R L)
  rw [Nat.card_congr i'.addCommGroupIsoToAddEquiv.toEquiv]
  exact natCard_sheafH_one_rootsOfUnity_spec_away hϖ.prime L hℓ0 hℓL hroot

end AlgebraicGeometry
