/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.EtaleLimitBaseChange
import SGA.SGA2.ExposeXIV.StrictLocalizationDepth

/-!
# SGA 2, XIV.1.1 3° (iii): étale depth of complexes and strict localizations, without torsion

Let `U` be a retrocompact open subset of `X`, with complement `Y`, and `K` a complex of abelian étale sheaves
on `X` with degrees bounded below.

* `hasEtaleDepthComplex_iff_strictLocalization_of_isGE` (XIV.1.1 3°, (i) ⇔ (iii)): `K` has étale `Y`-depth
  `≥ n` if and only if, for every geometric point of `Y`, with strict localization `X̄`, the restriction
  `H^p(X̄, K) → H^p(Ū, K)` is bijective for `p < n - 1` and injective for `p = n - 1`.

`StrictLocalizationDepth` proves this if the cohomology sheaves of `K` are torsion. There the proof uses
smooth base change. A strict localization is a limit of étale schemes, and base change along such a limit
holds for all sheaves (`Foundations/Etale/EtaleLimitBaseChange`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}

/-- Direct images from a retrocompact open subset commute with strict localization. -/
theorem commutesWithOpenDirectImage_of_strictHenselization_of_isGE (B : BigEtaleSite.{u})
    (hX : B.Contains X) (ξ : GeometricPoint X) [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) :
    CommutesWithOpenDirectImage U K (strictHenselizationToBase B X hX ξ) := by
  obtain ⟨α, _, _, ⟨a₀⟩, G, _⟩ := exists_directed_nbhd B X hX ξ
  let N := nbhdSystem B X hX ξ G a₀
  let E : (nbhdIndex a₀)ᵒᵖ ⥤ Scheme.{u} := N ⋙ Scheme.Etale.forget X ⋙ Over.forget X
  let c : Cone E := nbhdCone B X hX ξ G a₀
  let pE : E ⟶ (Functor.const (nbhdIndex a₀)ᵒᵖ).obj X :=
    { app := fun i ↦ (N.obj i).hom
      naturality := fun i i' b ↦ by
        show (N.map b).left ≫ (N.obj i').hom = (N.obj i).hom ≫ 𝟙 X
        simpa using (N.map b).w }
  have het : ∀ i, Etale (pE.app i) := fun i ↦ (N.obj i).prop
  have haff : ∀ ⦃i i' : (nbhdIndex a₀)ᵒᵖ⦄ (b : i ⟶ i'), IsAffineHom (E.map b) := fun i i' b ↦ by
    have h₁ : IsAffine (E.obj i) := inferInstanceAs (IsAffine (N.obj i).left)
    have h₂ : IsAffine (E.obj i') := inferInstanceAs (IsAffine (N.obj i').left)
    exact isAffineHom_of_isAffine _
  have hcE : ∀ i, c.π.app i ≫ pE.app i = strictHenselizationToBase B X hX ξ :=
    nbhdCone_π_comp_hom B X hX ξ G a₀
  have hc : IsLimit c := nbhdConeIsLimit B X hX ξ G a₀
  have hq : QuasiSeparated U.ι := quasiSeparated_of_isOpenImmersion U.ι
  have sq := isPullback_morphismRestrict (strictHenselizationToBase B X hX ξ) U
  exact isIso_unboundedBaseChange U.ι (strictHenselizationToBase B X hX ξ) _ _ sq.w _
    (isGE_derivedInverseImage U.ι K a hK) fun F _ ↦
      EtaleLimitBaseChange.isIso_smallEtaleDerivedBaseChangeAb_of_etaleLimit E pE het haff c hc
        (strictHenselizationToBase B X hX ξ) hcE U.ι _ _ sq.flip F

/-- If `K` has étale `Y`-depth `≥ n`, so has its inverse image on every strict localization. -/
theorem HasEtaleDepthComplex.strictLocalization_of_isGE (B : BigEtaleSite.{u}) (hX : B.Contains X)
    (ξ : GeometricPoint X) [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) {n : ℤ}
    (h : HasEtaleDepthComplex U K n) :
    HasEtaleDepthComplex (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U)
      ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K) n :=
  (commutesWithOpenDirectImage_of_strictHenselization_of_isGE B hX ξ hK).hasEtaleDepthComplex h

/-- **XIV.1.1 3°, (iii) ⇒ (i)**. -/
theorem hasEtaleDepthComplex_of_strictLocalization_of_isGE (B : BigEtaleSite.{u}) (hX : B.Contains X)
    [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) {n : ℤ}
    (h : ∀ ξ : GeometricPoint X, geomPoint ξ ∉ U → ∀ p : ℤ,
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K)))) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT
    (isGE_of_forall_lowest (hasEtaleDepthComplex_of_isGE hK v w hT) ?_)
  intro m hmn hC
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun ξ ↦ ?_
  by_cases hξ : geomPoint ξ ∈ U
  · exact isZero_stalk_cone_of_mem hT m ξ hξ
  · obtain ⟨v', w', hT'⟩ := exists_distTriang_of_commutes
      (commutesWithOpenDirectImage_of_strictHenselization_of_isGE B hX ξ hK) hT
    have hinj : Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι (m + 1)
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K)) := by
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hmn) with h1 | h1
      · exact ((h ξ hξ (m + 1)).1 h1).1
      · exact (h ξ hξ (m + 1)).2 h1
    exact isZero_stalk_of_subsingleton_hom B hX ξ hC
      ⟨fun x y ↦ (eq_zero_of_restriction hT' m ((h ξ hξ m).1 hmn).2 hinj x).trans
        (eq_zero_of_restriction hT' m ((h ξ hξ m).1 hmn).2 hinj y).symm⟩

/-- **XIV.1.1 3°, (i) ⇔ (iii)**: let `U` be a retrocompact open subset of `X` with complement `Y`, and `K` a
complex of abelian sheaves with degrees bounded below. Then `K` has étale `Y`-depth `≥ n` if and only if, for
every geometric point of `Y`, with strict localization `X̄`, the restriction `H^p(X̄, K) → H^p(Ū, K)` is
bijective for `p < n - 1` and injective for `p = n - 1`. -/
theorem hasEtaleDepthComplex_iff_strictLocalization_of_isGE (B : BigEtaleSite.{u}) (hX : B.Contains X)
    [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) {n : ℤ} :
    HasEtaleDepthComplex U K n ↔ ∀ ξ : GeometricPoint X, geomPoint ξ ∉ U → ∀ p : ℤ,
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) :=
  ⟨fun h ξ _ p ↦ ⟨((h.strictLocalization_of_isGE B hX ξ hK).restriction_top p).1,
    fun hp ↦ ((h.strictLocalization_of_isGE B hX ξ hK).restriction_top p).2 hp.le⟩,
    hasEtaleDepthComplex_of_strictLocalization_of_isGE B hX hK⟩

end SGA.SGA2.ExposeXIV
