/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityComparison
import SGA.Foundations.StrictLocalizationWeaklyEtale
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Characterization
import StacksFrontier.RingTheory.WeaklyEtale.StrictlyHenselian

/-!
# Weakly étale morphisms and strict localizations

* `Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale`: a weakly étale morphism does not change the strict localizations.
* `Scheme.isIso_etaleBaseChangeMap_of_weaklyEtale`: direct images along a quasi-compact and quasi-separated morphism commute with
  a weakly étale change of base, for sheaves of sets. An example is the change of base to a strict localization.

## References

* [Stacks Project, Tag 092Z](https://stacks.math.columbia.edu/tag/092Z)
-/

universe u

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- A weakly étale morphism induces isomorphisms of strict localizations. -/
theorem Hom.isIso_strictLocalizationMap_of_weaklyEtale (f : X ⟶ S) [WeaklyEtale f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) : IsIso (f.strictLocalizationMap ξ) := by
  have h₁ : WeaklyEtale (f.strictLocalizationMap ξ ≫ (ξ ≫ f).fromSpecStrictLocalization) := by
    rw [strictLocalizationMap_fromSpecStrictLocalization]
    infer_instance
  have h₂ : WeaklyEtale (f.strictLocalizationMap ξ) := WeaklyEtale.of_comp _ (ξ ≫ f).fromSpecStrictLocalization
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (f.strictLocalizationMap ξ)
  have hloc : IsLocalHom φ.hom := by
    have h₃ : φ ≫ ξ.strictLocalizationToField = (ξ ≫ f).strictLocalizationToField := Spec.map_injective (by
      rw [Spec.map_comp, hφ]
      exact toSpecStrictLocalization_strictLocalizationMap ξ f)
    have h₄ : IsLocalHom (ξ.strictLocalizationToField.hom.comp φ.hom) := by
      rw [← CommRingCat.hom_comp, h₃]
      infer_instance
    exact isLocalHom_of_comp φ.hom ξ.strictLocalizationToField.hom
  let : Algebra (ξ ≫ f).strictLocalization ξ.strictLocalization := φ.hom.toAlgebra
  have h₄ : Algebra.WeaklyEtale (ξ ≫ f).strictLocalization ξ.strictLocalization :=
    (weaklyEtale_specMap_iff φ).1 (by rw [hφ]; exact h₂)
  have h₅ : IsLocalHom (algebraMap (ξ ≫ f).strictLocalization ξ.strictLocalization) := hloc
  have hb : Function.Bijective φ.hom := bijective_algebraMap_of_weaklyEtale_of_isLocalHom (ξ ≫ f).strictLocalization
    ξ.strictLocalization h₄
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
  rw [← hφ]
  infer_instance

/-- A weakly étale morphism is locally `0`-acyclic. -/
theorem Hom.isLocallyZeroAcyclic_of_weaklyEtale (f : X ⟶ S) [WeaklyEtale f] : f.IsLocallyZeroAcyclic := by
  intro Ω _ _ x K _ _ t _
  have := f.isIso_strictLocalizationMap_of_weaklyEtale x
  have h : ConnectedSpace ↥(Spec (.of K)) := inferInstance
  exact (asIso (pullback.snd (f.strictLocalizationMap x) t)).hom.homeomorph.symm.surjective.connectedSpace
    (asIso (pullback.snd (f.strictLocalizationMap x) t)).hom.homeomorph.symm.continuous

/-- Direct images along a quasi-compact and quasi-separated morphism commute with a weakly étale change of base, for sheaves of
sets. -/
theorem isIso_etaleBaseChangeMap_of_weaklyEtale {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
    (hsq : IsPullback h f' f g) [QuasiCompact f] [QuasiSeparated f] [WeaklyEtale g]
    (A : Sheaf X.smallEtaleTopology (Type u)) : IsIso ((etaleBaseChangeMap hsq.w).app A) :=
  isIso_etaleBaseChangeMap_of_flat_of_isLocallyZeroAcyclic hsq g.isLocallyZeroAcyclic_of_weaklyEtale A

end AlgebraicGeometry.Scheme
