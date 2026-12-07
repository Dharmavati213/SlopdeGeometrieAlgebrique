/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import SGA.SGA1.ExposeI.Fundamental
import SGA.SGA1.ExposeII.Differentials

/-!
# SGA 3, Exposé XI, 3.10: monomorphisms between smooth schemes of the same relative dimension

* `Algebra.etale_of_formallyUnramified_of_rank_eq`: an unramified homomorphism between smooth algebras, whose modules of differentials are free of the
  same rank, is étale.
* `isOpenImmersion_of_mono_of_smoothOfRelativeDimension`: 3.10.

SGA reduces to an algebraically closed field and uses regular systems of parameters. We compare the modules of differentials, over any base.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace SGA.SGA3.ExposeXI

section Algebra

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- A formally unramified homomorphism between algebras which are standard smooth of the same relative dimension is étale. -/
theorem etale_of_formallyUnramified_of_isStandardSmooth (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d R A]
    [Algebra.IsStandardSmoothOfRelativeDimension d R B] [Algebra.FormallyUnramified A B] : Algebra.Etale A B := by
  have hA : Algebra.IsStandardSmooth R A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have hB : Algebra.IsStandardSmooth R B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have hs := SGA.SGA1.ExposeII.mapBaseChange_surjective R A B
  refine (SGA.SGA1.ExposeII.etale_iff_mapBaseChange_bijective R A B).mpr ⟨?_, hs⟩
  rcases subsingleton_or_nontrivial B with hB0 | hB1
  · have : Subsingleton (B ⊗[A] Ω[A⁄R]) := Module.subsingleton B _
    exact Function.injective_of_subsingleton _
  · have hA1 : Nontrivial A := (algebraMap A B).domain_nontrivial
    -- the two modules are free of the same rank
    have h1 : Module.rank B (B ⊗[A] Ω[A⁄R]) = d := by
      rw [Module.rank_baseChange, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := A) d]
      simp
    have h2 : Module.rank B Ω[B⁄R] = d := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := B) d
    let e : Ω[B⁄R] ≃ₗ[B] B ⊗[A] Ω[A⁄R] := LinearEquiv.ofRankEq _ _ (h2.trans h1.symm)
    have hfin : Module.Finite B (B ⊗[A] Ω[A⁄R]) := inferInstance
    have h3 : Function.Injective (e.toLinearMap.comp (KaehlerDifferential.mapBaseChange R A B)) :=
      OrzechProperty.injective_of_surjective_endomorphism _ (e.surjective.comp hs)
    exact Function.Injective.of_comp (f := e) h3

end Algebra

section Scheme

variable {S U V : Scheme.{u}} (g : V ⟶ S) (w : U ⟶ V) (d : ℕ)

/-- A formally unramified morphism between smooth schemes of the same relative dimension is étale. -/
theorem etale_of_smoothOfRelativeDimension [SmoothOfRelativeDimension d g] [SmoothOfRelativeDimension d (w ≫ g)] [FormallyUnramified w] : Etale w := by
  have hsm : Smooth w := by
    refine (HasRingHomProperty.iff_exists_appLE (P := @Smooth) (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left).mpr fun x ↦ ?_
    obtain ⟨W, hW, V', hV', hx, e, hg⟩ := SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := g) (w x)
    obtain ⟨_, ⟨U', hU', rfl⟩, hxU, hUV⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ w ⁻¹ᵁ V' from hx) (w ⁻¹ᵁ V').isOpen
    have e' : U' ≤ w ⁻¹ᵁ V' := hUV
    have e'' : U' ≤ (w ≫ g) ⁻¹ᵁ W := fun y hy ↦ e (e' hy)
    refine ⟨⟨V', hV'⟩, ⟨U', hU'⟩, hxU, e', ?_⟩
    have hloc := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension d) (w ≫ g) inferInstance ⟨W, hW⟩ ⟨U', hU'⟩ e''
    have hunr := HasRingHomProperty.appLE (P := @FormallyUnramified) w inferInstance ⟨V', hV'⟩ ⟨U', hU'⟩ e'
    obtain ⟨s, hs, hsm⟩ := hloc
    refine RingHom.Smooth.propertyIsLocal.ofLocalizationSpanTarget _ s hs fun t ↦ ?_
    -- the three rings
    let B := Localization.Away (t : Γ(U, U'))
    let a : Γ(S, W) →+* Γ(V, V') := (g.appLE W V' e).hom
    let b : Γ(V, V') →+* B := (algebraMap Γ(U, U') B).comp (w.appLE V' U' e').hom
    have hcomp : b.comp a = (algebraMap Γ(U, U') B).comp ((w ≫ g).appLE W U' e'').hom := by
      have h1 : g.appLE W V' e ≫ w.appLE V' U' e' = (w ≫ g).appLE W U' e'' := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
      rw [← h1, RingHom.comp_assoc]
      rfl
    let := a.toAlgebra
    let := b.toAlgebra
    let := (b.comp a).toAlgebra
    have : IsScalarTower Γ(S, W) Γ(V, V') B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have i1 : Algebra.IsStandardSmoothOfRelativeDimension d Γ(S, W) Γ(V, V') := hg
    have i2 : Algebra.IsStandardSmoothOfRelativeDimension d Γ(S, W) B := by
      have h1 := hsm t t.2
      rw [← hcomp] at h1
      exact h1
    have i3 : Algebra.FormallyUnramified Γ(V, V') B := by
      have h1 : (algebraMap Γ(U, U') B).FormallyUnramified := by
        rw [RingHom.formallyUnramified_algebraMap]
        exact Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (t : Γ(U, U')))
      exact hunr.comp h1
    have i4 : Algebra.Etale Γ(V, V') B := etale_of_formallyUnramified_of_isStandardSmooth Γ(S, W) Γ(V, V') B d
    exact (inferInstance : Algebra.Smooth Γ(V, V') B)
  exact Etale.iff_flat_and_formallyUnramified.mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- XI 3.10: let `U, V` be smooth schemes over `S` of the same relative dimension `d`, and `w : U ⟶ V` a morphism over `S` which is a monomorphism. Then
`w` is an open immersion. -/
theorem isOpenImmersion_of_mono_of_smoothOfRelativeDimension [SmoothOfRelativeDimension d g] [SmoothOfRelativeDimension d (w ≫ g)] [Mono w] :
    IsOpenImmersion w := by
  have := etale_of_smoothOfRelativeDimension g w d
  exact (SGA.SGA1.ExposeI.isOpenImmersion_iff_etale_and_universallyInjective w).mpr ⟨this, inferInstance⟩

end Scheme

end SGA.SGA3.ExposeXI
