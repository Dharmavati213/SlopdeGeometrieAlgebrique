/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Localization

/-!
# Finite projective modules are free over basic open sets

A finite projective `A`-module `M` is free over `A_f ⊗ M` for some `f ∉ p`, at every prime `p`
(`exists_free_away`), and two such modules are free over the same `A_f` (`exists_free_away_two`):
freeness passes from `B ⊗ M` to `C ⊗ M` along `A → B → C` (`free_tensor_of_free_tensor`).
(`AlgebraicGeometry.exists_free_away_of_projective` is the same statement in the language of
`ModuleCat`.)
-/

open TensorProduct

namespace SGA.Foundations

variable {A : Type*} [CommRing A]

/-- A finite projective module is free over some basic open neighbourhood of each point. -/
lemma exists_free_away {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] (p : PrimeSpectrum A) :
    ∃ f ∉ p.asIdeal, Module.Free (Localization.Away f) (Localization.Away f ⊗[A] M) := by
  have : Module.FinitePresentation A M := Module.finitePresentation_of_projective _ _
  have : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (Localization.AtPrime p.asIdeal)
  exact ⟨r, hr, Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers r) M)⟩

/-- If `B ⊗ N` is free over `B`, then `C ⊗ N` is free over `C`, for `A → B → C`. -/
lemma free_tensor_of_free_tensor {B C N : Type*} [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] [AddCommGroup N] [Module A N]
    [Module.Free B (B ⊗[A] N)] : Module.Free C (C ⊗[A] N) :=
  Module.Free.of_equiv (AlgebraTensorModule.cancelBaseChange A B C C N)

/-- Two finite projective modules are free over the same basic open neighbourhood of each
point. -/
lemma exists_free_away_two {N₁ N₂ : Type*} [AddCommGroup N₁] [Module A N₁] [Module.Finite A N₁]
    [Module.Projective A N₁] [AddCommGroup N₂] [Module A N₂] [Module.Finite A N₂]
    [Module.Projective A N₂] (p : PrimeSpectrum A) :
    ∃ f ∉ p.asIdeal, Module.Free (Localization.Away f) (Localization.Away f ⊗[A] N₁) ∧
      Module.Free (Localization.Away f) (Localization.Away f ⊗[A] N₂) := by
  obtain ⟨f₁, hf₁, h₁⟩ := exists_free_away (M := N₁) p
  obtain ⟨f₂, hf₂, h₂⟩ := exists_free_away (M := N₂) p
  refine ⟨f₁ * f₂, fun h ↦ (p.isPrime.mem_or_mem h).elim hf₁ hf₂, ?_, ?_⟩
  · let := (IsLocalization.Away.awayToAwayRight (S := Localization.Away f₁)
      (P := Localization.Away (f₁ * f₂)) f₁ f₂).toAlgebra
    have : IsScalarTower A (Localization.Away f₁) (Localization.Away (f₁ * f₂)) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsLocalization.Away.awayToAwayRight_eq f₁ f₂ a).symm
    exact free_tensor_of_free_tensor (B := Localization.Away f₁)
  · let := (IsLocalization.Away.awayToAwayLeft (S := Localization.Away f₂)
      (P := Localization.Away (f₁ * f₂)) f₂ f₁).toAlgebra
    have : IsScalarTower A (Localization.Away f₂) (Localization.Away (f₁ * f₂)) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsLocalization.Away.awayToAwayLeft_eq f₂ f₁ a).symm
    exact free_tensor_of_free_tensor (B := Localization.Away f₂)

end SGA.Foundations
