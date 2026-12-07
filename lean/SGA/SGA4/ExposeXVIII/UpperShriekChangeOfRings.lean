/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.UpperShriek
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CoefficientChange.LowerShriekExtendScalarsHeldInputs

/-!
# SGA 4, Exposé XVIII, 3.1.12.1: `Rf^!` and change of rings

Let `Λ₁ → Λ₂` be a map of torsion rings and let `ρ` be the restriction of scalars from `Λ₂` to `Λ₁`.
Then `ρ Rf^! K = Rf^! ρ K`.

The proof. `Rf_!` commutes with the extension of scalars `- ⊗ Λ₂` (Stacks 0GL6). Both sides of the
claim are right adjoints of the same functor: one of "`Rf_!`, then extend", the other of "extend, then
`Rf_!`".
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f] {Λ₁ Λ₂ : Type r} [CommRing Λ₁] [CommRing Λ₂]

/-- A ring over a ring killed by an integer is killed by the same integer. -/
theorem exists_natCast_eq_zero_of_ringHom (φ : Λ₁ →+* Λ₂) (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ₁) = 0) :
    ∃ m : ℕ, 0 < m ∧ (m : Λ₂) = 0 := by
  obtain ⟨m, hm, h⟩ := hΛ
  exact ⟨m, hm, by rw [← map_natCast φ, h, map_zero]⟩

/-- XVIII.3.1.12.1: let `Λ₁ → Λ₂` be a homomorphism of commutative rings killed by a positive integer,
and let `ρ` be the restriction of scalars. Then `ρ Rf^! ≅ Rf^! ρ`, as functors from `D(Y, Λ₂)` to
`D(X, Λ₁)`. SGA has sheaves of torsion rings on the base and `K` bounded below; here the rings are
constant and `K` is any complex. `Rf^!` is the one of the chosen compactification of `f`. -/
noncomputable def etaleDerivedUpperShriekRestrictScalarsIso (φ : Λ₁ →+* Λ₂)
    (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ₁) = 0) :
    f.etaleDerivedUpperShriek Λ₂ (exists_natCast_eq_zero_of_ringHom φ hΛ) ⋙
        etaleModuleDerivedRestrictScalars.{u, r} φ X ≅
      etaleModuleDerivedRestrictScalars.{u, r} φ Y ⋙ f.etaleDerivedUpperShriek Λ₁ hΛ :=
  have : IsIso (derivedLowerShriekUnboundedExtendScalarsMap.{u, r} φ f f.chosenCompactification) :=
    isIso_derivedLowerShriekUnboundedExtendScalarsMap_of_torsion φ
      (fun x => hΛ.imp fun m hm => ⟨hm.1, by rw [hm.2, zero_mul]⟩) f _
  Adjunction.rightAdjointUniq
    ((etaleModuleDerivedExtendRestrictAdj.{u, r} φ X).comp
      (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ₂ (exists_natCast_eq_zero_of_ringHom φ hΛ)))
    (((f.etaleDerivedLowerShriekUpperShriekAdjunction Λ₁ hΛ).comp
      (etaleModuleDerivedExtendRestrictAdj.{u, r} φ Y)).ofNatIsoLeft
        (asIso (derivedLowerShriekUnboundedExtendScalarsMap.{u, r} φ f f.chosenCompactification)))

end SGA.SGA4.ExposeXVIII
