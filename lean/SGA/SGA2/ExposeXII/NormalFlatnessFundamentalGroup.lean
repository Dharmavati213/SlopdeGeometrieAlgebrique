/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.NormalFlatnessDepth

/-!
# SGA 2, Exposé XII, 4.5 and 4.6 a) for a normally flat ideal

Let `A` be a noetherian local ring, `J` a proper ideal with `A` `J`-adically complete and normally
flat along `J`, and `depth A/J ≥ 2`. Let `U` be the punctured spectrum of `A` and `U₀ = V(J) ∩ U`.

* `sectionsComplete_of_isNormallyFlat`: XII.4.5, first assertion: `F ↦ F̂` is fully faithful on
  locally free sheaves, i.e. `Γ(U, E) = lim_n Γ(U_n, E_n)` for `E` finite locally free;
* `isConnected_puncturedSpectrum_of_isNormallyFlat`, `surjective_map_puncturedι`: XII.4.6 a):
  `U` and `U₀` are connected and `π₁(U₀) → π₁(U)` is surjective.

Not proved: the existence half of XII.4.5, and XII.4.6 b) (`Pic(U) → Pic(U₀)` injective).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA1.ExposeV SGA.SGA2.ExposeX

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A)
  [Nontrivial (A ⧸ J)] (hflat : IsNormallyFlat A J)
  (hdepth : 2 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J))

include hflat hdepth

/-- **XII.4.5, full faithfulness**: let `A` be a noetherian local ring, `J`-adically complete and
normally flat along the proper ideal `J`, with `depth A/J ≥ 2`. Then `Γ(U, E) = lim_n Γ(U_n, E_n)`
for every finite locally free `E` on the punctured spectrum `U`, `U_n` being the infinitesimal
neighbourhoods of `U₀ = V(J) ∩ U` in `U`; so `F ↦ F̂` is fully faithful on locally free sheaves.

Compared with SGA: SGA assumes `depth A/J ≥ 3`. `U₀` is written as the inverse image of `U` in
`Spec A/J`, and its completion as the tower of the `U_n`. -/
theorem sectionsComplete_of_isNormallyFlat [IsAdicComplete J A] :
    Stacks.FundamentalGroup.SectionsCompleteFiniteLocallyFree (puncturedι A J) := by
  rw [depth_quotient_eq] at hdepth
  exact sectionsCompleteFiniteLocallyFree_puncturedι A J
    (Ideal.Quotient.nontrivial_iff.mp inferInstance)
    fun n ↦ hdepth.trans (depth_le_depth_quotient_pow A J hflat n)

/-- **XII.4.6 a), connectedness**: `U` and `U₀` are connected, for `A` normally flat along `J` with
`depth A/J ≥ 2` (SGA: `≥ 3`; completeness is not needed). -/
theorem isConnected_puncturedSpectrum_of_isNormallyFlat :
    _root_.IsConnected ({closedPoint A}ᶜ : Set (PrimeSpectrum A)) ∧
      _root_.IsConnected ({closedPoint (A ⧸ J)}ᶜ : Set (PrimeSpectrum (A ⧸ J))) := by
  refine ⟨Stacks.PuncturedSpectrum.isConnected_puncturedSpectrum_of_two_le_depth A ?_,
    Stacks.PuncturedSpectrum.isConnected_puncturedSpectrum_of_two_le_depth (A ⧸ J) hdepth⟩
  rw [depth_quotient_eq] at hdepth
  exact two_le_depth_of_isNormallyFlat A J hflat hdepth

/-- **XII.4.6 a), fundamental groups**: for `A` `J`-adically complete and normally flat along `J`
with `depth A/J ≥ 2` (SGA: `≥ 3`), `π₁(U₀) → π₁(U)` is surjective at every geometric point of `U₀`
with separably closed field. -/
theorem surjective_map_puncturedι [IsAdicComplete J A]
    [ConnectedSpace (specQuotient A J ⁻¹ᵁ Stacks.puncturedSpectrum A).toScheme]
    [ConnectedSpace (Stacks.puncturedSpectrum A).toScheme] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ (specQuotient A J ⁻¹ᵁ Stacks.puncturedSpectrum A).toScheme) :
    Function.Surjective (etaleFundamentalGroup.map Ω (puncturedι A J) y) := by
  rw [depth_quotient_eq] at hdepth
  obtain ⟨F⟩ := fullyFaithful_pullback_puncturedι A J
    (Ideal.Quotient.nontrivial_iff.mp inferInstance)
    fun n ↦ hdepth.trans (depth_le_depth_quotient_pow A J hflat n)
  have := F.full
  exact SGA.SGA1.ExposeX.surjective_map_of_full _ Ω y

end SGA.SGA2.ExposeXII
