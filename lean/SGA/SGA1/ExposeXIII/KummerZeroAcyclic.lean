/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarGluing
import SGA.SGA1.ExposeXIII.ZeroAcyclicFlat

/-!
# SGA 1, Exposé XIII, 5.7: the complement of the divisor is `0`-acyclic over the base

Let `X₁` and `S₁` be strict localizations of `X` and `S`, and `U₁` the part of `X₁` outside a divisor with strictly normal crossings.

* `isZeroAcyclic_complement`: the map `U₁ ⟶ S₁` is `0`-acyclic.
* `isZeroAcyclic_kummerToBase`: the same for the Kummer coverings of `U₁`.

SGA says the same for the limit of all the Kummer coverings. This limit is not defined here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ

/-- **XIII 5.7**, for `ḡ`: the complement `U₁` of the divisor in the strict localization of `X` is `0`-acyclic over the strict localization of `S`. -/
theorem isZeroAcyclic_complement : IsZeroAcyclic ((complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ) := by
  obtain ⟨d, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
  have hsm : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have hfl : Flat (p.strictLocalizationMap ξ) := flat_strictLocalizationMap_of_smooth_opens ξ p hW
  have hqc : QuasiCompact (complementOpens ξ f).ι := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i))) (quasiCompact_ι_iInf_basicOpen f)
  have hgc : GeometricallyConnected ((complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ) := geometricallyConnected_complement ξ p hf hξ
  have hfl' : Flat ((complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ) := inferInstance
  have hqc' : QuasiCompact ((complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ) := inferInstance
  exact isZeroAcyclic_of_geometricallyConnected

/-- **XIII 5.7**, for the Kummer coverings: if the `nᵢ > 0` are invertible in the strict localization, the covering of `U₁` given by the roots of order `nᵢ` of the `fᵢ` is
`0`-acyclic over the strict localization of `S`. -/
theorem isZeroAcyclic_kummerToBase (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn0 : ∀ i, 0 < n i) (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    IsZeroAcyclic (kummerToBase ξ p n) := by
  have hqc : QuasiCompact (kummerToBase ξ p n) := quasiCompact_kummerToBase ξ n
  have hfl : Flat (kummerToBase ξ p n) := flat_kummerToBase ξ hf hξ n hn
  have hgc : GeometricallyConnected (kummerToBase ξ p n) := geometricallyConnected_kummer ξ p hf hξ n hn0 hn
  exact isZeroAcyclic_of_geometricallyConnected

end SGA.SGA1.ExposeXIII
