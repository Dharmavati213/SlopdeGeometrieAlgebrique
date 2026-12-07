/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.FundamentalGroup
import SGA.SGA2.ExposeXII.PicardLefschetz
import SGA.SGA2.ExposeXII.RelativeLefschetz

/-!
# SGA 2, Exposé XII, 3.5, 3.6 and 4.9 over a base: the half that needs only `Lef`

Let `f : X → W` be proper and flat, `W` affine and noetherian, `L` ample on `X`, `t` a regular section of `L`, and
`X₀ = V(t)`. Suppose that the fibres of `f` have depth `≥ 2` at their closed points.

* `connectedSpace_zeroScheme_iff_of_relativeDepth`: `X₀` is connected if and only if `X` is.
* `fullyFaithful_pullback_of_relativeDepth`: `X' ↦ X' ×_X X₀` is fully faithful on étale coverings.
* `surjective_map_zeroScheme_of_relativeDepth`: `π₁(X₀) → π₁(U)` is surjective for every open `U ⊇ X₀`.
* `injective_schemePullbackClass_of_relativeDepth`: if `H¹(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for `n ≥ m`, then
  `Pic(U) → Pic(X_m)` is injective.

The other half (4.9 a), `π₁(X₀) → π₁(X)` is an isomorphism; 4.9 b), `Pic(X) → Pic(X_m)` is bijective) needs the
existence theorem XII.3.1 over a base, which is not formalized.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA1.ExposeV SGA.SGA2.ExposeX SGA.SGA2.ExposeXI
open Stacks.Divisors (associatedPoints)
open Stacks.FundamentalGroup (Neighborhood)

variable {X W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W] (f : X ⟶ W) [IsProper f] [Flat f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤)) (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) 1)
  (ht : ∀ x ∈ associatedPoints (Stacks.Ample.unitModule X), x ∉ (zeroScheme X L t).support)

omit [Flat f] in
include f in
/-- A scheme proper over an affine noetherian scheme is noetherian. -/
theorem isNoetherian_of_isProper_of_isAffine : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟩

include f hL hdepth ht

/-- XII.3.5 over a base: `X₀` is connected if and only if `X` is. -/
theorem connectedSpace_zeroScheme_iff_of_relativeDepth :
    ConnectedSpace (zeroScheme X L t).subscheme ↔ ConnectedSpace X := by
  have := isNoetherian_of_isProper_of_isAffine f
  exact (lef_zeroScheme_of_relativeDepth f L hL t hdepth ht).connectedSpace_iff_of_top

/-- XII.4.9 a) over a base, first half: the functor `X' ↦ X' ×_X X₀` is fully faithful on étale coverings. -/
theorem fullyFaithful_pullback_of_relativeDepth :
    Nonempty (FEt.pullback (zeroScheme X L t).subschemeι).FullyFaithful := by
  have := isNoetherian_of_isProper_of_isAffine f
  exact (lef_zeroScheme_of_relativeDepth f L hL t hdepth ht).fullyFaithful_pullback_subschemeι

/-- XII.3.5 over a base: if `X₀` is connected, then every open neighbourhood `U` of `X₀` is connected and
`π₁(X₀) → π₁(U)` is surjective. -/
theorem surjective_map_zeroScheme_of_relativeDepth [ConnectedSpace (zeroScheme X L t).subscheme]
    (U : Neighborhood X (zeroScheme X L t)) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme) :
    ConnectedSpace (Neighborhood.open X (zeroScheme X L t) U).toScheme ∧
      Function.Surjective
        (etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X (zeroScheme X L t) U) y) := by
  have := isNoetherian_of_isProper_of_isAffine f
  exact (lef_zeroScheme_of_relativeDepth f L hL t hdepth ht).surjective_map U Ω y

/-- XII.3.6 and 4.9 b) over a base, first half: if `H¹(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for `n ≥ m`, then `Pic(U) → Pic(X_m)` is
injective for every open `U ⊇ X₀`. Here `X_m` is the zero scheme of `t^(m+1)`. -/
theorem injective_schemePullbackClass_of_relativeDepth (m : ℕ)
    (hvan : ∀ n ≥ m, LayerCohomologyVanishes (zeroScheme X L t) n 1) (U : X.Opens)
    (hU : ((zeroScheme X L t).support : Set X) ⊆ U) :
    Function.Injective
      (Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) m U hU)) := by
  have := isNoetherian_of_isProper_of_isAffine f
  exact injective_schemePullbackClass_thickeningToOpen
    (lef_zeroScheme_of_relativeDepth f L hL t hdepth ht) m hvan U hU

end SGA.SGA2.ExposeXII
