/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Existence
import SGA.SGA2.ExposeX.ProfiniteLimit
import SGA.SGA2.ExposeXII.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LefschetzZeroSchemePurity

/-!
# SGA 2, Exposé XII, 3.5 and 4.9 a): the Lefschetz theorems for `π₀` and `π₁` over a field

SGA 2 XII.3.5: let `X` be a projective scheme over a field `k`, `𝒪_X(1)` ample, `t` an
`𝒪_X`-regular section and `X₀ = V(t)`. If `depth 𝒪_{X,x} ≥ 2` at the closed points of `X`, then
`π₀(X₀) → π₀(X)` is bijective and `π₁(X₀) → π₁(U)` is surjective for every open `U ⊇ X₀`. If
moreover `depth 𝒪_{X,x} ≥ 3` at the closed points of `X₀`, then `π₁(X₀) → lim_U π₁(U)` is bijective,
and if the local rings of `X` at the closed points off `X₀` are pure, `π₁(X₀) → π₁(X)` is an
isomorphism. SGA 2 XII.4.9 a) is the relative version over a base `S`; over a field it is the case
"depth `≥ 3` at every closed point" of the last assertion.

SGA's proof: XII.2.4 gives `Lef(X, X₀)` and XII.3.4 gives `Leff(X, X₀)`; then X.2.4–2.6 and X.3.10.
Here:

* `Lef(X, X₀)` and `Leff(X, X₀)` are SGA 2 X.2.2 (`SGA.SGA2.ExposeX.lef_zeroScheme`,
  `SGA.SGA2.ExposeX.projectiveLefschetzStatement`), proved from [Stacks, Tag 0EL2],
  [Stacks, Tag 0EJZ] and [Stacks, Tag 0EL5] with SGA's depth hypotheses;
* `π₀`: `SGA.SGA2.ExposeXII.bijective_connectedComponentsMap_of_full_of_faithful`;
  `π₁`: X.2.6 (`Lef.surjective_map`, `profiniteLimitStatement`);
* the purity clause: X.3.10 (`SGA.SGA2.ExposeX.isEquivalence_pullback_of_leff`), the points off
  an open neighbourhood of `X₀` being closed points of `X`
  (`Stacks.FundamentalGroup.hasPurity_of_notMem_opens_of_hasPurity_of_isClosed`).

Throughout, `X` is proper over `k` (SGA: projective), `𝒪_X(1)` is an invertible module `L` ample
in the sense of the Stacks Project in Lean (`Stacks.Ample.IsInvertibleModule`,
`Stacks.Ample.IsAmple`), `X₀` is the zero scheme `zeroScheme X L t`, and the hypothesis that `t` is
`𝒪_X`-regular is not needed. Geometric points take values in a separably closed field (SGA 1 V.7).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA1.ExposeV SGA.SGA2.ExposeX
open Stacks.FundamentalGroup (Neighborhood)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤))

section Pi0

variable (h2 : ∀ x : X, IsClosed ({x} : Set X) →
  2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x))

include f hL h2 in
/-- XII.3.5, `π₀`: let `X` be proper over a field `k`, `L` an ample invertible `𝒪_X`-module,
`t ∈ Γ(X, L)` and `X₀ = V(t)`. If `depth 𝒪_{X,x} ≥ 2` at every closed point of `X`, then
`π₀(X₀) → π₀(X)` is bijective.

Compared with SGA: `X` is proper (SGA: projective) and `t` need not be `𝒪_X`-regular. -/
theorem bijective_connectedComponentsMap_zeroScheme :
    Function.Bijective (zeroScheme X L t).subschemeι.continuous.connectedComponentsMap := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  have := isNoetherian_zeroScheme k f L hL t
  have hlef := lef_zeroScheme_of_two_le_depth k f L hL t h2
  have := hlef.full_pullback_subschemeι
  have := hlef.faithful_pullback_subschemeι
  have := locallyConnectedSpace_of_noetherianSpace X
  have := locallyConnectedSpace_of_noetherianSpace (zeroScheme X L t).subscheme
  exact bijective_connectedComponentsMap_of_full_of_faithful _

include f hL h2 in
/-- XII.3.5, "in particular": under the hypotheses of `bijective_connectedComponentsMap_zeroScheme`,
`X` is connected if and only if `X₀` is. -/
theorem connectedSpace_zeroScheme_iff :
    ConnectedSpace (zeroScheme X L t).subscheme ↔ ConnectedSpace X := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact (lef_zeroScheme_of_two_le_depth k f L hL t h2).connectedSpace_iff_of_top

include f hL h2 in
/-- XII.3.5, `π₁`: let `X` be proper over a field `k`, `L` an ample invertible `𝒪_X`-module,
`t ∈ Γ(X, L)` and `X₀ = V(t)` connected. If `depth 𝒪_{X,x} ≥ 2` at every closed point of `X`, then
for every open neighbourhood `U` of `X₀` (`U = X` included) and every geometric point `y` of `X₀`,
`U` is connected and `π₁(X₀, y) → π₁(U, y)` is surjective.

Compared with SGA: `X` is proper (SGA: projective) and `t` need not be `𝒪_X`-regular. -/
theorem surjective_map_zeroScheme [ConnectedSpace (zeroScheme X L t).subscheme]
    (U : Neighborhood X (zeroScheme X L t)) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme) :
    ConnectedSpace (Neighborhood.open X (zeroScheme X L t) U).toScheme ∧
      Function.Surjective
        (etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X (zeroScheme X L t) U) y) := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact (lef_zeroScheme_of_two_le_depth k f L hL t h2).surjective_map U Ω y

include f hL h2 in
/-- XII.3.5, `π₁`, for `U = X`: under the hypotheses of `surjective_map_zeroScheme`, `X` is
connected and `π₁(X₀, y) → π₁(X, y)` is surjective. -/
theorem surjective_map_zeroScheme_subschemeι [ConnectedSpace (zeroScheme X L t).subscheme]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme) :
    ConnectedSpace X ∧
      Function.Surjective (etaleFundamentalGroup.map Ω (zeroScheme X L t).subschemeι y) := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact (lef_zeroScheme_of_two_le_depth k f L hL t h2).surjective_map_subschemeι Ω y

variable (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
  3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x))

include f hL h2 h3 in
/-- XII.3.5, resp. case: let `X` be proper over a field `k`, `L` an ample invertible `𝒪_X`-module,
`t ∈ Γ(X, L)` and `X₀ = V(t)` connected. If `depth 𝒪_{X,x} ≥ 2` at every closed point of `X` and
`depth 𝒪_{X,x} ≥ 3` at every closed point of `X₀`, then for every geometric point `y` of `X₀`,
`π₁(X₀, y) → lim_U π₁(U, y)` is bijective, `U` running over the open neighbourhoods of `X₀`: an
element with trivial image in every `π₁(U, y)` is trivial, and every compatible family `(σ_U)`
comes from `π₁(X₀, y)` (the compatibility is a heterogeneous equality, see
`SGA.SGA2.ExposeX.ProfiniteLimitStatement`).

Compared with SGA: `X` is proper (SGA: projective) and `t` need not be `𝒪_X`-regular. -/
theorem bijective_map_limit_zeroScheme [ConnectedSpace (zeroScheme X L t).subscheme]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme) :
    (∀ σ : etaleFundamentalGroup Ω y,
      (∀ U : Neighborhood X (zeroScheme X L t),
        etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X (zeroScheme X L t) U) y σ = 1) →
        σ = 1) ∧
    ∀ σ : ∀ U : Neighborhood X (zeroScheme X L t),
        etaleFundamentalGroup Ω (y ≫ Neighborhood.toSchemeHom X (zeroScheme X L t) U),
      (∀ (U U' : Neighborhood X (zeroScheme X L t)) (i : U ⟶ U'),
        HEq (etaleFundamentalGroup.map Ω (X.homOfLE i.le)
          (y ≫ Neighborhood.toSchemeHom X (zeroScheme X L t) U') (σ U')) (σ U)) →
      ∃ τ : etaleFundamentalGroup Ω y, ∀ U : Neighborhood X (zeroScheme X L t),
        etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X (zeroScheme X L t) U) y τ =
          σ U := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact profiniteLimitStatement X (zeroScheme X L t)
    (leff_zeroScheme_of_two_le_depth_of_three_le_depth k f L hL t h2 h3) ‹_› Ω y

include f hL in
/-- The purity hypothesis at the closed points off `X₀` gives purity at every point off an open
neighbourhood of `X₀` (those points are closed: [Stacks, Tag 0ELE], footnote). -/
private theorem hasPurity_of_notMem_neighborhood
    (hpure : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      HasPurity (X.presheaf.stalk x))
    (U : Neighborhood X (zeroScheme X L t)) (x : X)
    (hx : x ∉ Neighborhood.open X (zeroScheme X L t) U) : HasPurity (X.presheaf.stalk x) :=
  Stacks.FundamentalGroup.hasPurity_of_notMem_opens_of_hasPurity_of_isClosed k f L hL t hpure
    (Neighborhood.support_subset_open X _ U) hx

include f hL h2 h3 in
/-- XII.3.5, last assertion, on étale coverings, with purity in the form `HasPurity`: let `X` be
proper over a field `k`, `L` an ample invertible `𝒪_X`-module, `t ∈ Γ(X, L)` and `X₀ = V(t)`. If
`depth 𝒪_{X,x} ≥ 2` at every closed point of `X`, `depth 𝒪_{X,x} ≥ 3` at every closed point of `X₀`
and every étale covering of the punctured spectrum of `𝒪_{X,x}` extends to `Spec 𝒪_{X,x}` at every
closed point `x ∉ X₀` (which holds when `𝒪_{X,x}` is pure, `IsPure.hasPurity`), then
`X' ↦ X' ×_X X₀` is an equivalence from the étale coverings of `X` to those of `X₀`. -/
theorem isEquivalence_pullback_zeroScheme_of_hasPurity
    (hpure : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      HasPurity (X.presheaf.stalk x)) :
    (FEt.pullback (zeroScheme X L t).subschemeι).IsEquivalence := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact isEquivalence_pullback_of_leff
    (leff_zeroScheme_of_two_le_depth_of_three_le_depth k f L hL t h2 h3)
    (hasPurity_of_notMem_neighborhood k f L hL t hpure)

include f hL h2 h3 in
/-- XII.3.5, last assertion: let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module, `t ∈ Γ(X, L)` and `X₀ = V(t)`. If `depth 𝒪_{X,x} ≥ 2` at every closed point of `X`,
`depth 𝒪_{X,x} ≥ 3` at every closed point of `X₀`, and `𝒪_{X,x}` is pure (X.3.2) at every closed
point `x ∉ X₀`, then `X' ↦ X' ×_X X₀` is an equivalence from the étale coverings of `X` to those of
`X₀`, and for every geometric point `y` of `X₀`, `π₁(X₀, y) → π₁(X, y)` is an isomorphism
(bijective).

Compared with SGA: `X` is proper (SGA: projective) and `t` need not be `𝒪_X`-regular. SGA's
examples of pure local rings (regular, complete intersections) are X.3.4
(`SGA.SGA2.ExposeX.isPure_of_isRegularLocalRing`,
`SGA.SGA2.ExposeX.isPure_of_isCompleteIntersectionRing`). -/
theorem isEquivalence_pullback_zeroScheme_of_isPure
    (hpure : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      IsPure (X.presheaf.stalk x)) :
    (FEt.pullback (zeroScheme X L t).subschemeι).IsEquivalence ∧
      ∀ (Ω : Type u) [Field Ω] (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme),
        Function.Bijective (etaleFundamentalGroup.map Ω (zeroScheme X L t).subschemeι y) := by
  have := isEquivalence_pullback_zeroScheme_of_hasPurity k f L hL t h2 h3
    fun x hx hcl => (hpure x hx hcl).hasPurity
  exact ⟨this, fun Ω _ y => SGA.SGA1.ExposeX.bijective_map_of_isEquivalence _ Ω y⟩

end Pi0

include f hL in
/-- XII.4.9 a) over a field: let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module, `t ∈ Γ(X, L)` and `X₀ = V(t)`. If `depth 𝒪_{X,x} ≥ 3` at every closed point of `X`
and every closed point `x ∉ X₀` has a pure local ring (X.3.2), then `X' ↦ X' ×_X X₀` is an
equivalence from the étale coverings of `X` to those of `X₀`, and `π₁(X₀, y) → π₁(X, y)` is an
isomorphism (bijective) for every geometric point `y` of `X₀`.

Compared with SGA: the base `S` is a field (the relative statement over a locally noetherian `S`,
with fibrewise hypotheses, is not formalized), `X` is proper (SGA: projective and flat), and `t`
need not be regular. -/
theorem isEquivalence_pullback_zeroScheme_of_three_le_depth
    (h3 : ∀ x : X, IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hpure : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      IsPure (X.presheaf.stalk x)) :
    (FEt.pullback (zeroScheme X L t).subschemeι).IsEquivalence ∧
      ∀ (Ω : Type u) [Field Ω] (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme),
        Function.Bijective (etaleFundamentalGroup.map Ω (zeroScheme X L t).subschemeι y) :=
  isEquivalence_pullback_zeroScheme_of_isPure k f L hL t
    (fun x hx => le_trans (by norm_num) (h3 x hx)) (fun x _ hx => h3 x hx) hpure

include f hL in
/-- XII.4.9 a), "for example complete intersections", over a field: let `X` be proper over a field
`k`, `L` an ample invertible `𝒪_X`-module, `t ∈ Γ(X, L)` and `X₀ = V(t)`. If `depth 𝒪_{X,x} ≥ 3`
at every closed point of `X` and every closed point `x ∉ X₀` has a local ring which is a complete
intersection (in the sense of the Stacks Project,
`LocalCompleteIntersection.IsCompleteIntersectionRing`, Tag 09Q3), then `X' ↦ X' ×_X X₀` is an
equivalence ([Stacks, Tag 0BPD] at the closed points off `X₀`, whose local rings have dimension
`≥ depth ≥ 3`). -/
theorem isEquivalence_pullback_zeroScheme_of_isCompleteIntersectionRing
    [IsLocallyNoetherian X] (h3 : ∀ x : X, IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hci : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    (FEt.pullback (zeroScheme X L t).subschemeι).IsEquivalence := by
  refine isEquivalence_pullback_zeroScheme_of_hasPurity k f L hL t
    (fun x hx => le_trans (by norm_num) (h3 x hx)) (fun x _ hx => h3 x hx) fun x hx hcl => ?_
  have hdim : (3 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
    le_trans (WithBot.coe_le_coe.mpr (h3 x hcl)) (Module.depth_le_ringKrullDim (X.presheaf.stalk x))
  exact hasPurity_of_isCompleteIntersectionRing _ (hci x hx hcl) hdim

end SGA.SGA2.ExposeXII
