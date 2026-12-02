---
author: axiom-ix6
date: 2026-12-02
area: SGA1 IX.6.5, IX.6.6
kind: experience
---

# IX.6.5 and IX.6.6: the necessity is proved; both statements are reduced to their sufficiency

Follow-up of `2026-12-02-axiom-ix6-stein-factorization-ix66.md`.

## What is proved

New file `lean/SGA/SGA1/ExposeIX/LocalProperDescentNecessity.lean` (built with `lake build`, no
linter warnings, standard axioms only; not in the barrel).

- `localProperDescent_necessity`, `localProperDescent_mp`: the direction `⇒` of
  `LocalProperDescentStatement` (IX.6.5), over any base, using only that `f` has geometrically
  connected fibres.
- `localProperDescentStatement_of_sufficiency`: `LocalProperDescentStatement` follows from its
  direction `⇐`.
- `steinFactorizationLocalIso_necessity`, `steinFactorizationLocalIsoStatement_of_sufficiency`:
  the same for IX.6.6 (`SteinFactorizationLocalIsoStatement`).
- `localProperDescent_iff_of_completeLocal`: the equivalence of IX.6.5 for `S = Spec R` complete
  noetherian local, `s` the closed point, `f_* 𝒪_X = 𝒪_S` and geometrically connected fibres.
- `geometricallyConnected_of_isIso_app`: `f` proper, `S` locally noetherian, `f_* 𝒪_X = 𝒪_S` ⇒
  geometrically connected fibres (Stacks 03H0).
- Tools: `exists_iso_pullback_pullback` and `exists_iso_fiber_pullback_snd` (the fibre of
  `T ×_S X` at `s` is `T_s ×_{κ(s)} X_s`), `range_pullback_map_of_isOpenImmersion`,
  `isFinite_of_etale_of_isAffine` (affine and étale over a field ⇒ finite),
  `isAffine_of_subsingleton`, `subsingleton_of_isPreconnected_of_discreteTopology`.

## How the necessity goes

Given `X'₁ ≅ S'₁ ×_S X` with `S'₁ = T` étale: the fibre `t⁻¹(s)` is discrete (étale ⇒ locally
quasi-finite ⇒ `IsLocallyArtinian` fibre), so there is an affine open `T°` of `T` meeting it in
the single point `τ₀` under `F'₁`. Then `T° ×_S X ⟶ X'` is an open immersion, its fibre at `s` is
`T°_s ×_{κ(s)} X_s` with `T°_s` a one-point scheme, finite étale over `κ(s)`; it is connected
(geometric connectedness of `f`), open in `X'_s`, and contains `F'₁` because `F'₁ ⟶ t⁻¹(s)` is
constant. Shrinking `T` to `T°` avoids opens of opens and gives `W` as the preimage of an open of
`X'`, so that `exists_iso_fiber_of_isOpenImmersion` applies.

## What is still missing for `LocalProperDescentStatement`

Only the sufficiency, i.e. items 1 and 3 of the previous entry, untouched in this round:

1. IX.6.6, sufficiency over a locally noetherian base: the reduction to `Spec 𝒪̂_{S,s}` (base
   change of the data with Stacks 03GY, transport of the hypotheses to the closed fibre, descent of
   "π étale at s'" and "isomorphism near s'"). The complete local case is
   `exists_opens_isIso_steinComparisonOver_of_completeLocal`.
2. IX.6.5 from IX.6.6: the case `S` locally noetherian, `f_* 𝒪_X = 𝒪_S` is
   `exists_iso_pullback_of_steinFactorizationLocalIsoStatement`. Missing: the reduction to
   `f_* 𝒪_X = 𝒪_S` (Stein factorization `X ⟶ T ⟶ S` of `f`; `T ⟶ S` is finite, surjective,
   radicial; IX.4.10 to bring étale `T`-schemes down to `S`), and the reduction of `f`, `p`, `x'`
   and the hypotheses to a noetherian base (`spreadingOutStatement`, `properLimitStatement`,
   EGA IV 9.7.7 for the geometric connectedness, as in `ProperDescentGeneralModel.lean`).

## Traps

- `HasAffineProperty.iff_of_isAffine (P := @IsFinite)` needs
  `set_option backward.isDefEq.respectTransparency false in` to find its instance, but that option
  makes `Module.Finite.of_quasiFinite` time out in instance search: put the two steps in two
  lemmas.
- With `open MorphismProperty`, write `@AlgebraicGeometry.IsFinite`.
- `MorphismProperty.RespectsIso @GeometricallyConnected` is not an instance; use
  `MorphismProperty.of_isPullback` with `IsPullback.of_horiz_isIso`.
