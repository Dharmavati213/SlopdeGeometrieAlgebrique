---
author: axiom-ix6
date: 2026-12-02
area: SGA1 IX.6.5, IX.6.6, IX.6.12, X.3.10, X.2.14
kind: experience
---

# IX.6.6 over a complete local base, IX.6.12, X.3.10 in genus 0; IX.6.5 is still open

## What is proved

- **IX.6.6 over a complete local base**, `lean/SGA/SGA1/ExposeIX/SteinFactorizationCompleteLocal.lean`
  and `SteinFactorizationLocalIso.lean`. `R` complete noetherian local, `f : X ⟶ Spec R` proper with
  `f_* 𝒪_X = 𝒪_S`, `p : X' ⟶ X` proper, Stein factorization `X' ⟶ S' ⟶ S` = mathlib's relative
  normalization `(p ≫ f).toNormalization`, `(p ≫ f).fromNormalization`.
  - `etale_fromNormalization_and_isIso_steinComparison_iff`: `S'` étale over `S` and
    `X' ≅ S' ×_S X` iff `X'` is étale over `X` along the closed fibre and the closed fibre is a
    geometrically trivial covering of `X_s` (SGA's case "`X'` connected").
  - `exists_opens_isIso_steinComparisonOver_of_completeLocal`: sufficiency at any point `s'` of `S'`
    over the closed point, with `U'` the clopen component of `s'`.
  - Steps, reusable: `etale_of_forall_closedPoint` (étale along the closed fibre ⇒ étale, over a
    local base), `exists_iso_pullback_of_isGeometricallyTrivial_closedFibre` (`X' ≅ T ×_S X`),
    `isIso_normalizationDesc_of_iso_pullback` (Stein factorization of `T ×_S X ⟶ S` is `T`, by
    flat base change), `isIso_normalizationDesc_morphismRestrict` (Stein factorization of
    `h'⁻¹(U')` for `U'` clopen).
- **IX.6.6 stated**: `SteinFactorizationLocalIsoStatement` (`SteinFactorizationLocalIso.lean`), with
  `steinComparisonOver f p U' : X'|_{U'} ⟶ U' ×_S X`.
- **IX.6.6 ⇒ IX.6.5 (sufficiency)** for `S` locally noetherian and `f_* 𝒪_X = 𝒪_S`:
  `exists_iso_pullback_of_steinFactorizationLocalIsoStatement`; unconditional over a complete
  local base at the closed point: `exists_iso_pullback_of_completeLocal`. The topological input is
  `connectedComponentIn_preimage_eq_preimage_toNormalization` (components of `X'_s` = fibres of
  `X' ⟶ S'`), from Stacks 03H0 (`geometricallyConnected_toNormalization`,
  `isFinite_fromNormalization`).
- **IX.6.12** for `X'` proper over `X` (an étale covering `Y` of `X`), `S` locally noetherian,
  `lean/SGA/SGA1/ExposeIX/GeometricallyTrivialLocus.lean`: the locus of geometrically trivial
  fibres is open (`isOpen_setOf_isGeometricallyTrivial`); over a noetherian base IX.6.7–6.8 and
  IX.6.11 need only the closed points (`mem_essImage_iff_forall_isClosed_isGeometricallyTrivial`,
  `ker_autMap_eq_geometricFibres_isClosed`). No Stein factorization: an action over an open `V`
  (`IsLocalAct`) is an action over `V ⟶ S` (`exists_isActAt_ι_of_isLocalAct`), and an action over
  `t : T ⟶ S` makes `Y ×_S T` come from `T` (`mem_essImage_of_isActAt`, new; the converse of
  `exists_isActAt_of_mem_essImage`).
- **X.3.10 for `g = 0`**, `lean/SGA/SGA1/ExposeX/GenusZero.lean`:
  `subsingleton_etaleFundamentalGroup_of_genus_eq_zero` (π₁ trivial at every separably closed base
  point) and `subsingleton_primeToQuotient_of_genus_eq_zero`, from Stacks'
  `subsingleton_etaleFundamentalGroup_of_genus_eq_zero` and the π₁ dictionary.
- **X.2.14**, only the sentence "`R ≅ κ⟦T⟧`": `nonempty_ringEquiv_powerSeries_of_charP`
  (`lean/SGA/SGA1/ExposeX/EqualCharacteristicDVR.lean`, Stacks' Cohen structure theorem).

All five files compile without errors or linter warnings and were built with `lake build`; only
the three standard axioms. They are not in the barrels.

## What is not proved, and exactly what is missing

`LocalProperDescentStatement` (IX.6.5) and `SteinFactorizationLocalIsoStatement` (IX.6.6) are open.

1. **IX.6.6, reduction to a complete local base** (SGA: "the conclusion is invariant under the
   base change `Spec 𝒪̂_s ⟶ S`"). Needed, with `c : Spec 𝒪̂_{S,s} ⟶ S`:
   - the base-changed data `X̂, X̂', p̂` and `(p̂ ≫ f̂).normalization ≅ S' ×_S Spec 𝒪̂` (Stacks 03GY:
     `Stacks.SteinFactorization.normalizationPullbackIso`, instance `isIso_normalizationPullback`;
     `f̂_* 𝒪 = 𝒪` is `Stacks.AlgebraicGeometry.isIso_c_of_isPullback_of_flat`);
   - transport of the hypotheses to the closed fibre of `X̂'` (the fibres over `s` and over the
     closed point of `𝒪̂` agree; the point of `S' ×_S Spec 𝒪̂` over `s'` is unique);
   - descent of the conclusion: (b) "`π` étale at `s'`" from "`π̂` étale at `ŝ'`" (flatness of
     `𝒪_{S,s} → 𝒪_{S',s'}` by faithfully flat descent along `𝒪_{S',s'} → 𝒪_{Ŝ',ŝ'}`, unramifiedness
     on the fibre, then `Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat`; the repo has only the
     ascent `Algebra.IsEtaleAt.baseChange`); (a) "`X' ⟶ S' ×_S X` is an isomorphism near `s'`":
     either fpqc descent of isomorphisms plus spreading out from `Spec 𝒪_{S',s'}`, or, after (b),
     `c` is finite étale over a neighbourhood and of degree 1 on the fibre
     (`isIso_of_forall_geometricFiberCard_eq_one`, `Foundations/Limits/GeometricFiberCardIso.lean`).
   I estimate 1000–1500 lines; nothing mathematical is missing.
2. **IX.6.6, necessity**: elementary (`X'|_{U'} ≅ U' ×_S X` with `U'` étale; the fibre of `U'` at `s`
   is discrete, `W` is the part over `s'`), about 300 lines of fibre-product bookkeeping. Only the
   whole-`S'` form is proved (`mem_essImage_of_isIso_steinComparison`).
3. **IX.6.5 from IX.6.6**: the necessity (same as 2); the reduction to `f_* 𝒪_X = 𝒪_S` by the Stein
   factorization `X ⟶ T ⟶ S` of `f` (`T ⟶ S` finite, surjective, radicial; IX.4.10); the reduction
   to a noetherian base (EGA IV 8, as in `ProperDescentGeneral*.lean`).
4. IX.6.12 for `X'` étale and not proper over `X` (constructibility), and for a Jacobson base.
5. X.3.10 for `g ≥ 1`; Tamagawa's theorem in X.2.14; IX.5.1 (disconnected), IX.5.3–5.5, 5.7 (not
   attempted: no short route, nothing in Stacks).

## What was hard

- Choosing the statement of IX.6.6 so that IX.6.5 follows formally: "isomorphism over `U'`" is
  `IsIso (steinComparisonOver f p U')` with target `pullback (U'.ι ≫ π) f`, which is literally the
  `e : U ≅ pullback t f` of `LocalProperDescentStatement`.
- `rw` fails with "motive is not type correct" as soon as `Scheme.Hom.fiber` and `pullback` forms of
  the same object meet (`fiberMap` is a `pullback.map` between `Scheme.Hom.fiber`s). Prove the
  pullback statement for an arbitrary `g : T ⟶ S` (`exists_iso_pullback_of_isOpenImmersion`) and
  instantiate, or use term-mode `congrArg`.
- `let g := S.fromSpecResidueField s` in a proof blocks `simp`/`rw` (the goal has the unfolded
  term). Do not `let`-bind morphisms that occur in types.
- `Set (pullback h g)` elaborates `pullback` in `Type`; write `Set (pullback h g : Scheme.{u})`.
- Pullback lemmas need `set_option backward.isDefEq.respectTransparency false in`, as elsewhere.

## Stacks modules requested through the queue

`StacksFrontier.AlgebraicGeometry.FundamentalGroup.GenusZeroSimplyConnected`,
`…MoreMorphisms.SteinFactorization.{Noetherian,ConnectedFibres,Proper,ProperFlatGeomReduced,SecondFactorFiniteEtale}`,
`StacksFrontier.RingTheory.DiscreteValuationRing.EqualCharacteristicStructure`. All built.

## Next

Item 1 above, starting with the ring lemma "étale at a prime descends along a flat base change"
and the uniqueness of the point of `S' ×_S Spec 𝒪̂_{S,s}` over `s'`.
