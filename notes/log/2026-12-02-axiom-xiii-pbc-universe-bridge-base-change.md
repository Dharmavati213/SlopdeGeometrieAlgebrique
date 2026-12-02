---
author: axiom-xiii-pbc
date: 2026-12-02
area: SGA1 XIII §1, Foundations/Etale
kind: experience
---

# Proper and integral base change for sheaves of sets, from Axiom's Stacks library

## What is proved

The two SGA 4 inputs of XIII §1 that were `…Statement`s, for étale sheaves of sets with values in
`Type u` (the repo's setting), over every base:

- `SGA.SGA1.ExposeXIII.integralBaseChangeStatement : IntegralBaseChangeStatement` (SGA 4 VIII 5.6)
  and `isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom` (XIII 1.9, sets, dimension
  `≤ 0`, no hypothesis), in `lean/SGA/SGA1/ExposeXIII/IntegralBaseChange.lean`.
- `SGA.SGA1.ExposeXIII.properBaseChangeStatement : ProperBaseChangeStatement` (XIII 1.4, sets,
  every `Y`), `isCohomologicallyProperLEZero_of_isProper` and
  `IsCohomologicallyProperLEZero.comp_isProper` (XIII 1.8, sets, dimension `≤ 0`, every base), in
  `lean/SGA/SGA1/ExposeXIII/ProperBaseChangeGeneral.lean`.

The mathematics is Stacks 0EYP and 0A3U, proved in the Stacks library for sheaves with values in
`Type (u + 1)`. Foundations files (mathlib namespaces):

- `Foundations/Etale/UniverseLift.lean`: the bridge. `Scheme.etaleSheafULift`,
  `Scheme.isIso_etalePullbackULiftMate_app` (the canonical map `L'(ULift F) ⟶ ULift(f^* F)` is an
  isomorphism for every left adjoint `L'` of `f_*` on `Type (u + 1)` sheaves) and
  `Scheme.isIso_etaleBaseChangeMap_app_iff_ulift` (the base change map of `F` is an isomorphism
  iff the one of `ULift F` is, for any left adjoints).
- `Foundations/Etale/StacksComparison.lean`: Stacks' `smallEtaleBaseChange` is
  `Scheme.Etale.pullback` (`rfl`), its 2-cell of direct images is
  `Scheme.etalePushforwardSuccComparison`, and
  `Scheme.isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange`: the repo's base change map of
  `F` is an isomorphism iff `Stacks.EtaleCohomology.smallEtaleSetBaseChange` is one on `ULift F`.
  Any Stacks base change theorem for sheaves of sets on mathlib's site transfers with this one
  lemma.
- `Foundations/Etale/IntegralBaseChange.lean`: `Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom`.
- `Foundations/Etale/ProperBaseChange.lean`: `Scheme.isIso_etaleBaseChangeMap_of_isProper`.

## What was hard, and what made it short

- **The canonical comparison, not just some isomorphism.** Stacks has
  `Functor.sheafPullbackULiftIso` (an isomorphism `G^s F ⋙ ULift ≅ G^s (F ⋙ ULift)`), but the
  mate calculus needs the *canonical* map (the mate of the identity of direct images) to be an
  isomorphism. Checking that `sheafPullbackULiftIso` is that mate means chasing units through
  `leftAdjointUniq`, `lanCompIsoOfPreserves` and sheafification. It is not needed:
  `CategoryTheory.isIso_mateEquiv_symm_app_of_essImage` shows that the canonical map is an
  isomorphism as soon as `L'(ULift F)` is isomorphic to *some* `ULift G`, because `ULift` is fully
  faithful and composing with the canonical map is the composite of the two adjunction
  bijections. So any object-level isomorphism is enough.
- **Pointwise Kan extensions exist only on the affine subsite.** `Y.Etale` is not essentially
  small, so `sheafPullbackULiftIso` is applied to `Scheme.Etale.affinePullback f`, and `L'` is
  compared with it through the equivalence `Sh(Y_aff) ≌ Sh(Y_ét)` in universe `u + 1`
  (mathlib's dense-subsite instance works there).
- **Kernel time.** Statements that mix `Stacks.EtaleCohomology.smallEtaleBaseChange` with
  `Scheme.Etale.pullback` are fine for the elaborator but a single `rfl`/`change`/`exact` across
  a whole 2-cell made the kernel time out. What works: small `rfl` lemmas for one definition at
  a time (`smallEtalePushforwardCompIso_eq`), then `rw` with them. `simp` on such goals also
  times out; use `simp only` with the five `Iso`/`eqToHom` lemmas.
- **`eqToHom` between pushforwards along equal morphisms**: `subst` in a lemma with a variable
  equation (`etalePushforwardSucc_eqToHom_app_hom_app`, `Etale.eqToHom_pullback_obj_left_fst`),
  and pass the equation explicitly to `rw` (simp does not find the instance).
- **Bounded sites** (0EYP is stated on `SmallEtale.topology B X` of a `BigEtaleSite`): the
  transfer to mathlib's site is Stacks'
  `SmallEtale.isIso_mateEquiv_symm_unboundedBaseChangeMate_of_isIso`, which is stated for
  arbitrary left adjoints, so it composes directly with the universe bridge.
  `exists_bigEtaleSite_square` is in a module outside the prebuilt set; its four-line proof
  (`BigEtaleSite.ofSet`) is redone as `Scheme.exists_bigEtaleSite_contains`.

## Two traps when an SGA file imports Stacks modules

- `open Scheme (etalePushforward)` after `open AlgebraicGeometry` fails with "ambiguous identifier
  `etalePushforward`, possible interpretations: [Scheme.etalePushforward, Scheme.etalePushforward]"
  once enough of Stacks is imported: there is then a root namespace `Scheme` too, and both
  resolve to the same constant. Write `open AlgebraicGeometry.Scheme (…)`. Every SGA file with
  `open Scheme (…)` will hit this when it starts importing Stacks.
- Inside `namespace AlgebraicGeometry…`, `smallEtaleBaseChange` means
  `AlgebraicGeometry.smallEtaleBaseChange` (bounded sites, takes a `BigEtaleSite`) as soon as that
  is imported, even with `open Stacks.EtaleCohomology`: the enclosing namespace wins over `open`.
  The error only shows up when the import set grows. Write `Stacks.EtaleCohomology.…` in full.

## Working without the Stacks oleans

The background Stacks build took hours. To compile drafts I ran `lean -o` on the two
mathlib-only Stacks modules into the scratchpad and used a symlink tree as `LEAN_PATH` (Lean
resolves a module in the first search-path entry that has its top-level directory, so the
private oleans must sit in one tree with the real ones). Deep Stacks theorems were replaced by
local copies of their statements with `sorry` in throwaway test files. Nothing under `.lake` was
touched.

## State of verification (05:15, before the Stacks build finished)

All six new files compile with `lean` (no warnings; `#print axioms` gives only `propext`,
`Classical.choice`, `Quot.sound` for `integralBaseChangeStatement`, `properBaseChangeStatement` and
the 1.8/1.9 corollaries). Of the ~5000 Stacks modules they import, 26 had not yet been built by the
background job and were compiled from their unmodified sources into the scratchpad; the
coordinator's `lake build` at integration is the first check against lake's own oleans. No name
clash with Stacks showed up for these import sets.

`Foundations/Etale/ProperBaseChange.lean` imports `…ProperPushforwardBaseChangeTheorem` and
`…StrictHenselizationSections` and applies them, instead of importing
`…ProperPushforwardBaseChangeUnconditional` and citing
`isIso_smallEtaleSetBaseChange_of_isProper` (Stacks 0A3U, which is that one-line application):
the latter module also holds 0A4B and pulls in about 130 modules of derived categories of abelian
sheaves (several minutes each). To cite 0A3U by name, change the import and replace the term by
`Stacks.EtaleCohomology.isIso_smallEtaleSetBaseChange_of_isProper f g h f' hsq`; that variant was
not compiled.

## Left

- Sheaves of groups and stacks in XIII 1.4, 1.7–1.9 (dimension `≤ 0` for groups, `≤ 1`): nothing
  in Stacks; unchanged.
- The same bridge gives SGA 4 XV 4.1 in base-change form from Stacks 0EYS
  (`isIso_smallEtaleSetBaseChange_of_flat_geometricallyReduced`): one more file like
  `Foundations/Etale/ProperBaseChange.lean`; it gives
  `Scheme.Hom.IsUniversallyZeroAcyclicBaseChange` for flat, locally finitely presented,
  geometrically reduced morphisms (its definition is literally that base change map).
- `Foundations/Etale/GabberProper.lean`'s `ProperHenselianSectionsStatement` is still stated and
  proved for noetherian `A`; the non-noetherian case is Stacks 0A3S, on global sections
  (`globalSectionsSmallEtaleInverseImageComparison`), and would need the bridge for
  `etaleSectionsRestrict`. Not needed any more for XIII 1.4.
