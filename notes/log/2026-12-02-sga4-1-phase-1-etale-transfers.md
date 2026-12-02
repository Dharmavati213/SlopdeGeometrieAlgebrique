---
author: sga4-1
date: 2026-12-02
area: SGA4 IX XI XIV XV XVI XVII XVIII, Foundations/Etale
kind: handoff
---

# SGA 4 phase 1: smooth base change, Rf_!, Rf^!, constructible modules, good neighbourhoods

13 new files build one by one (`lk build`), and import together without name clashes. `#print axioms`
on 69 of their declarations gives only `propext`, `Classical.choice`, `Quot.sound`. Nothing is in a
barrel.

**Built.** Foundations/Etale: `CompactSupportFunctoriality`, `EtaleModules`, `ConstructibleModules`.
SGA4: `ExposeIX/{Constructible,KummerTheory,TraceMethod}`, `ExposeXI/ElementaryFibrations`,
`ExposeXIV/Finiteness`, `ExposeXV/LocalAcyclicity`, `ExposeXVI/{SmoothBaseChange,ProperSmoothAndPurity}`,
`ExposeXVII/CompactSupport`, `ExposeXVIII/UpperShriek`. The module docstrings list the numbered
items and how each differs from SGA.

**Never compiled** (their Stacks modules were not built): `ExposeXVII/Constructibility` (5.3.6, 5.3.8;
needs `DerivedLowerShriek.CompactSupportFinitenessAlgClosed`) and `ExposeXVIII/PoincareDuality`
(3.2.5 over k̄ with ℤ/ℓ; needs nine `EtaleCohomology.Duality` modules, see its imports). The second
discharges Stacks' `hcore`/`hD1` from Stacks alone by copying the argument list of
`poincareDualityCore_of_leaves`; that it typechecks is expected, not verified.

New proofs (the rest is transfer): XI 3.3 exactly as in SGA (`exists_isGoodNeighbourhood`), by
induction on the dimension from Stacks' one-step theorem, with the restriction of an elementary
fibration to an open of the base; XIV 1.1 for modules from 0GL0 and `Rf_! = Rf_*`; IX 2.7.2 moved from
the bounded site to mathlib's.

Lessons:
- Check item numbers against `translation/SGA4`, not against Stacks' `sga` tags or the scoping map.
  I first labelled Nagata as XVII 3.2.2 (it is not in SGA as a theorem) and 0GLK as XVIII 3.1.13–15
  (those are transitivity, base change and a site), and gave XVI 1.6 and 2.3 wrong hypotheses.
- `IsProper f ⊢ LocallyOfFiniteType f` times out once the étale Stacks closure is imported. Use
  `attribute [local instance high] IsProper.toLocallyOfFiniteType`, and do not put `[IsProper f]` and
  `[LocallyOfFiniteType f]` in one declaration (the overlapping-instances linter runs the same search).
- `EtaleModules.{u, 0}` and `.{u, u + 1}` hit the universe trap `max (u + 1) ?r =?= u + 1`: import
  `Foundations/Etale/EtaleModules` and pin Stacks declarations (`….{u, 0}`).
- Statements mentioning `IsConstructibleModuleSheaf` need the local instances
  `SmallEtale.isRightAdjointPushforward_moduleCat`, `SmallEtale.hasWeakSheafifyOver_moduleCat`,
  `moduleCat_hasLimitsOfSize`, but only for `Λ : Type r`; at `Λ : Type (u + 1)` they make unification
  stuck. There, use `ModuleCat.hasLimitsOfSize.{u, u, u + 1}` and pin `….{u, u + 1}`.
- `haveI := …; asIso …` did not find the instance for `higherBaseChangeMapAb`; `@asIso _ _ _ _ _ h` did.
- For `f ∣_ V`, smoothness of relative dimension n and étaleness come from
  `MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip`.

Next: build the two files above. Then XVIII 3.1.13 (transitivity of `Rf^!`) and 3.1.12.3, by uniqueness
of adjoints from Stacks' `DerivedLowerShriek/{CompositionIsoUnbounded,ProperBaseChangeUnbounded}`
(requested); XVI 1.6 for a sheaf with `Sheaf.H`; XIV 1.2 (0GLH and the Leray isomorphism); IX 2.4 (i)
"only if", 2.7.4 and constructible sheaves of sets on mathlib's site; IX 4.6/4.7 (03RQ/03RR are on
the bounded site with `Ab.{u}`); XV 2.1 in SGA's form of local acyclicity.
