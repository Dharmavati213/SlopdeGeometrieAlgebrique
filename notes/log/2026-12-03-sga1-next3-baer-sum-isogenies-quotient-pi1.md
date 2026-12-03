---
author: sga1-next3
date: 2026-12-03
area: SGA1 XI.2, IX.5.8, III.7.1
kind: handoff
---

# Baer sum, isogenies, π₁ of a quotient

Twelve new Lean files, all built, only the three allowed axioms. No tracked Lean file was changed. Three rows of
`notes/topics/sga1-open-items.md` are rewritten.

## Proved

- **XI.2** (`PrincipalH1Group`, `BaerSum`): `Ext(A, G) ≅ H¹(A, G) ≅ Hom(π₁(A), G)` as groups, `G` finite commutative.
  The law on `Ext` is the Baer sum; the law on `H¹` is the contracted product.
- **XI.2** (`FiniteExponent`, `IsogenyQuotient`): every isogeny, étale or not, divides some `n_A`.
- **IX.5.8**, second part (`EquivariantCoveringLimits`, `EquivariantCoveringGalois`, `EquivariantFundamentalGroup`,
  `EquivariantExactSequence`, `QuotientFundamentalGroup`, `InertiaSection`): the Galois category, the exact sequence,
  `π₁(S)` as a quotient by the inertia groups, the splitting when `a'` is fixed by `Γ`.
- **III.7.1** in part (`FlatModuleLifting`, `ExtLocallyFree`): flat modules, with `Ext` in place of `H`.

## What worked

- XI.2: no quotient scheme is needed. Both group laws are read on the homomorphism `π₁(A) → G`.
- IX.5.8: limits and colimits of equivariant coverings are those of the coverings. A map over `T γ` is a map from a
  twisted covering, so the action on a limit or colimit comes from the universal property.
- Isogenies: the kernel is killed by `m p^j`, with `m` the number of points (characteristic `p`), or by `m` (Cartier).

## What was hard

- Terms with `FEt.fiberPoint` or the fibre functor make Lean run for minutes. Three cures: put the point behind a
  variable (`generalize`); prove the step for an arbitrary map of finite sets and apply it; give each input of a general
  theorem its exact type in a `have`.

## Left

- The rows III.7.1 and IX.5.8. Not started: VIII.4.10, IX.5.7, XI.6.11, III.6.3, IX.6.1, XII.1.1/1.2, the universes in X,
  II.2.5/2.6, XI.3, X.2.5.
- Next I would do VIII.4.10 (250 lines) and IX.6.1 (400 lines).

## Out of date

Sentences that say "not defined here" or "not covered" in `AbelianVarietyExtensionClasses` (group laws),
`MulNIsogeny` (isogenies that are not étale), `QuotientCoverings` and the list at the end of `ExposeIX.lean` (IX.5.8),
`PicardLifting` (III.7.1).
