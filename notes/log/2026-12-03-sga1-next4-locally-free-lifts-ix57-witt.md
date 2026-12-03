---
author: sga1-next4
date: 2026-12-03
area: SGA1 III.7.1, VIII.4.10, IX.5.7, XI.6.11, XII.3.1
kind: handoff
---

# Lifts of locally free sheaves, IX.5.7, Witt vectors, reduced morphisms

Nine new Lean files, all built, only the three allowed axioms. No tracked Lean file was changed. In
`notes/topics/sga1-open-items.md` the row VIII.4.10 is gone; III.7.1, IX.5.7, XI.6.11 and XII.3.1 are rewritten.

## Proved

- **VIII.4.10**, all of it (`FullFlatModule`, `FlatModuleDescent`): 4.7, 4.8, the first two assertions of 1.10, 3.3, 3.5.
- **III.7.1** (`ExtTensorPushforward`, `LocallyFreeLifting`): the obstruction in `H²(X₀, 𝒢)` and the principal
  homogeneous space under `H¹(X₀, 𝒢)`, for locally free sheaves of finite type.
- **IX.5.7** in universe 0 (`FundamentalGroupFP`, `FinitePresentationCharZero`).
- **XI.6.11** (`ArtinSchreierWittAlgebra`, `ArtinSchreierWitt`): the exact sequence for `ℤ/pⁿ` and `W_n`.
- **XII.3.1 (vi)** for separated schemes (`MorphismComparisonReduced`).

## What worked

- VIII.4.10: do not pull back the sheaf `F`. Put the condition on charts `Spec S → Spec R`. Then base change and descent
  are about rings. Going down needs no localization: reduce to a domain, take a minimal prime of the annihilator of `M`.
- IX.5.7: no presentation of `π₁` has to be found. Take the group of the nerve of a finite good cover. It is finitely
  presented, and `π₁` is a retract of it, by the groupoid form of van Kampen's theorem.
- III.7.1: a flat lift is an extension of quasi-coherent modules, hence quasi-coherent. Then everything is affine. `H^n`
  on `X₀` comes from the projection formula and the cohomology of affine direct images, both in Stacks.

## What was hard

- `Ext` over `(idThickening i hi).X` and over `X.toRingedSpace` have the same zero, but the elaborator needs 90 s to see
  it. The kernel needs no time. The local tactic `kernel_exact` in `LocallyFreeLifting` leaves the check to the kernel.
- Give the universe levels of `HasExt` by hand (`.{u, u + 1, u + 1}`). Without them instance search takes 17 s.
- `E : X.Modules` and `E : Mod X` are the same type, but instances are found only for the spelling they were stated for.

## Left

- Not started: IX.6.1 (counterexample), universes in X, XII.1.1/1.2, III.6.3, II.2.5/2.6, XI.3, X.2.5.
- XII.3.1 (v): needs `R₁` and `S₂` of the fibres at generizations (EGA IV 12.1.6).
- III.7.1: the other form of `𝒢` for `X` flat over `S`.
- XI.6.11: `H¹(S, (ℤ/pⁿ)_S) ≅ Hom(π₁(S), ℤ/pⁿ)`. The sections of `(ℤ/pⁿ)_S` are computed only over domains.
- Next I would do the third part of XI.6.11 (copy `ArtinSchreierScheme`), then XII.3.1 (v).

## Out of date

Sentences that say "not done", "not formalized" or "not covered" in `FlatModuleLifting` and `PicardLifting` (III.7.1),
`TopologicalDescent` and `TopologicalDescentModule` (VIII.4.10), `MorphismComparisonFibres` (XII.3.1 (vi)).
