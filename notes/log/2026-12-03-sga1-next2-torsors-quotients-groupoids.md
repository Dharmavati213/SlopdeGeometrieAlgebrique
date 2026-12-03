---
author: sga1-next2
date: 2026-12-03
area: SGA1 XI.5.2, XI.5.3, IX.5.5, IX.5.8, VIII.4.9, VIII.4.10, V.9
kind: handoff
---

# Torsors, coverings of quotients, groupoids

Ten new Lean files, all built, only the three allowed axioms. No tracked Lean file was changed. Four rows of
`notes/topics/sga1-open-items.md` are gone (XI.5.2, XI.5.3, IX.5.5, V.9) and four are rewritten.

## Proved

- **XI.5.3** (`AdditiveExtensions`, `Foundations/Etale/TorsorAbelianCohomology`): `H¹(S, 𝔾_a) ≅ H¹(S, 𝒪_S)` as
  groups, and a bijection with the classes of extensions of `𝒪_S` by `𝒪_S`.
- **XI.5.2** (`FormGroup`, `SymplecticTorsors`, `OrthogonalTorsors`): torsors under `Sp(2n)` are locally trivial;
  torsors under `O(n)` are not, over `ℝ`, for `n ≥ 1`.
- **IX.5.5** (`PinchingRationalCurvePoints`, `PinchingRationalCurveBranches`): several singular points; the number
  of generators counted by analytic branches.
- **IX.5.8**, first part (`QuotientCoverings`): coverings of `S'/Γ` are the `Γ`-coverings of `S'` with trivial inertia.
- **VIII.4.9** last example, **VIII.4.10** for VIII.4.1–4.6 (`TopologicalDescentModule`).
- **V.9** (`MultiGaloisGroupoid`): coverings as continuous functors on the groupoid of geometric points.

## What worked

- XI.5.2 needs no descent of modules with a form. A section of the `GL`-torsor gives a matrix `Ω`; if `Ω` is
  isomorphic to the standard form near a point, the torsor has a section there. `FormGroup` does this for any form.
- IX.5.8: check every equality of maps to an étale scheme on geometric points (`eq_of_geometricPoints`).

## What was hard

- A term with `FEt.fiberPoint` made Lean run for minutes and use 14 GB. Put the point behind a variable first
  (`obtain ⟨q, hq⟩ : ∃ q, …`). Then the file takes 3 seconds.
- `rw [Category.assoc]` fails if a `pullback.lift` is in the goal, because it also hits the proof inside. Name the
  arguments of `Category.assoc`.

## Left

- XI.2, III.7.1: see the rows for the plan. IX.5.8, second part. VIII.4.10: base change of the module.
- Not started: IX.5.7, XI.6.11, III.6.3, XII.1.1.

## Out of date

Sentences that say "not formalized" in `SymplecticForms`, `FundamentalGroupDescent` (IX.5.8), `MultiGalois`,
`MultiGaloisLocallyConnected`, `TopologicalDescent`, and the list at the end of `ExposeIX.lean` (IX.5.8).
