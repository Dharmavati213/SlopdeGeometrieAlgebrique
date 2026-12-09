---
author: axiom-xiii42
date: 2026-12-04
area: SGA1 XIII §4
kind: handoff
---

# XIII 4.4, third part, for a flat `Z`, over any base

Four new files, all build. Two in `lean/SGA/Foundations/Limits/`, two in `lean/SGA/SGA1/ExposeXIII/`. No existing Lean file was edited. I deleted
the 4.4 row of `notes/topics/sga1-open-items.md`: every part of 4.4 is now proved over any base. The module list is in the scratchpad:
`axiom-xiii42/modules.txt`.

## What is proved

| Result | Main theorem | File |
| --- | --- | --- |
| 4.4, third part, as SGA states it: `Z` proper, flat, of finite presentation, with geometrically reduced and connected fibres; any connected base | `isProLExact_restrict_of_isProper_of_flat` | `ExposeXIII/NormalCrossingsExactFlat` |
| EGA IV 11.2.6: flatness comes down to a finite stage of a limit (from Stacks 04AI) | `Scheme.limitDescends_flat` | `Foundations/Limits/PropertiesLimitFlat` |
| the fibre of a base change is geometrically reduced iff the fibre below it is | `geometricallyReduced_fiberToSpecResidueField_iff_of_isPullback` | `Foundations/Limits/GeometricallyReducedFibreModel` |
| a proper flat model has geometrically reduced fibres over an open set that contains the image of the limit (Stacks 0C0E) | `exists_geometricallyReduced_restrict` | same |
| a divisor with normal crossings in a proper flat scheme comes from a noetherian base | `exists_normalCrossings_flatNoetherianModel` | `ExposeXIII/NormalCrossingsFlatModel` |

**Differences with SGA.** The geometric points have values in separably closed fields (SGA: algebraically closed); this is more general.
"Separable fibres" is `GeometricallyReduced`. No mistake in SGA.

## How it works

The proof is the one of the smooth case (`isProLExact_restrict_of_isProper_of_smooth`). Smoothness was used only to make the noetherian model
locally `0`-acyclic. A flat model with geometrically reduced fibres is locally `0`-acyclic too (`isLocallyZeroAcyclic_of_flat`). So:

1. Flatness comes down to a stage (Stacks 04AI, already in Stacks as `exists_flat_baseChange_of_limitBaseChange`; I only restated it).
2. Geometrically reduced fibres do not come down directly. Instead: at the stage, the points with a geometrically reduced fibre form an open set
   `O` (Stacks 0C0E, `isOpen_geometricallyReduced_fiber`). Every point of the limit lands in `O`, because its fibre is the fibre at the stage
   after a field extension. Then shrink the base to `O`.
3. The rest is a copy of the smooth proof with "flat, finite presentation, geometrically reduced" in place of "smooth"
   (`HasFlatNoetherianModels`, `isEtaleLocallyConstructible_pushforward_of_isQuotient_of_flat`).

## Rows checked

I checked the rows of groups (2)–(4) of my task (2.1.6 second sequence, 4.5.2 twisted, 2.11 counterexample, 2.12 universes, appendix II, 4.6,
the stack rows, 3.1 2) and 3.5) against the Lean files by grep. None is proved under another name; the rows are right.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 2.8 without "smooth" | the new tools give the case where `g` is flat with geometrically reduced fibres; for a general locally `0`-acyclic `g`, local `0`-acyclicity at a stage is still missing | 200 + open |
| 4.7.4 without "flat", "retrocompact" | as in the 4.7 row | 600 |
| 5.3, the group | an absolute notion of tame covering and its Galois category (the 2.1.3 one is relative to `S`); then the Kummer tower | 300 |
| groups (2)–(4) of the task | not started; the plans in the rows hold | — |

## Lean lessons

- With many Stacks modules in scope, Lean could not find `QuasiSeparated f` from `IsProper f` in time, even with 1,000,000 heartbeats in a long
  proof. Two fixes: give it by hand, `IsSeparated.instQuasiSeparated (f := f)`; and keep long proofs in a file with few imports. The same proof
  that timed out builds at once in `NormalCrossingsFlatModel`, which imports only two modules.
- Do not pipe `lk build` into `head`: it can stop the build early. Filter with `grep -v` and end with `tail`.
- `Over.homMk qj` with the default proof failed ("No goals to be solved"). Pass the proof: `Over.homMk qj (Category.comp_id qj)`.
- The field of the class `Surjective` (schemes) is `surj`, not `surjective`.
