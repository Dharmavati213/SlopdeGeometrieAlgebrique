---
author: sga2-next14
date: 2026-12-04
area: SGA2 I, II, III, IV, VI
kind: handoff
---

# SGA 2 II.6 and VI.2.3 on any scheme; the open rows of I.1 and I.2; a counterexample to IV.4.7

16 new Lean files, 2867 lines. All build. `verify.sh` says AUDITED (419 declarations) and lists no new name clash.
I changed no tracked Lean file. No barrel imports the new files yet.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| I (1), and after 2.1 | `gammaFamily`, `cohomologyWithSupportsClosedIso` | none | `ExposeI/FamilyOfSupports` |
| I.1.2, for the functor `i_!` of 1.3 | `lowerShriekToPushforward_injective`, `range_lowerShriekToPushforward` | none | `ExposeI/LowerShriekSubsheaf` |
| I (5), (14) | `upperShriekSectionsIso`, `nestedSupportedSectionsIso` | none | `ExposeI/NestedSupportedSections` |
| I.2.2, any `V` | `locallyClosedExcisionIso` | none | `ExposeI/LocallyClosedExcision` |
| I.2.4, locally closed `Z` | `cohomologyPresheafTraceIso` | gives the values of the presheaf; its restriction maps are not compared | same |
| I.2.2, (20), (21), (21 bis), 2.5 as cohomological functors | `excisionDeltaIso` and four others | in (20), `Hⁿ(Z, -)` is the derived functor of the sections | `ExposeI/CohomologicalFunctors` |
| II.6 a) | `nonempty_isColimit_localCohomologyCocone` | `φ` is not compared with the map through `f_*f⁻¹𝒪_X` | `ExposeVI/LocalCohomologyColimit` |
| II.6 b) | `nonempty_isColimit_globalLocalCohomologyCocone` | the same; `Hⁱ_Y(X, G)` is derived on modules | `ExposeVI/GlobalSupportedExtIso` |
| III, remark after 3.7 | `componentsMeet_of_depth_eq_dim` | none | `ExposeVII/LocalEquationsVanishing` |
| III, remark after 3.12 | `isZero_schemeLocalCohomology_of_local_equations` | none (`Y` given locally by `m` equations) | same |
| IV.4.1, 4.7 b), c) | `exists_dualizing_not_iso` | counterexample, for every noetherian local domain that is not a field | `ExposeIV/UnsupportedDualizingCounterexample` |
| VI.1.3, VI.1.4 (`θ`) as cohomological functors | `extExcisionDeltaIso`, `extTensorDeltaIso` | in `G` only | `ExposeVI/CohomologicalFunctorsExt` |
| VI.2.3 a) | `nonempty_isColimit_schemeClosedExtCocone` | the system starts with `F/J⁰F = 0` | `ExposeVI/SupportedExtColimitGlobal` |
| VI.2.3 b) | `nonempty_isColimit_globalExtCocone` | the same; the groups are derived functors of global sections. The isomorphisms with the groups `Ext` are given for each `n`, not for the transition maps | `ExposeVI/GlobalSupportedExtIso` |

General tools:

- `FilteredDerivedFunctors`: derived functors of a system of functors, and their limit (`isColimitDerivedCocone`).
- `derivedDeltaFunctor` (in `CohomologicalFunctors`): derived functors with connecting maps. An isomorphism in degree `0` extends to all
  degrees. Use it for every "isomorphism of cohomological functors".
- `IdealPowerSystem`: the system `JⁿF`.
- `isZero_of_forall_exists_restrict`: a module is zero if it is zero on charts.

## How

- **VI.2.3 a).** From `0 → JⁿF → F → F/JⁿF → 0` one sees: the claim says that the sheaves `ℰxtⁱ_Y(JⁿF, G)` vanish in the limit. This is local.
  On an affine scheme, embed `G` in the sheaf of an injective module and shift degrees. In degree `0` it is elementary.
- **VI.2.3 b), II.7.** On a noetherian space a limit of flasque sheaves is flasque, and sections commute with the limit. So one can take
  global sections of the limit of the sheaves `ℋom(JⁿF, Γ_Y I)`, where `I` is an injective resolution of `G`.

## Not done

- I: 1.7, 2.6, 2.8 and (25), 2.10, (30)–(32). II.5. III.3.12 (other remarks), 3.13. IV and V: all rows. VI.1.2, 1.4.1, 1.4.3, 1.6, 1.9.
- VII.1.1 on any scheme. The row now says what is missing. IX to XIV: nothing. XI.3.7.1 is longer than the row said; I corrected the size.
- The slips V (12), VI.1.7 and VII.1.6: I did not check them again.

## Traps

- A functor `J ⥤ X.Modules` written with `{ obj := …, map := … }` inside a statement costs many GB. Give it a name.
- A proof by `rfl` about submodules of sheaves (`homOfLE`) can take the kernel more than its time limit. Use `cancel_mono` with the
  inclusion.
- A check that dies with `timeout` prints nothing. An empty output is not a success: build the file, or use `time`.
- There are two `idealPowerMultiple` in Stacks. The one in `Stacks.Algebraization` is used here.

## Mistake of mine

One check grew to 11.7 GB before I looked at it. I stopped it with TaskStop and split the proof. Nothing was lost.
