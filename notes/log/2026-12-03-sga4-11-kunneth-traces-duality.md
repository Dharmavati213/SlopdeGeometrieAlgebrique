---
author: sga4-11
date: 2026-12-03
area: SGA4 X XII XIV XVI XVII XVIII XIX
kind: handoff
---

# SGA 4: the Künneth arrow, traces, and some duality

New files only. No existing Lean file was edited.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| X 4.2, 4.3 | `ExposeX/UpperBoundGabber` | `ℓ` invertible. The hypothesis `hG` is gone, since the name clash was fixed |
| XII 5.3 (first part) | `ExposeXII/VanishingAtPoint` | none |
| XIV 3.3 | `ExposeXIV/HyperplaneSections` | none; `H^q_Y` is an Ext group |
| XVI 3.2 | `ExposeXVI/FibrewiseDenseOpen` | `j` quasi-compact |
| XVI 3.2.1, in part | `ExposeXVI/FibrewiseDenseClopen` | open and closed sets only, not coverings |
| XVII 5.4.2, 5.4.3 | `ExposeXVII/KunnethArrow` | constant commutative ring. The arrow is made by adjunction, not by resolutions. Its target still contains `j_!` of each factor (5.4.2.1 is `nonempty_kunnethIso`) |
| XVII 5.5.23, and 5.5.24 for one complex | `ExposeXVII/TorDimensionResidueFields` | complexes of flat modules are given |
| XVII 6.1.2, 6.1.3, 6.1.4 (ii) | `ExposeXVII/ProperSupport` | abelian sheaves, bounded site; existence only in 6.1.3 |
| XVII 6.2.3, 6.2.5 with (Var 1), (Var 2) | `ExposeXVII/TraceQuasiFinite` | bounded site; the trace is fixed by its stalks. (Var 4) and SGA's uniqueness are missing |
| XVII 6.2.3, 6.2.5, (Var 3) | `ExposeXVII/TraceComposition`, `CanonicalWeight` | the same |
| XVIII 1.1.3 | `ExposeXVIII/TraceSmoothCurve` | smooth connected curve with a given smooth completion |
| XVIII 2.5 | `ExposeXVIII/LinkingParameters` | every noetherian local ring (more general) |
| XVIII 3.1.8 (i), (iii), XVII 6.2.11 | `ExposeXVIII/UpperShriekQuasiFinite` | bounded site; abelian sheaves in (iii) |
| XIX 1.3, the algebra | `ExposeXIX/UnitsAwayFromParameter` | the units of `A[1/x]`; not the Kummer part |

15 modules, 2037 lines. `verify.sh` says AUDITED and shows no clash of these files.

## How the main proofs go

- **Künneth arrow.** Take `Rg_* Rq_*` as target, instead of `R(g ∘ q)_*`. Then no statement about composites is needed, and the
  formal proof is short: projection formula for `g`, base change, projection formula for `q`.
- **XVI 3.2.** The fibres of `X₁ → S₁` are connected and their local rings are domains. So a dense, quasi-compact open part is
  connected: the closures of two disjoint open and closed parts cannot meet. The passage to sheaves uses the base change map of
  the square `(j, 𝟙, j, 𝟙)`. That square is not cartesian, but the repo's criterion only needs it to commute.
- **XVIII 2.5.** No induction on the dimension. Fix a place `k`. By prime avoidance one `x` can stand at place `k` in both
  systems. Do this for every `k`.
- **XVII 5.5.23.** Reduce to the modules `A/p`, by noetherian induction on `p`.

## What was hard

- `LocallyOfFiniteType i` for a closed immersion `i` times out with Stacks imported. Take it from
  `IsFinite.iff_isIntegralHom_and_locallyOfFiniteType`.
- The Künneth map of Stacks for `EtaleCoefficients` needs about 100 modules that were not built. The one for `EtaleModules` was.

## A row that was wrong

XVIII 1.1.2–1.1.5: the Stacks theorem named there is only for curves over finite fields. It does not help.

## Next

- XVII 6.2: (Var 4) and SGA's uniqueness. Needed: for finite `f`, the stalks of `F → f_* f^* F = f_! f^* F` are diagonals.
- XVII 6.2.9, then XVIII 2.2. XVIII 2.6 (from 2.5 by miracle flatness).
- XVIII 3.2.6: Stacks has `EtaleSheafyTraceIsIso`, `TopLowerShriekTrace` and `poincareDualityCore_of_isAlgClosed`.
- Not started: XIII, IX, VII 5.10, VIII §§7 and 9, X §§5 and 6, XIV 1.1 for groups, XV 2.1 and XVI 1.2 for groups.
