---
author: sga4-5
date: 2026-12-03
area: SGA4 VI VII VIII IX XVI XVII XVIII
kind: handoff
---

# SGA 4: Künneth formula, top degree of `Rf_!`, and cheap rows

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| VI 1.3, 1.4 "if" | `ExposeVI/FiniteCoverings` | in a topos of sheaves; 1.4 without empty summands |
| VII 5.13 | `ExposeVII/DirectImageLimits` | none |
| VIII 6.6 | `ExposeVIII/Supports` | none (these are definitions, with their properties) |
| VIII 8.1, 8.2 | `ExposeVIII/FiniteDescent` | `f` finite, not integral; 8.1 starts on page one |
| IX 2.7, 2.7.1 "if" | `ExposeIX/Presentations` | presentations on the bounded étale site; modules: `Λ` commutative, noetherian |
| IX 2.13 (i) | `ExposeIX/SpecializationMaps` | `X` locally noetherian; sets and modules; bounded étale site |
| XVI 2.3, 2.5 | `ExposeXVI/ConnectedBase` | 2.3 for complexes; 2.5 for `f` smooth, sheaves of modules |
| XVII 3.2.2, 5.1.8, 5.1.8.1, 5.1.17, 5.2.3, 5.2.4, 5.2.7 (iii) | `ExposeXVII/CompactSupportComplexes` | constant ring; 5.1.8 in part; 5.1.8.1 over a field |
| XVII 5.2.8.1 | `ExposeXVII/CohomologicalDimension` | constant commutative ring in which some `m > 0` is zero |
| XVII 5.2.10 | `ExposeXVII/TorDimension` | the same |
| XVII 5.4.3 (Künneth) | `ExposeXVII/Kunneth` | the same; the two sides are isomorphic, but we do not say that SGA's arrow is the isomorphism |
| XVIII 2.1, 2.7.2, 3.1.7 | `ExposeXVIII/TopDegree` | the same ring; modules instead of torsion sheaves |
| XVIII 3.1.1 | `ExposeXVIII/TorsionSheavesAsLimits` | abelian sheaves; the category of ind-objects is not formed |

## How the main proofs go

- Künneth: cut `X' × Y' → X × Y` into two steps through `X' × Y`. At each step use base change and the projection formula.
- Bound `2d` (XVII 5.2.8.1): on one geometric fibre we may choose the compactification. Take the closure: it has the same
  dimension. Then use the bound for proper morphisms.
- Top degree (XVIII 2.7): a general lemma, `nonempty_homology_top_iso`. If `F` raises degrees by at most `N` and `K` lives in
  degrees `≤ b`, then `H^{b+N}(F K) = H^N(F(H^b K))`.

## What was hard

- With Stacks imported, some simple instance searches time out: `QuasiSeparated f` from `IsSeparated f`, and "the map to the
  scheme-theoretic image is dominant". Naming the instance helps.
- The same universe problem as before (`u + 1 =?= max (u + 1) ?v`). Name the instance and give it priority 10000.

## Left, and what I would do next

- XVII 5.4.2: show that SGA's Künneth arrow is our isomorphism.
- XVIII 2.8–2.9 (the trace map). The bound `2d` it needs is there now.
- V 0.4: a short proof by long exact sequences. The other cheap rows of I–V are untouched; most of their Stacks modules are
  built.
- IX for sheaves of groups, XII 5.1 (ii), VIII §§7, 9, X upper bounds: not started.
