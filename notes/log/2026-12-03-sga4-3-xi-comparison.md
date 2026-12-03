---
author: sga4-3
date: 2026-12-03
area: SGA4 I V Vbis VI VIII XI, Foundations/Topology, Foundations/CommAlg
kind: handoff
---

# SGA 4: the open-items list, and XI 4.4 (étale against classical cohomology)

All 31 files below build through `lk`, with no new name clash. `#print axioms` on the main theorems gives only
`propext`, `Classical.choice`, `Quot.sound`. Nothing is in a barrel.

## The list

`notes/topics/sga4-open-items.md` has one row per open item, about 340 rows and 253,000 guessed lines. Four reading
agents made it without running Lean. I checked by hand only the rows marked "false".

## Proved in XI

| Item | Declaration | Difference from SGA |
| --- | --- | --- |
| 4.3 (i) | `GrauertRemmert.connectedSpace_iff` | SGA 1 XII.2.4 under a new name |
| 4.3 (ii) | `bijective_map_schemePointsFunctor` | only finite étale schemes; false as printed |
| 4.3 (iii) | `isEquivalence_schemePointsFunctor` | SGA 1 XII.5.1 under a new name |
| 4.4 (ii) | `isEffaceable_locConst` | says that classes vanish étale locally, not `R^q ε_* F = 0` |
| 4.4 (iii) | `comparison_bijective`; constant `M`: `constantComparison_bijective`, `artinComparisonAt` | none but those below |
| 4.5 | `exists_kill_ext_locConst` | the class is in `Ext^q(ℤ[U(ℂ)], F)`, which is `H^q(U(ℂ), F)` |

Everywhere: schemes are in universe 0; `X(ℂ)` is the space of complex points, not the site `X_cl`.
`isIso_constantToDirectImage` (`M → ε_* M` is an isomorphism) holds for every abelian group `M`.

## How the proof differs from SGA

SGA fibres `X` by good curves (XI 3.3). I project along two generic lines: near a point, `X` is finite étale over an
open part of a line bundle over affine space. The fibres are finite coverings of `ℂ` minus points, so they have no
cohomology above degree 1. This avoids smooth compactifications. The Leray spectral sequence is replaced by a
two-row argument on single classes.

## What was hard

- In `Type 1` Lean gets stuck on `1 =?= max 1 ?u`. State lemmas in a generic universe `u`, then set `u = 1`.
- `rw` often fails with sheaf types. Use `refine (lemma).trans ?_`, or `have` with the full type.
- Heavy algebra structures time out. Prove the lemma for plain rings and pass every argument.

## Other items

I 6.4, I 2.10, Vbis 4.1.3–4.1.5 and VI 1.2 are proved. V 3.1 (first part) is proved for constant rings. VIII 4.6 is proved
on Stacks' site, without its last sentence (`Γ` commutes with colimits).

## Left

- XI 4.4 (i), XI 2.1, XI 4.0–4.2, and XI 4.3 (ii) for separated étale schemes.
- Nearly all of the "cheap" rows of the other exposés, among them all of IX, VII and XII.

## Next

XI 4.4 (i): locally constant sheaves on both sides are finite coverings, and 4.3 (iii) matches these. Then the rows
marked "cheap:" with a Stacks tag.
