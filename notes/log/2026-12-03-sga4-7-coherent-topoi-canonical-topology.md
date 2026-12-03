---
author: sga4-7
date: 2026-12-03
area: SGA4 I III IV VI
kind: handoff
---

# SGA 4 I–VI: coherent topoi, the canonical topology, glued topoi

18 new files, 538 declarations. From now on a topos can be any category `E` with `[IsTopos E]`
(`ExposeIV/EpimorphicFamilies`). It is the class form of `IsGrothendieckTopos`. It also holds for `E/X`.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| VI 1.3, 1.4, 1.5.1–1.5.3 | `ExposeVI/QuasiCompactInTopos` | 1.5.3 without the size of the set |
| VI 1.7.1, 1.9.2, 1.9.3, 1.10–1.12, 1.15–1.19, 1.20.2, 1.25.1 | `ExposeVI/CoherentInTopos` | 1.15 in the right form (see below) |
| VI 2.1.2, 2.1.3, 2.2, 2.2.1, 2.3, 2.4.1–2.4.6, 2.5–2.8.1 | `ExposeVI/AlgebraicTopoi` | 2.4.5 with generating classes, not sites |
| VI 2.1, 2.1.1, 2.1.2, 2.4.1 | `ExposeVI/SitesOfCoherentTopoi` | small sites |
| VI 3.1, 3.2, 3.4–3.8 | `ExposeVI/CoherentMorphisms` | 3.4, 3.5: for the inverse image functors |
| VI 3.3 | `ExposeVI/CoherentSiteMorphisms` | small sites |
| VI 1.23 | `ExposeVI/FilteredColimits` | said with elements |
| VI 1.30–1.32, 2.10–2.14 | `ExposeVI/NoetherianTopoi` | 2.14 without `Ind` |
| IV 1.2 (iii), 1.2.1, 1.4, 1.6 (iii), 1.7 | `ExposeIV/CanonicalTopology` | 1.7: objects of both topoi in one universe |
| IV 6.5 a), 6.5.1; 6.7.3 "conversely" | `ExposeIV/EnoughPoints` | small sites; 6.7.3 from Stacks |
| IV 8.2, 8.4.2, 8.4.4, 8.5.1, 8.5.2 | `ExposeIV/LocalNature` | 8.2 for a topos, not a site |
| IV 9.1.2 c), 9.1.3, 9.1.5 | `ExposeIV/SubtopoiLattice` | small site |
| IV 9.5.4 b), 9.5.5, the functors of 9.5.8 | `ExposeIV/GluedTopoi` | none |
| III 1.2, 1.4, 1.6, 1.9.3, 3.3–3.6.1, 4.1 | `ExposeIII/InducedTopologies` | 1.2 (iii) for one arrow; 1.4, 3.5, 3.6: small |
| I 6.5 (i) ⇔ (ii), 6.5.2 | `ExposeI/DiscreteFibrations` | none |

Tools: `Foundations/Topos/ConservativeExactness` (Giraud's conditions tested on two functors) and
`Foundations/Topos/LocallyPresentable` (every topos is locally presentable).

## What I found wrong

- VI 1.15: "a sum is coherent iff its terms are" needs "all but finitely many terms are empty". An infinite set is a
  sum of points. It is not quasi-compact.

## How the main proofs go

- IV 1.4, sheaves of any size: a section `σ` over a sum `A` gives the relation "the two pullbacks of `σ` agree" on `A`.
  This relation is a sheaf of small sets. So it is representable. Then divide by it. No larger universe is needed.
- IV 9.5.4 b): the triples have two functors to the two topoi. The functors keep limits and colimits and detect
  isomorphisms together. So Giraud's conditions pass over.

## Left, and what I would do next

- Not started: the V and Vbis rows, I 8, I 9, IV 10–14, IV 9.4.
- IV 9.6 and VI 1.24–1.26, 2.9 need `Ind` and `Pro`. mathlib has `IsIndObject` and filtered colimits of ind-objects. It has
  no `Ind(f)`. Define `Ind(f)` first (I 8.6).
- VI 5.2: easier now. `IsCoherent` objects are the covering set that Stacks 0GN3 asks for.

## Assessment of VI 6–8 and Vbis 2–3 (only a look, no Lean)

- VI 6: short. mathlib has `IsFibered` and fractions.
- VI 7–8: the base `I` is general. Stacks has `Δ` and strict systems only. First job: the total site of a
  pseudofunctor `I → sites`. After that 7.4 is one long file, and 8.2 needs the 2-category of topoi. 3000 lines or more.
- Vbis 2–3: Stacks has simplicial sites. The definitions 2.2.2–2.2.6 are cheap on them. 3.1–3.3 need maps in two
  simplicial directions. I would not start before VI 7.
