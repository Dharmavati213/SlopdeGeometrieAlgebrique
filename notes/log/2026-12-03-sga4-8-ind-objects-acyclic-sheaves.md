---
author: sga4-8
date: 2026-12-03
area: SGA4 I IV V VI
kind: handoff
---

# SGA 4: ind-objects, topoi as `Ind` of coherent objects, acyclic sheaves

18 new files, 4555 lines, 485 declarations. The audit passes. No tracked Lean file was changed.

## Proved

"Abelian" means: sheaves of abelian groups, not modules. Section V is for small sites.

| Item | File | Difference from SGA |
| --- | --- | --- |
| I 8.2.5, 8.4.4, 8.6.1–8.6.5 | `ExposeI/IndFunctors` | 8.6.2: if `f_!` exists |
| I 8.7.1–8.7.7 | `ExposeI/IndFunctors` | 8.7.7 without (iii), which is false |
| I 8.8.1, 8.8.2, 8.9.2, 8.9.7, 8.9.8 | `ExposeI/IndFunctors` | 8.9.7: finite *admissible* categories |
| I 8.11.1–8.11.5 | `ExposeI/IndFunctors`, `ProAdjoints` | 8.11.4: `C` has finite colimits |
| I 8.10.14, 8.13.2–8.13.4 | `ExposeI/ProAdjoints` | mathlib's accessible and locally presentable categories |
| IV 9.6 | `ExposeIV/GluingSheaf` | the sheaf condition is written for each `X` |
| VI 1.24–1.26, 2.9, 2.14 | `ExposeVI/CoherentIndObjects` | 1.24 needs generators; 2.9: see "Left" |
| VI 5.2 | `ExposeVI/CohomologyFilteredColimits` | the topos of a small site |
| V 4.2, 4.3 | `ExposeV/AcyclicSheaves` | abelian |
| V 4.1, 4.6, 4.7, 4.9 (1) (2), 5.2 | `ExposeV/FlasqueSheaves` | abelian; morphisms of sites |
| V 3.2, 3.4, 5.3.2 | `ExposeV/SpectralSequences` | abelian; they exist, not functorial |
| V 6.3.1, 6.5.4, 6.6 (1) | `ExposeV/ClosedSupports` | abelian; the groups, not the sheaves |

General tools: `Foundations/Ind/` (8 files) and `Foundations/Cohomology/ExtAdjunction`.

## What I found wrong in SGA

- I 8.7.7 (iii) is false. Take `C` = finite sets and `E` = presheaves on `C`. All of (iii) holds. But the empty presheaf
  is not a filtered colimit of objects of `C`. Condition (iii bis) is right.
- VI 1.24: "fully faithful" comes before the condition that `E` has enough quasi-compact objects. The proof needs it.

## How the main proofs go

- `Ind(f)`: an object of `C` is finitely presentable in `Ind C`. So Stacks 0FWY extends any functor from `C` to `Ind C`,
  in one way only. Every formula is then checked on `C`.
- Acyclic sheaves: let `L ⊣ R` with `L` exact. If `Ext^q(L G, F) = 0` for all `G` in a generating class, then
  `Ext^q(N, R F) = Ext^q(L N, F)` for all `N`. With `L` = sheafification this gives V 4.3. With `L` = inverse image it
  gives 4.9 and 5.2.
- V 4.7 is SGA's proof: glue two copies of `X` along `Y`.
- VI 5.2: the coherent sheaves are the covering set that Stacks 0GN3 asks for.

## Left, and what I would do next

- I 8.8.5 (finite categories without loops are admissible): add one object at a time. mathlib knows when a `Comma`
  category is filtered. Then 8.9.7 is complete. I 8.12 is untouched.
- VI 2.9, (i) ⇒ (ii), locally coherent case: are coherent objects stable under fibre products there? SGA calls it
  trivial. I only see it when `E` is algebraic.
- VI 5.3: 5.2 on the slice. It needs the topos of the site of elements.
- V 4.5: from 07A1, about 150 lines. V 4.4, 4.10, 4.11 (2), 5.4, and the sheaves `ℋ^q_Z` come next.
- Not started: V 7 (`HR_p`), V 8, Vbis, IV 9.4, IV 10–14, the other rows of IV 3–7, VI 6–8, III 3.x.
- Stacks has tags of the form `sga "4 V 4.10"`, about 6000 for SGA 4. Search them before you prove anything.
