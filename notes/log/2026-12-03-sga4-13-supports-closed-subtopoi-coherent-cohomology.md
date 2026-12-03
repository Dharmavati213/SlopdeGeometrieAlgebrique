---
author: sga4-13
date: 2026-12-03
area: SGA4 I III IV V Vbis VI
kind: handoff
---

# SGA 4 I–VI: supports, closed subtopoi, cohomology of coherent objects

14 new files. No tracked Lean file was changed.

## Proved

"Abelian" means: sheaves of abelian groups on a small site.

| Item | File | Difference from SGA |
| --- | --- | --- |
| V 4.4 | `ExposeV/FlasqueModules` | commutative rings, small site |
| V 4.5 | `ExposeV/FlasqueCech`, `FlasqueModules` | one epimorphism; a family is the same as the map from its sum |
| V 4.10 (1) | `ExposeV/FlasqueModules` | `A = ℤ`; recorded from Stacks 01DR |
| V 2.2, 4.11 (1) | `ExposeV/FlasqueLocalization` | abelian |
| V 4.11 (2), 6.3.7, 6.6 (1) | `ExposeV/SupportSheaves` | abelian |
| V 6.4.3 | `ExposeV/SupportSheaves` | abelian; the spectral sequence exists, nothing on functoriality |
| V 4.11.1, 6.5.1, 6.5.2 | `ExposeV/SupportExactSequence` | abelian; 6.5.2 with `R^q (j_* j^*)` |
| V 6.4 (2) | `ExposeV/SupportAssociatedSheaf` | abelian; the values are known for each object, nothing on maps between objects |
| VI 5.1 | `ExposeVI/CohomologyOfCoherentObjects` | for a continuous functor of small sites whose objects go to algebraic coherent objects |
| VI 5.3, 5.4 | `ExposeVI/CohomologyOfCoherentObjects` | small site |
| VI 5.5 in part | `ExposeVI/CohomologyOfCoherentObjects` | the groups `H^q_Z` for one closed part |
| Vbis 4.3.3 c) | `ExposeVbis/FlatDescent` | algebraic spaces, Stacks' étale site; `2`-descent; coefficients `ℤ` |
| Vbis 4.2.1 in part | `ExposeVbis/QuasicoherentDescent` | also locally of finite presentation; algebraic spaces, étale topology; `1`-descent |
| IV 5.3, 5.5 without `f_*`, 5.6 | `ExposeIV/SliceTopoi` | any category with finite limits |
| IV 9.3.3 a), 9.4.1 a) b), 9.4.2, 9.4.3, 9.4.5, 9.4.6 | `ExposeIV/ClosedSubtopoi` | small site; 9.4.6 in the right form, for two opens |
| III 1.7, 1)–5) | `ExposeIII/AlgebraicStructures` | both sites small; 4) for flat `u` |
| I 6.3, 8.7.7: counterexamples | `ExposeI/Counterexamples` | none |

General tool: `Foundations/Cohomology/ExtFilteredColimits`. If `0 → X → Y → Z → 0` is exact, and `Ext^q(X, -)`,
`Ext^q(Y, -)` commute with a filtered colimit, then so does `Ext^q(Z, -)`.

## The three unconfirmed errors

- I 6.3: false as printed. The counterexample `{0 < 1} → point` is now in Lean.
- I 8.7.7 (iii): false as printed. A smaller counterexample than before is in Lean: `E` = sets, `C` = sets with one
  element. `C` is a point, so it has finite colimits. `Ind(C)` is a point too, so it is not `E`.
- VI 1.24, first sentence: false as printed. Checked by hand, not in Lean. See the next section.

## Counterexample to VI 1.24, by hand

Let `X = {p, ∞} ∪ ℕ×ℕ`. The points of `ℕ×ℕ` are open. A neighbourhood of `p` contains all `(n, m)` with `m ≥ f(n)`, for
some function `f`. A neighbourhood of `∞` contains all `(n, m)` with `n ≥ N`, for some `N`.

1. `X` is quasi-compact. One open set around `p` and one around `∞` leave only finitely many points.
2. Every quasi-compact subset `K` of `X` is closed.
   - Suppose `∞` is a limit of `K`, and `∞ ∉ K`. Then `K` has points in infinitely many columns `n`. Choose one point in
     each of them. Neither `p` nor any other point of `K` is a limit of this infinite set. So `K` is not quasi-compact.
   - Suppose `p` is a limit of `K`, and `p ∉ K`. Then some column `n` has infinitely many points of `K`. No point of `K` is
     a limit of them. So `K` is not quasi-compact.
3. So if `V → X` is étale and `V` is quasi-compact, then `V → X` is closed with finite fibres. Such a map is proper. So
   `V ×_X V'` is quasi-compact when `V'` is. This says that the final object of `Top(X)` is coherent.
4. For a finite `S ⊂ ℕ×ℕ`, let `Y_S` be two copies of `X` glued along `S`. It is the sum of `S` and two copies of `X ∖ S`,
   and these are open and closed parts of `X`. So `Y_S` is coherent. The colimit of the `Y_S` is two copies of `X` glued along
   `ℕ×ℕ`.
5. This colimit has a section over `X`: the first copy at `p`, the second copy at `∞`. It comes from no `Y_S`: near `p` it
   would be in the first copy and near `∞` in the second, but these neighbourhoods have infinitely many common points.

So for `C` = coherent objects, `Ind(C) → Top(X)` is not full. A Lean proof needs étalé spaces; I would guess 500 lines.

## Other things I found

- IV 9.4.1 a) and 9.3.3 c), a slip: `i_*` does not keep the empty covering family. It sends the empty object to `U`. In
  Lean: `EpimorphicFamily.map_pushforward` for non-empty families, and `isIso_closedReflection_initial`.
- The row "3.1.1, 3.1.5, 3.1.7" of the notes file was under II. It belongs to Vbis. I moved it.

## How the main proofs go

- V 4.5: suppose that all Čech groups of `F` vanish. Every class in `H¹(K, F)` dies on some `K' → K`, so it is a Čech class, so it
  is zero. For `0 → F → I → Q → 0` with `I` injective, the Čech groups of `Q` vanish too. Then go up in the degree.
- V 4.11 (2): `ℋ⁰_Z = i_* i^!` is right adjoint to the exact functor `i_* i^*`. And `i_* i^* ℤ[X] = ℤ[X]/ℤ[X × U]`.
- VI 5.3: Stacks 07A0 says that cohomology over `X` is cohomology of the site of elements of `X`. Its topos is `E/X`, so it is
  coherent. Then use 5.2. VI 5.1 is Stacks 0H7B.
- IV 9.4.5: for a fixed `G`, the relation "`G` is in the closed complement of `V`" is of local nature in `V` (IV 8.2).

## Left, and what I would do next

- IV 14.6 for abelian sheaves, `0 → j_! j^* F → F → i_* i^* F → 0`: dual to 4.11.1. Test it on injective sheaves.
- V 4.10 (2) and 6.1–6.2 need the adjunction between tensor product and inner `Hom` for abelian sheaves.
- IV 9.3.3 b): use `isIso_of_open_closed`. About 60 lines. IV 9.4.4 needs the open subtopos as an element of `Subtopoi`.
- I 8.8.5: `Comma.isFiltered_of_final` gives the new index category. Building the functor on `J` is the long part.
- VI 1.24 in Lean.
- Not started: V 7–8, VI 6–8, IV 10 and 14, III 5, I 8.12, Vbis 1.2–1.3, 2.3, 3.2.2–3.2.4, 5.
