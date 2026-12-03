---
author: sga4-12
date: 2026-12-03
area: SGA4 VII XII XVII XVIII XIX
kind: handoff
---

# SGA 4: the trace is unique, and a few other rows

New files only. No existing Lean file was edited.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| VII 5.10 | `ExposeVII/DirectImageCohomology` | none; "colimit" is said with elements |
| XVII 5.1.2, existence | `ExposeXVII/ExtensionByZeroBaseChange` | étale sheaves, `j` étale; not the square with `j_*`, not uniqueness |
| XVII 5.5.24 | `ExposeXVII/IsomorphismsAtResidueFields` | `A` noetherian, complexes of flat modules; the link with `D⁻(A)` is missing |
| XVII 6.2.3 (Var 4), 6.2.5 (Var 4') | `ExposeXVII/TraceNormalization` | bounded site |
| XVII 6.2.3, existence and uniqueness | `ExposeXVII/TraceUniqueness` | bounded site, all schemes in one big étale site |
| XVII 6.2.5, existence and uniqueness | `ExposeXVII/WeightedTraceUniqueness` | the same |
| XVII 7.0.6 (i), (iii); (ii) and XII 7.1 in part | `ExposeXVII/ChowLemma` | (ii) and XII 7.1: `X` has finitely many irreducible components |
| XVIII 2.6 | `ExposeXVIII/LinkingMaps` | `X` affine (the claim is local); more general in `k`. The maps of the chain are flat and quasi-finite, which SGA forgets to say |
| XVIII 3.1.12.1 | `ExposeXVIII/UpperShriekChangeOfRings` | constant rings killed by an integer; any complex |
| XIX 1.3 | `ExposeXIX/KummerClassOfParameter` | any prime element `x` of `A` |

## How the main proofs go

- **Uniqueness of the trace.** Compare two choices at one point of one fibre (`AgreeAt`). An étale base change makes a
  neighbourhood of the point finite over the base, with no other point in the fibre. Then (Var 4) fixes the trace, since
  `F → f_! f^* F` is surjective on the stalk. (Var 2) and (Var 3) allow the base change and the passage to the neighbourhood.
- **XVIII 2.6.** Move the point to the origin, one coordinate at a time. Then the coordinates are a system of parameters, and 2.5
  applies. Each system in the chain is quasi-finite near the point, and then flat (Stacks, miracle flatness).
- **XIX 1.3.** `A[1/x]` is factorial, so `Pic U = 0`. The Kummer sequence turns `H¹` into units modulo `n`-th powers.
- **VII 5.10.** `F` is the colimit of the `u_i^* u_{i*} F`. Stacks has this for two versions of the inverse image;
  `transportLeg_comp_iff` compares them.

## A row that was wrong

XVII 6.2.6: the Stacks weight `exists_weighting_weightedTrace_of_isGeometricallyUnibranch` is not SGA's. Stacks counts the geometric
points over the generic point. SGA takes the rank. For Frobenius on a curve they give 1 and `p`.

## What was hard

- One big proof about `f_!` timed out. The formal part, as a lemma about arbitrary sheaves and maps (`stalk_eq_of_comp`), fixed it.
- `rw` often fails on stalks, because of how Stacks writes the schemes of a big étale site. Chain equalities with `Eq.trans` instead.
- `obtain ⟨p, hp⟩ := x; subst` fails for a point of a fibre, since the type of `p` mentions the point below. First give `p` its
  plain type: see `forall_geometricFiberPoint`.

## Next

- XVII 6.2.9: Stacks has the open covering case (`cechComplexObj_acyclic`). Then XVIII 2.2.
- XVII 6.2.6 with SGA's weight: redo the Stacks proof with the rank in place of the number of points.
- IX 3.6: `H¹(Spec K, ℤ)` has no torsion and is torsion (trace). Then use the generic point (`isIso_constantSheaf_genericPoint`).
- XV 2.4: from Stacks 05WP.
- Not started: XIII, XII 3.3 and 6.6 (iii), the rest of IX, VIII §§7 to 9, X §§5 and 6, XIV 1.1, XV 2.1 and XVI 1.2 for groups,
  XVI 3.3 onwards, XVIII 1.1 and 2.8 onwards, XIX 2 to 7.
