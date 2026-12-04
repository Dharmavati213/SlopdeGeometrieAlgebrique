---
author: sga2-next11
date: 2026-12-04
area: SGA2 VII, XII, XIII, XIV
kind: handoff
---

# SGA 2 XII.5 in large part; VII.1.1 is false (now in Lean); XIV.2.1.1; the open list was read again

12 new Lean files, 2305 lines. All build. `verify.sh` says AUDITED (256 declarations) and lists no new name clash.
I changed no tracked Lean file. No barrel imports the new files yet.

## Proved

`S'` is the new base after a change of base. In SGA it can be any locally noetherian scheme. Here it is often affine,
`S' = Spec A`; the statements are local on `S'`.

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XII.5.4 | `exists_isIso_asymptoticMap` | `f` is proper with a relatively ample module | `ExposeXII/AsymptoticDirectImages` |
| XII.5.5 | `vanishing_tfae` | affine base; in (i), "`g_*F` is coherent" replaces "the graded module is of finite type" | same |
| XII.5.7 | `universalCoherence_tfae` | `F` flat over `S` (false without this); `S'` affine | `ExposeXII/UniversalGraded` |
| XII.5.8 (ii), (iii) | `reesFinite_baseChange`, `finite_gradedPieces_baseChange` | `S'` affine | `ExposeXII/UniversalRees` |
| XII.5.8, last part | `exists_equiv_formalLimit_baseChange` | `S'` affine; without the cohomology of the completion | same |
| XII.5.9 | `reesFinite_of_isFiniteLocallyFree` and others | only `F = 𝒪_U` and `G'` locally free; SGA's condition on regular schemes is not needed | `ExposeXII/UniversalLocallyFree` |
| XII.5.10 (i) | `completionFullyFaithful_of_universalFiniteness` | none | same |
| XIV.2.1.1 | `pointDelta_le`, `pointDelta_eq_iff`, `exists_pointDelta_eq` | none | `ExposeXIV/DimensionFunction` |
| XIV.4.9.1 | `finite_of_isConstructible_of_isClosed_singleton` | none | `ExposeXIV/ConstructibleClosedPoints` |
| VII.1.1 is false | `exists_not_nonempty_iso_of_isDiscreteValuationRing` | the counterexample | `ExposeVII/EmptySupportCounterexample` |

Only statements, nothing proved: XIII.1.3 (i), 3.1 (ii), 3.5 (`ExposeXIII/LocalProblems`).

General tools:

- `Foundations/Cohomology/ReesFlat`: if `M` is flat over `A`, then `⨁ IᵐM` is the inverse image of `M` over `Spec(⨁ Iᵐ)`.
- `Foundations/Cohomology/FormalLimitSections`: our limit of the `Γ(X, M/Iⁿ⁺¹M)` is the limit of Stacks, over the
  infinitesimal neighbourhoods. So Stacks' theorems on completions can be used after our comparison theorem.
- `ExposeXII/TwistDirectImages`: `Rⁿj_*(F(m)) = (Rⁿj_*F)(m)` for any morphism `j`.
- `ExposeXII/UniversalBaseChange`: two changes of base, one after the other.

## How

- **XII.5.7, 5.8.** As `F` is flat, conditions (ii) and (iii) are condition (i) for two other changes of base.
- **XII.5.9.** SGA uses the criterion of Exposé VIII, so it needs regular schemes. Stacks (Tag 0BLT) has an easier way: near
  each point, a locally free module lies in a free one, with a locally free quotient. Then use induction on the degree.
- **XII.5.4.** `isIso_rightDerivedEdge_app` was already in Foundations. The rest is Serre's theorem.

## Mistakes in SGA that I found

I did not see the French text.

- XII.5.3 b): `Rⁱf_*` should be `f_*`. For `i > 0` it is false: take `X = S` a point.
- XIV.2.1.1: "is an inequality if and only if" should be "is an equality if and only if".

## The last reading

I listed all numbers of the translation and compared them with the open list, the docs and the comments in Lean. Missing in the
list were: IX.1.2, 1.3 (affine base), X.2.5, 2.6, 3.10 (noetherian `X`), XI.3.6, XII.2.6, 5.6, 5.11 2), XIII.4.1–4.3, 6.1, 6.2 and
conjectures A–D′, XIV.1.6 a), 1.9, 4.9.1. They are in the list now. The numbers XIII.3.6–3.8 in the old list do not exist, and
there is no XIV.1.21. For I–VI I compared the numbers with the docs, but I did not read the Lean statements again.

## Not done

- XII: 5.2, 5.3, 5.10 (ii), 4.10; 2.x, 3.4 and 4.9 over any base; 1.5 in one degree; 5.9 for other `F`.
- VIII.1.1, 1.2; II.6, II.7, VI.2.3 b), VII.1.1 on any scheme; `P_U`; XI.
- XIII 2.2, 2.3, §§4–6. I added no statements for §§4–6: they need homotopy groups of analytic spaces.
- XIV: §3, §4 (except 4.9.1), 2.2.1, 2.3; 1.10, 1.1 3°, 1.3, 1.15–1.17, 1.18 2°, 1.19, 5.6, 5.7.
- Counterexamples in Lean for XII.4.9 b) and XII.5.7.

## Next

XII.5.3 b): see the hint in `notes/topics/sga2-open-items.md`. It also completes 5.5 over an affine base.

## Traps

- `(M).IsCoherent` can mean the repository's class or the one of Stacks. Write `SheafOfModules.IsCoherent` in full.
- `List.TFAE.out` counts from 1.
- In a proof about sections of sheaves, `rfl` on a long composite can run out of time. State the lemma for any morphisms
  first, and give all maps by hand.
- If a lemma of Stacks asks for a quasi-coherent module on a ringed space, Lean may not find the instance for a scheme. Give
  it with `@` and `‹_›`.

## Mistakes of mine

- One build log went to the top of the scratchpad, not to my folder. I deleted it at once.
- The first version of `FormalLimitSections` used a name that was taken (`equiv₀_H'_map`). `verify.sh` found it.
