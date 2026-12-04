---
author: sga4-25
date: 2026-12-04
area: SGA4 IV VI VII VIII XII XVI XVIII
kind: handoff
---

# SGA 4: small rows of VI, VII, VIII, XII, XVI and XVIII, and maps to a slice (IV 5.12)

16 new files, 3870 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (348 declarations) and lists no name clash.

Some of my files import files of sga4-24 that were not committed yet when I wrote this. Commit both sets together.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| IV 3.4, 4.3.5 | IV `ConnectedTopoi` | 3.4: the isomorphisms are given on inverse images |
| IV 5.2, 5.5.2, 5.10 with its square | IV `InducedMorphisms` | direct images are only "some right adjoint" |
| IV 5.12, 6.7.2; VIII 7.9.2 | IV `MorphismsToSlices` | said in two parts (objects, arrows), not as one equivalence of categories |
| IV 6.7.3 ("conversely"), 6.7.4, 9.7.4 for opens | IV `ConservativePointsOfSlices` | none |
| VI 1.1 (site form), 1.3, 1.5.1 for sites, 1.5.3, 1.6.1 (first sentence), 1.6.2 | VI `QuasiCompactExamples` | 1.6.2: Zariski, étale, fppf, fpqc |
| VI 2.9.2–2.9.4 | VI `PerfectTopoi` | none |
| VI 2.4.5, all cases | VI `SitesOfAlgebraicTopoi` | small sites |
| VI 2.4.7, 2.14 (end), 2.15 | VI `TopologicalSpaces` | 2.14: "union of a directed set of subobjects", not "limit" |
| VI 3.4, 3.5, 3.8 for morphisms of topoi | VI `InducedCoherentMorphisms` | 3.5 without (ii ter), which an older file has |
| VII 2.1; 4.1 (ii), second formula | VII `RepresentedSheaves` | 4.1: the big site of the Stacks library |
| VIII 2.1, 3.11, 3.12, 3.13 b) | VIII `StalkGaloisAction` | 2.1: sheaves in the next universe |
| VIII 4.6, 4.8 | VIII `StrictlyLocalStalk` | sheaves of sets |
| VIII 7.2 (category), 7.6, 7.7, 7.9 a) | VIII `CategoryOfGeometricPoints` | 7.9 a): points of the étale site, not of the topos |
| XII 5.6 | XII `ConnectedComponentsCriterion` | see below |
| XVI 1.6, abelian, for any `X` | XVI `FieldInvarianceAnyScheme` | cohomology is written as maps in the derived category |
| XVIII 1.6.8, any smooth `f` | XVIII `ConnectedNeighbourhoodGeneral` | none |

## A slip in SGA

**XII 5.6.** SGA compares the locally constant functions on `X` and on a subscheme `X₀`. It leaves out "the set of values is finite, or `X₀` is
compact". Where SGA uses it (5.5), `X₀` is quasi-compact. Without it the statement on spaces is false. The counterexample is proved: the natural
numbers in their Stone–Čech compactification, with values in `ℕ`. I did not write it for schemes.

## How the main proofs go

- **VIII 7.9 a).** The strict localization is the limit of the affine étale neighbourhoods (`isLimitAffineEtaleNbhdCone`, already in the repo). A map
  of points gives a cone over this diagram.
- **IV 5.12.** An object `A → X` of `E/X` is the fibre product of `X × A` and of the final object over `X × X`. So a left exact functor on `E/X` is
  determined by its values on the `X × A` and on the diagonal.
- **VI 2.4.7.** Every subobject of `ε(U)` is `ε(V)` for an open `V ⊂ U`.
- **XVIII 1.6.8.** Near each point of `S` use the known case. All the open sets contain the section, so their union has connected fibres.

## What was hard

- Lean often refuses `rw` when a type must be unfolded first (for example `(Over.star X).obj Y`). Give the arrows names with the right type, or write
  the proof as a term (`Eq.trans`, `congrArg`).
- The kernel ran out of time on a proof by `rfl` about maps of points. A proof on elements works.

## Mistakes of mine

- One command in the terminal had a wrong heredoc. It wrote nothing and hung. I stopped it with TaskStop.
- Two names clashed with older files (`IsCoherentTopos.of_equivalence`, `isClopen_connectedComponent_of_finite`). `verify.sh` found them and I
  renamed mine.
- Some checks ran on a file that still had a `sorry`, while I worked on it. None is left.

## Not done

Many rows of size up to 200 in VII–XIX: VII 5.2–5.7; VIII 2.3, 3.13 c), 5.2, 5.3, 6.2, 6.5, 7.1, 8.6, 9.1; all of IX, X, XI, XIII, XIV, XV, XVII; XII
3.1–3.3, 5.1, 5.2; XVI 3.2.1, 3.5; XVIII 1.1.1, 2.3, 3.1.1, 3.1.8. V, the rest of IV, and I–III were not started. I did not try VI 5.1, 5.5 and 9.5:
they need a passage to other sites, V 6.12, and a new proof of Deligne's theorem.

## Next

- **IV 5.11**: apply `MorphismsToSlices` to `E` and to `E'`. Then the first part of IV 9.2.5.
- **VIII 7.9**: move the Stacks theorem `exists_geometricPoint_fiber_iso` to mathlib's étale site. Then 7.9 is complete for points of the site.
- **VII 5.3, 5.6, 5.7**: build the fibred category of étale schemes over the `X_i`. Then VI 8.7.7 (proved) gives 5.7 in SGA's form.
- **XVI 1.6**: compare `Hom(ℤ[-q], F[0])` in `D⁺` with `Sheaf.H F q`.
