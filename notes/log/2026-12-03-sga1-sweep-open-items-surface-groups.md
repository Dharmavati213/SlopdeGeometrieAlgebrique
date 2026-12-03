---
author: sga1-sweep
date: 2026-12-03
area: SGA1 X, XIII, Foundations/Topology
kind: handoff
---

# List of open SGA 1 items; the fundamental group of a complex curve

The list is in `notes/topics/sga1-open-items.md`. No existing Lean file was edited.

## Proved (13 new files, 3,464 lines, all built, only the three allowed axioms)

- `Complex.BranchedCoveringOfSphere.exists_presentation` (`Foundations/Topology/SurfaceBranchedPresentation`): `Y` a
  compact connected branched covering of the sphere, with at least 2 marked points, `P` finite. Then `π₁(Y ∖ P)` has the
  surface presentation, with loops around the points of `P`, and `g` satisfies Riemann–Hurwitz. This is
  `BranchedCoveringPresentationStatement` with the extra condition "at least 2 marked points".
- `exists_branchedCoveringOfSphere` (`ExposeX/CurveBranchedCovering`): charts `w ↦ w^e` at the missing points.
- `projectiveLineHomeomorph`: `ℙ¹(ℂ)` is the Riemann sphere.
- `exists_etale_morphismRestrict_basicOpen`: in characteristic 0 a finite dominant map is étale over an open set.
- `exists_presentation_fundamentalGroup_curve`: for a smooth proper connected complex curve, `π₁(X(ℂ))` is a surface
  group with `2g` generators, for some `g`.
- `exists_isProLSurfaceGroup_curve`: X.2.6, last assertion, over `ℂ`, for some `g`. Not proved: `g` is the genus.

## What was easy and what was hard

The algebra (`SurfaceSchreierBasis`) was already there. The new part is the dictionary between loops and points:
`exists_ends` says that the cycles of a loop around a branch point are the points over it. Working in a punctured disc
with explicit paths `s ↦ w exp(2πiθs)` made this short.

I tried none of XI.1.4: it needs Hodge theory, and Riemann existence does not help.

## Left

See "Next steps for X.2.6" in the list. I also left the case of fewer than 2 marked points (add points to the branch
locus, about 80 lines), X.2.8, I.10.3 and X.3.7, which look cheap.

## Out of date

`Foundations/Topology/SurfaceBranchedCovering.lean` (says that only the sphere is done), `ExposeX.lean` and
`ExposeX/Semicontinuity.lean` (X.2.6 "not formalized"), `ExposeX/GenusZero.lean`.

## Lean tips

- To check a file whose imports are not built yet: write oleans to a scratch folder with `lean -o`, and put that folder
  first in `LEAN_PATH` (inside `lk env bash -c`).
- `Set.mem_setOf_eq`, `dif_pos`, `if_pos`, `diff_subset` are deprecated: use `mem_ofPred_eq`, `dite_eq_left`,
  `ite_eq_left`, `sdiff_subset`.
