---
author: sga3-15
date: 2026-12-03
area: SGA3 XI XII
kind: experience
---

# SGA 3: Borel's theorem on maximal tori, Lie–Kolchin, the fixed point theorem; XII 1.16; XI 3.12 a), 4.4

19 new files, 4,340 lines: 12 in `lean/SGA/Foundations/LinearGroup/`, 5 in `ExposeXII/`, 2 in `ExposeXI/`. No existing Lean file was edited.

## Done

- **Borel's theorem**: `maximalToriConjugateStatement`. The theorems of XII that had it as a hypothesis now hold without it. `WithoutBorelHypothesis` states
  the main ones again.
- **Lie–Kolchin** and **Borel's fixed point theorem** for smooth connected affine groups whose group of points is solvable (`SolvableGroups`). The fixed point
  theorem is for closed sets of the projective space of a representation, not for all complete varieties.
- **XII 1.16**, without "connected fibres" (`CentralTori`).
- **XI 3.12 a)** in a corrected form: one finite type, base `Spec R` (`FiniteSubgroupScheme`). "Affine" is not proved; the scheme is a quotient of an affine
  scheme by a finite group.
- **XI 4.4** for smooth affine `G`, deduced from 4.1 (`AdicLimits`).

## Assessment of Borel's theorem

The plan note says 25,000–50,000 lines for BIBLE. The theorem itself takes 2,276 lines, with a proof that avoids most of BIBLE.

- mathlib has the Nullstellensatz, the transfer argument of Schur–Zassenhaus, and Grassmannians as a functor. A search by name found no flag varieties, no
  Lie–Kolchin and no Borel fixed point theorem in it. Stacks has Grassmannian schemes and towers of flags (`AlgebraicGeometry/FlagTower`), used for Chow
  groups, and finite-dimensional subcoalgebras (used here). A search by name in its group scheme files found nothing on solvable groups.
- IX 3.x and I 5.3.3 (cohomology of tori vanishes) are not needed. Finite subgroups of the tori are enough.

How it goes (`k` is algebraically closed, `Γ = G(k)` is a closed set of matrices):

1. A smallest closed stable cone in `V` is one orbit. Two dominant maps to the same scheme meet, because minimal primes lift to a larger ring
   (`PolynomialMaps`, `ClosedOrbits`). No dimensions, no Chevalley's theorem on constructible sets.
2. A torus fixes a line in this cone: go to a limit along a one-parameter subgroup (`TorusFixedLines`).
3. So each torus is conjugate into the stabilizer of one line. Repeat, always inside `V` (translations by a stable subspace replace the quotient). All tori are
   conjugate into one closed triangular group `H` (`StableFlags`).
4. The unipotent part `N` of `H` has a filtration on which `g ↦ g ^ m` is bijective, if `m` is invertible in `k` (`UnipotentRoots`: powers in characteristic
   `p`, the curve `s ↦ g ^ s` in characteristic 0). So finite groups lift and are conjugate modulo `N` (`DivisibleComplements`, for infinite groups).
5. The points of order `ℓ ^ j` of two tori lie, after conjugation, in one finite commutative group. For large `j` the tori commute (`TorusConjugacy`).
6. Maximal tori that commute are equal (XII 1.14).

A torus of a nilpotent group of matrices is central: go up the upper central series. A power of `x` commutes with the torus, because conjugation by `x` permutes
finitely many weights. The torus is divisible, so the commutators go down the series step by step.

## Lessons

- A check of one file went to 10 GB: compatibilities for the concrete group `D(ℤ ^ r)`. Stated for an abstract group with an isomorphism, it takes seconds.
- `kill` was refused; `TaskStop` on one's own background check is the normal way. `timeout 115` in front of a check avoids the problem.
- Draft a file with the Write tool in its final place, or keep it in the scratch folder until it compiles. Copying over a file that the Write tool made prints
  the whole file again.
- `import Mathlib.LinearAlgebra.Matrix.CharP`, `Mathlib.Tactic.NoncommRing` and `Mathlib.LinearAlgebra.Eigenspace.Minpoly` are not imported by the obvious files.

## Left, easiest first

1. XI 3.12 a): `Q` is affine. It is the quotient of `E` by a finite group; compare with the spectrum of the invariants. Then any base.
2. Connected solvable groups: `G = T · G_u`. In a triangular group, the closure of the points of order `ℓ ^ j` of all tori is a torus.
3. A smooth connected affine group with a central maximal torus is nilpotent (needed for XII 1.0, 4.5, 4.6 and more). Plan: let `B = T · N` in `H`. A regular
   function on `Γ` which is right invariant under `B` is constant. Then `Z_i(B) ⊆ Z_i(Γ)` for all `i`, with the conjugation representations, and so `Γ` is
   nilpotent. The missing step is "constant": the orbit of a pair (line, function) is closed, because a proper closed subset of something that is algebraic over
   a domain does not dominate it. About 600–900 lines.
4. XII 4.4 (reductive centre over a field) needs the quotients of VI_A and 7.1.1.
5. Not started from the task list: XI 3.6, 3.9, 4.3, 4.6, 5.9 as an open subgroup of `Aut(H)`; XII 1.6, 1.11, 2.1–2.2 for groups, 4.4–4.11, 5–9; and all
   items of the points (3)–(6) of the list.
