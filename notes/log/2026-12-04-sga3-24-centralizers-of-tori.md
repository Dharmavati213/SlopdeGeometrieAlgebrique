---
author: sga3-24
date: 2026-12-04
area: SGA3 XIX
kind: experience
---

# SGA 3: the unipotent radical of the centralizer of a torus (XIX 1.3.1, 1.6.2 (i))

7 new files, about 2,900 lines: 6 in `lean/SGA/Foundations/LinearGroup/`, 1 in `lean/SGA/SGA3/ExposeXIX/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

`k` is algebraically closed. Groups are closed irreducible groups of matrices, or smooth connected affine group schemes.

- **XIX 1.3.1, for matrices** (`TorusCentralizerRadical`): let `S` be a torus inside a maximal torus, and `R` a connected solvable group of unipotent elements that is normal in the
  centralizer of `S`. Then `R` lies in a closed connected normal unipotent subgroup of the whole group.
- **XIX 1.3.1 and 1.6.2 (i), on rational points** (`ExposeXIX/CentralizerReductive`): such a group of points lies in a smooth connected unipotent normal subgroup scheme of `G`. If `G`
  is reductive, it is trivial.
- Tools that others can use:
  - both factors of a matrix in the big cell are in the group (`BigCellProducts`);
  - rational representations: duals, tori are diagonal, limits along one-parameter subgroups, closed orbits, subquotients (`RationalRepresentations`);
  - orbits of unipotent groups on closed sets are closed (Kostant–Rosenlicht, `ClosedUnipotentOrbits`);
  - near a point fixed by a torus, a closed orbit is one orbit of the lower matrices (`ClosedOrbitTori`).

## How it goes

1. Take a simple representation and a closed orbit `Z` in it. Pick a point `y` of `Z` that the maximal torus `T` fixes, of largest weight for a one-parameter subgroup `λ`.
2. The big cell of `λ` shows that the points of `Z` with the same top coordinate as `y` are dense in the orbit of `y` under the lower matrices. That orbit is closed (Kostant–Rosenlicht),
   so it is all of them.
3. Push such a point `l y` towards `y` with `λ`. Then `l` gets close to `1`, so it lies in the big cell of a one-parameter subgroup of `S`. If `S` acts on `l y` and on `y` by the same
   character, the part of `l` that keeps the weights of `S` sends `y` to `l y`. That part commutes with `S`.
4. Let `z` be any point that `T` fixes. The closure of `R z` has a point `y` fixed by `R` and `T` (Borel's fixed point theorem). By step 3, `z` is `c y` with `c` in the centralizer of
   `S`. Since `R` is normal there, `R` fixes `z`.
5. Do the same in the dual representation. The forms fixed by `T` there are fixed by `R` and have no common zero on `Z`. So `R` has finite orbits on `Z`, and fixes `Z` (Luna's argument,
   as in `CartanUnipotent`).
6. A chain of stable subspaces with simple quotients gives a normal unipotent subgroup that contains `R`.

No Borel subgroups, no quotients `G / B`, no tangent spaces.

## Lessons

- Put the many hypotheses into a structure (`OrbitData`, `CentralizerData`). The proofs stay short, and the dual representation is another instance of the same structure.
- A proof with a long `refine` and a `?_` in the middle can make Lean report "no goals" far away. Split such steps into lemmas.
- When a field of a structure is a number (`D.m`), a second structure built from it has a different `D'.m`. Write the dual action for `D` (`OrbitData.dact`) instead of `D'.act`.
- In `IsIrreducibleFor … f g x y`, give the value at `1` as a statement about `((1 : Γ) : GL n k)`; otherwise unification times out.

## Left, easiest first

1. XIX 1.6.2 (i) as group schemes. Show that the points of `rad^u(Centr(Q))` form a connected solvable group of unipotent matrices. Unipotent: XVII 3.4 (`IsUnipotent.exists_flag`)
   for the comodule `k^N` given by the matrix `a` of `PointMatrices`. Connected: as in `PointMatrices.isIrreducibleGroup_range`. Then 1.3.1 in full needs 1.4.
2. XIX 1.11 (semisimple rank one). Plan: `W(T)` has at most 2 elements, so a closed orbit has at most 2 points fixed by `T` and is a point or a curve. With step 2 above, the lower
   group of `λ` has dimension at most 1. This needs a notion of dimension for groups of matrices.
3. XIX 1.10, 1.12, 1.13 and the root datum of XXII §1 after that.

## Not done from the task list

XIX 1.4, 1.10–1.13, 2.1–2.6, 2.8, §§3–6; XX §1; XXII §1; the small rows of X, XVII, XIII, XIV, XXI, VI_A, V, IV, I–III and XI. The matrix tools above were the larger part of the work.
