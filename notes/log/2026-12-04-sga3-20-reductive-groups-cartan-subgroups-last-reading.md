---
author: sga3-20
date: 2026-12-04
area: SGA3 XIX XVII
kind: experience
---

# SGA 3: the radical, maximal tori of reductive groups, quotients of reductive groups; a last reading of all exposés

14 new files, about 5,000 lines: 6 in `lean/SGA/Foundations/`, 7 in `lean/SGA/SGA3/ExposeXIX/`, 1 in `ExposeXVII/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

`k` is algebraically closed, and all groups are affine.

- **XIX 1.2, 1.6.1, 1.8**: the radical exists. `G` is semisimple iff its radical is trivial, and reductive iff its radical is a torus. `G / rad(G)` is semisimple (`Radical`).
- **XIX 1.3.2**: a point that commutes with a maximal torus `T` is a point of `T` times a point of the unipotent radical (`CartanSubgroups`).
- **XIX 1.6.2 (ii)–(iv)**: in a reductive group a maximal torus is its own centralizer, as a group scheme. Central subgroups are in all maximal tori. The radical is the
  largest smooth connected central subgroup (`CartanSubgroups`, `SemisimpleCentre`).
- **XIX 1.7.1**: the radicals of a normal subgroup (`NormalSubgroupRadical`). **1.7.2**: the image of the unipotent radical is the unipotent radical (`QuotientsReductive`).
- **XIX 1.8**: semisimple iff reductive with finite centre; `G / Q` is semisimple iff `G` is reductive and `Q` is the radical (`SemisimpleCentre`).
- **XIX 1.9** for "reductive": `G` is reductive iff `G_K` is, for algebraically closed `k ⊆ K` (`FieldExtension`, `GeometricFibres`). So **2.7** is now SGA's definition.
- **XVII 3.7**, first statement: a unipotent affine group is nilpotent; `G(T)` is nilpotent for every `T`, with one bound (`NilpotentPoints`).
- **Last reading**: six readers (they did not compile) compared all exposés with the Lean files and with the open-items file. About 80 rows are new or corrected.

## How it goes

1. 1.3.2 needs no Borel subgroups. Let `U` be the unipotent part of the centralizer of `T`. Let `Z` be a closed orbit of `G` in a projective space. The centralizer of `T` fixes a
   point of `Z`. All fixed points of `T` in `Z` are conjugate under the normalizer of `T`, so `U` fixes them all. Now look at the highest weight of `T` on `Z`. Its coordinates are
   forms that `U` does not change on `Z`, and some conjugate of them is not zero at any given point. So the orbits of `U` are finite, and `U` fixes `Z`. Then go on in the
   quotient by the space that `Z` generates. At the end, `U` is in a normal unipotent subgroup. The idea of using the forms is Luna's.
2. 1.7.2 needs no density theorem. Let `N` be the kernel of a map from a reductive group to a unipotent group. Then `G = N · Norm(T)` (Frattini), and `Centr(T) = T` has finite
   index in `Norm(T)`.
3. The radical. Every rational point of the closure of `U V` is a product of two points of `U V`, because two dominant maps meet. So the closure of a solvable group is solvable.
4. 1.9. A simple representation over `k` stays simple over `K`: take a vector of a stable subspace that needs the fewest coefficients, and use Schur's lemma. So the
   unipotent radical of `G_K` acts trivially on all simple representations of `G`. The subgroup of `G` with this property is normal and unipotent, so it is finite. So the
   functions of `G` take finitely many values on the unipotent radical of `G_K`.
5. `HopfPoints` and `PointMatrices` translate between closed groups of matrices and quotients of Hopf algebras.

## Lessons

- A group of matrices first, then Hopf algebras, then schemes: every file checks in seconds.
- After `open MonObj` the letters `γ`, `ι`, `η`, `μ` are notation. `mul_one` and `mul_inv_rev` may need `_root_.`.
- For `x ∈ A ⊓ B` write `Subgroup.mem_inf.mpr ⟨…, …⟩`. The bare `⟨…, …⟩` is read as a pair of submonoids.

## Left, easiest first

1. XIX 1.9 for "semisimple": use the centre (`isSemisimpleGroup_iff_centre`).
2. XIX 2.8 for a maximal torus over any base: compare the fibres of `T` and of its centralizer (both are smooth).
3. XIX 1.3.1 (any torus `Q`). Let `C` be the centralizer of `Q`, and `R` its unipotent radical. With Luna's forms on the dual representation it is enough that `R` fixes the points of
   `Z` that a maximal torus of `C` fixes. For this one needs that the orbits of `C` on such points are closed. Reason: conjugate homomorphisms from `Q` to the stabilizer form open
   sets (XI 5.3). Then 1.6.2 (i) follows.
4. XIX 1.5, the formula for ranks: the argument for 1.7.2 shows that the image of a maximal torus is maximal.
5. After that: groups of semisimple rank one (BIBLE 10–13). A closed set of dimension `d` in a projective space has at least `d + 1` fixed points of a torus.
6. The readers found many short open rows; they are marked S. VI_A 5.4.3, VIII 1.5 b), X 1.5, X 3.5, XII 3.5, XIII 4.4–4.7 look easiest.

## Not done from the task list

XIX 1.3.1, 1.4, 1.5, 1.10–1.13, 2.1–2.6, §§3–6; XX; XXII; XII 4.7 b) and XII 1.6–§8; XVII 3.5 (ii)–(iv), 3.8, 3.9, §§4–7; XIII; XIV; the short rows of point (3). No `…Statement`
hypotheses were added.

## A mistake of mine

I made one empty scratch file with a shell redirection and deleted it at once. The rule is to use the Write tool only.

## Outdated docstrings (found by the readers; I do not edit existing files)

`ExposeI/Examples`, `ExposeII/LieAlgebras`, `ExposeIV/EffectiveDescent`, `ExposeIV.lean`, `ExposeVIA.lean`, `ExposeVIB.lean`, `ExposeVIA/Supplements`, `ExposeVIA/OverField`,
`GroupsOverField`, `ExposeVIIA/PrimitiveElements`, `HeightOneClassification`, `ExposeVIII/QuasiFree`, `DiagonalizableGroups`, `ExposeIX/OverField`, `SubgroupLifting`,
`UnipotentSeries`, XXI `RootData`, `PairsOfRoots`, `SimpleRoots`, `Radical`, `Products`. Wrong numbers: `irreducibleSpace_of_connectedSpace` (2.6.5 (iii), not 2.6.2),
`universallyOpen_orbitMap` (2.5.4), XXI `IsSemisimple` (1.1.7), `isIrreducibleDatum_ad` (not in SGA), `isTorsorObj_of_flat` (IV 5.1.6).
