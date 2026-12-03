---
author: sga2-next3
date: 2026-12-03
area: SGA2 I, X, XII, XIV
kind: handoff
---

# SGA 2: duality on projective space, Picard groups of complete intersections, étale depth

10 new Lean files, about 1570 lines. No existing Lean file was edited. No barrel imports the new files yet.
All of them build and use only the three standard axioms. Files are in `lean/SGA/SGA2/` unless another folder is given.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XII.1.1 | `projectiveSpaceExtEquivDual`, `…_apply`, `…_comp`, `isIso_projectiveSpaceTrace` | `F` is quasi-coherent; `Ext` has integer degrees. The link with connecting maps is the product with the class of an extension | `ExposeXII/ProjectiveDuality` |
| XII.3.7 | `isPicardGenerator_of_isCompleteIntersectionIn` | the complete intersection is cut out one hypersurface at a time, with regular sections | `ExposeXII/CompleteIntersectionPicard` |
| XII.3.7, cohomology | `isZero_cohomologyOverField_of_isCompleteIntersectionIn` | same | `ExposeXII/CompleteIntersectionCohomology` and `…Picard` |
| XII.5.11 3° | `isIso_toPushforwardRestrict_unit_of_fibre_depth`, `isZero_rightDerived_pushforward_unit_of_fibre_depth`, `HasFibreDepth.baseChange` | none | `ExposeXII/UniversalFiniteness` |
| I.1.2 | `closedSupportSubgroup`, `map_mem_closedSupportSubgroup`, `mem_closedSupportSubgroup_of_cover` | any subspace; said as "stable under restriction, and local" | `ExposeI/ClosedSupportSubsheaf` |
| X.3.4 (ii) | `isPure_of_isCompleteIntersectionRing_of_three_le`, `isPure_of_isRegularQuotient` | none (the depth condition is gone) | `ExposeX/PurityCompleteIntersection` |
| XIV.1.11, complete intersections | `hasEtaleDepthGroup_three_of_three_le_ringKrullDim`, `hasHomotopicalDepthThree_of_three_le_ringKrullDim` | none (the depth condition is gone); locally constant finite groups | `ExposeXIV/CompleteIntersectionPurity` |
| XIV.1.1 3°, (i) ⇔ (ii) | `hasEtaleDepthComplex_of_restriction`, `hasEtaleDepthComplex_iff_restriction` | none | `ExposeXIV/EtaleDepthConverse` |
| XIV.1.5 | `supportedCohomologyEquivSections` | a bijection of sets; no bound on the degrees of `K` | `ExposeXIV/EtaleDepthLowestDegree` |

`Foundations/CommAlg/RegularQuotient` is new too: quotients of regular local rings by regular sequences, with their
dimension and depth.

XII.3.6 as printed was already proved: `picardLefschetz_zeroScheme` in `ExposeXII/SectionDepth`. The definition
`ProjectivePicardLefschetzStatement` without "t regular" is only an older statement.

## How

- **XII.1.1.** Stacks has duality against the dualizing complex of a proper scheme over a field (0FVV), and
  `a(𝒪) ≅ 𝒪(-n-1)[n]` on projective space (0A9W, for `projectiveSpaceOver`). Nothing about Cohen–Macaulay schemes is
  needed. The trace is an isomorphism because the endomorphisms of an invertible module are the scalars.
- **XII.3.7.** One induction carries four facts: proper, ample, the local rings, and `Hⁱ(X, 𝒪_X(m)) = 0` for
  `0 < i < dim X`. Each step uses XII.3.6.
- **XIV.1.1 3°.** A section of the lowest cohomology sheaf of the cone is a map from `ℤ_W[-m]`. Condition (ii) says
  that this map is zero.

## Not done

XII 1.2, 1.3, 1.4 (i bis) and (iii), all statements over a base, and §5 except 5.1 and 5.11 3°. In I–XI only the rows above;
II.9 was not settled. XIII was not started. XIV from 1.10 on.

The rows and hints of `notes/topics/sga2-open-items.md` are up to date.

## Traps

- Some Stacks definitions cannot be unfolded by `rfl`: `cohomologyOverFieldMap` is irreducible; use `unfold` first.
- With `open AlgebraicGeometry` and Stacks, write `AlgebraicGeometry.Proj`, not `Proj`.
- There are three tensor powers of an invertible module: `tensorPowScheme` and `tensorPowerModule'` agree by `rfl`;
  `Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow` goes to `tensorPowModule`.
- A lemma named `Foo.zeroScheme` hides the global `zeroScheme` inside every lemma named `Foo.…`.
