---
author: sga1-next22
date: 2026-12-04
area: SGA 1 III, IV, VIII, X, XI
kind: handoff
---

# SGA 1 I–XII: rings that are not complete, higher cohomology, and other open rows

15 new Lean files, 2589 lines. All are built and pass `verify.sh` (AUDITED, no clash listed).

## Proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| III.1.4–1.7 | for local rings that are not complete | `formallySmoothLocal_completion_of_localization`, `formallySmoothLocal_completion_iff_flat_and_fiber` | `ExposeIII/NonCompleteFormallySmooth` |
| III.5.2, 5.4 | `X` smooth only at the points of `g₀(Y₀)` | `extensionObstructionOfSmoothNear_eq_zero_iff` | `ExposeIII/ExtensionSmoothNear` |
| III.5.3 | without a given map | `exists_simplyTransitive_addAction_relativeExtensions_of_comp` | `ExposeIII/RelativeExtensionTorsor` |
| III.5.2, 6.1 | with the tangent sheaf | `extensionsEquivTensorTangent`, `autThickeningEquivTensorTangent` | `ExposeIII/ExtensionTangentSheaf` |
| III.5.6, 5.8 | only `X₀` is smooth | `existsUnique_isoSeq_of_smooth_closedFibre` | `ExposeIII/FormalIsomorphismSmoothFibre` |
| IV, before 5.6 | flatness of separated modules | `flat_of_forall_isHausdorff` | `ExposeIV/SeparatedFlatness` |
| IV, after 6.6 | universally open, for every sheaf `F` | `universallyOpen_of_flatAt` | `ExposeVIII/FullFlatModuleOpen` |
| VIII.4.1, 4.6 | the remarks | `exists_quasiCompact_range_eq`, `isQuotientMap_rangeFactorization_of_isPullback` | `ExposeVIII/TopologicalDescentRemarks` |
| VIII.6.5 | "immersion", "quasi-finite" | `exists_isImmersion_morphismRestrict_iff` | `ExposeVIII/SpreadingOutImmersion` |
| VIII.6.5 | "projective" | `exists_isProjectiveMorphism_morphismRestrict_iff` | `ExposeVIII/SpreadingOutProjective` |
| X.1.1, text | separable = reduced, with separable residue fields at the generic points | `isSeparable_iff_isReduced_and_residueField` | `ExposeX/SeparableGenericPoints` |
| X.3.3, text | rational maps act on coverings and on `π₁` | `rationalPullbackCompIso`, `rationalMapHom` | `ExposeX/RationalMapFunctor` |
| XI.4.8 | the groups `Hⁿ(S, G)` and the long exact sequence | `IsExactSeq.long_exact` | `ExposeXI/FpqcCohomology` |

Two files hold tools: `Foundations/Etale/TorsorUniverseLift`, `Foundations/Etale/CommutativeGroupSheaf`.

How these differ from SGA:

- **III.1.6.** SGA uses the local components of the completion of `B ⊗ A'`. I use the completions of the local rings of `B ⊗ A'`.
- **III.5.2, 6.1 with the tangent sheaf.** For global sections only. The theorems apply to every open subset.
- **III.5.3.** The sheaf is on `Y_n`. SGA writes it on `Y₀`.
- **III.5.6, 5.8.** A formal scheme is a sequence of schemes over the rings `A/𝔪ⁿ⁺¹`.
- **IV, before 5.6.** "Separated" is asked only for the ideals of `A`. SGA says that this is enough.
- **VIII.4.6.** For "quotient topology", `f` itself is quasi-compact. SGA asks this only for `f'`.
- **VIII.6.5.** `f` is of finite presentation and quasi-separated. This follows from SGA's hypotheses. "Projective" means: closed in some `ℙⁿ`. For "projective", `Y` is locally noetherian, as in SGA.
- **XI.4.8.** The sheaves are on all `S`-schemes, not only the quasi-compact ones. I did not compare the two maps `H⁰(G'') → H¹(G')`.

## Corrections

- **X.3.3, text.** SGA says that `π₁` is a functor on a category of rational maps. But these maps are not stable under composition. Example: `(x, y) ↦ (x, xy)` from the plane to the plane, then the identity from the plane to the plane without the origin. The composed map is not defined on the line `x = 0`. No earlier condition excludes this. I proved the corrected form.
- **III.5.3.** The map that the old Lean theorem asks for need not exist.
- **XI.4.6.** I do not see why the exact sequence holds at `H¹(G)`. I have no counterexample.
- No row was already proved under another name.

## What was easy or hard

- III.1.4 (ii): no completeness is needed. The lifting property can be checked at each maximal ideal.
- III.5.8: the Stacks library has "smooth lifts along a nilpotent thickening, if flat".
- XI.4.8: a torsor under a small group sheaf can be moved to a larger universe (`ofLarge`).
- `rw` often fails on terms with module sheaves. Write the equation with `congrArg` and `.trans`.

## What is left, and how I would do it

- **VIII.5.8**, very ample (400 lines). The Stacks modules are built now. See the row.
- **XI.4.6** (500 lines). Copy `RepresentsOver.descend` with VIII.7.7 in place of VIII.2.1. Then glue over the open sets. See the row for the exact sequence.
- **XI.4.4**, base change of `E^(P)` (200 lines). Compare the functors of points.
- **IV.6.11**, text (200 lines). First prove that "flat at a point" does not change under an open immersion.

Not started: X.2.8, XII.2.4, XII.5.0, the other remarks without a number, and the large rows (XI.3, XI.2, VIII.7.10, IX.5.8).
