---
author: sga1-next15
date: 2026-12-03
area: SGA1 XI.3, XII.5.4, XII.5.5, unproved statements
kind: handoff
---

# Zariski's example over ℙ¹, and large parts of the Grauert–Remmert theorem

14 new Lean files, about 4200 lines. All are built and pass `verify.sh`.

## Proved

**XI.3, Zariski's example over the projective line** (`ProjectiveLinePowerMap`, `ZariskiExampleProjectiveLine`).
`zariskiExample_projectiveLine` is for every `V'` with a free action of `μ_n`. `fermatCurve_zariskiExample` takes the
Fermat curve and gives a smooth proper surface `X ⟶ ℙ¹`. Difference from SGA: SGA blows up a point of a quotient of the
Fermat surface. We take the quotient of (Fermat curve × ℙ¹).

**XII.5.4.** Here `U'` is a normal finite covering of `X ∖ Y`.

| Result | Theorem | File |
| --- | --- | --- |
| The problem is local on `X` | `nonempty_normalExtension_of_local` | `NormalExtensionLocal` |
| `Y` may be made larger | `nonempty_normalExtension_of_larger` | `NormalExtensionLarger` |
| Étale coverings are enough | `grauertRemmertStatement_of_etale` | `NormalExtensionLarger` |
| `X = S^an`, covering étale off a smaller closed subscheme | `nonempty_normalExtension_of_scheme_of_etale` | `GrauertRemmertAlgebraicRamified` |
| `X` regular, `Y` with normal crossings, `U'` étale | `nonempty_normalExtension_of_normalCrossings` | `GrauertRemmertNormalCrossings` |
| `X` a Riemann surface | `nonempty_normalExtension_of_curve` | `GrauertRemmertCurves` |
| The general case, from two unproved statements | `grauertRemmertStatement_of_parametrization` | `GrauertRemmertReduction` |

The two unproved statements are:

- `LocalParametrizationStatement`: near a point, a normal space has a finite map to an open subset of `ℂᵈ`, étale off a
  hypersurface (Noether normalization for analytic spaces).
- `GrauertRemmertHypersurfaceStatement`: XII.5.4 for an open subset of `ℂᵈ` and a hypersurface.

The proof for normal crossings is not SGA's. A retraction carries the covering to the complement of the hyperplanes in
`ℂⁿ`, and the algebraic case applies there. Not proved: a normal space of dimension one is a Riemann surface. We assume
charts.

**XII.5.5, codimension 2** (`CoveringNullHomotopic`, `GrauertRemmertCodimTwo`): `nonempty_normalExtension_of_codimTwo`.
Differences from SGA: `X` is regular along `Y`, `U'` is étale, and "codimension 2" is given by a chart
(`CodimTwoChart`). In the chart, `Y` lies over the zeros of a function and misses a slice.

## How to finish XII.5.4 without resolution of singularities

`GrauertRemmertHypersurfaceStatement` should follow from the Riemann existence theorem, which is proved in this repository.

1. Choose coordinates `(z, w)` in which the hypersurface is `h(z, w) = 0`, with `h` a monic squarefree polynomial in `w` of
   degree `d`. Extend the covering to all `w ∈ ℂ`. It is trivial along a section `w = σ(z)` far away.
2. Let `E` be the set of pairs `(p, w)`, where `p` is a monic squarefree polynomial of degree `d` and `p(w) ≠ 0`. It is a
   smooth affine variety. Let `F` be the kernel of `π₁(E) → π₁(polynomials)`. The group `π₁(E)` acts on the finite set
   `Hom(F, S_m) × {1, …, m}`. This gives a finite covering `C` of `E`.
3. By Riemann existence `C` is algebraic. Over the set where the discriminant of `h` is not zero, our covering is an open
   and closed part of the inverse image of `C`.
4. So regular functions on the normalization of `C` give bounded functions that separate the sheets.
5. It remains to build the normal extension from bounded functions. This is the existence of the normalization of an
   analytic space. The hard point is that the set of normal points is open. Use `IdealSheafCoherentStatement` (not proved)
   and the criterion of Grauert and Remmert.

Step 2 needs that the fundamental group of a fibre injects in `π₁(E)`. This holds because there is a section.
XII.5.5 in codimension 2 for ramified coverings then follows: the branch locus extends (Remmert–Stein for hypersurfaces,
easy with a Weierstrass polynomial), and 5.4 applies.

## Statements with no proof

A script looked at the `…Statement` definitions in `lean/SGA/SGA1` and `lean/SGA/Foundations`: 212 definitions, of which
152 are proved. The other 60:

| Statements | Does SGA 1 need them? |
| --- | --- |
| `ExposeIX.ExactSequenceStatement`, `ExposeIX.PinchingStatement` | False. Refuted in Lean; corrected forms are proved |
| `GrauertRemmertStatement`, `GrauertRemmertEtaleStatement`, `GrauertRemmertHypersurfaceStatement`, `LocalParametrizationStatement` | Yes, XII.5.4. The last two imply the others |
| `IdealSheafCoherentStatement`, `FiniteMappingStatement` | No by themselves. The first helps for XII.5.4 |
| `LocallyContractibleStatement` | No. XII.5.2 is proved without it |
| `HigherDivisorExtensionStatement`, `DivisorExtensionStatement` | No. Steps of an old route; XII.5.1 is proved |
| `CartanSerreFinitenessStatement`, `CoherentTheoremABStatement`, `ProductBoundedSplittingStatement` | No. XII.4 is proved without them |
| `SerreUnirationalSimplyConnectedStatement`, `UnirationalStructureSheafVanishingStatement`, `HodgeSymmetryZeroStatement`, `HodgeSymmetryZeroComplexStatement`, `CompactKahlerHodgeSymmetryStatement`, `DbarHodgeTheoremStatement`, `DolbeaultIsomorphismStatement` | No. XI.1.4 for projective varieties, as in SGA, is proved (`SerreUnirationalProjectiveStatement`). These are for proper varieties |
| `TheoremOfTheCubeStatement`, `CubeOpennessStatement` | No. XI.2.1 is proved |
| `Scheme.NoetherianApproximationStatement`, `Scheme.GeometricFibresConstructibleStatement`, `Scheme.GeometricallyConnectedLimitStatement` | No. The Stacks library has them in another form |
| `KunnethCharZeroStatement` | XIII.4.6. Replaced by `bijective_map_prod_of_connectedSpace` |
| `GenericSpecializationStatement`, `GenericLocalAsphericityStatement`, `GenericCohomologicalPropernessStatement`, `GenericCohomologicalPropernessConstructibleStatement`, `FieldLocalAsphericityStatement` | Yes, XIII.3.1–3.5 |
| `ProperSmoothHomotopyExactSequenceStatement`, `ProperSmoothHomotopyExactSequenceRegularStatement`, `NormalCrossingsShortExactSequenceStatement` | Yes, XIII.4.4 |
| `TameCurveFundamentalGroupStatement`, `TameCurvePrimeToPStatement`, `InertiaLoopComparisonStatement` | Yes, XIII.2.12 |
| `Complex.BranchedCoveringPresentationStatement` | No. Not used; the presentation is proved in another form (`BranchedCoveringOfSphere.exists_presentation`) |
| `AbhyankarAffineLineStatement`, `AffineLinePatchingStatement`, `AffineLineCaseBStatement`, `AbhyankarLemmaAtInfinityStatement`, `NodalPatchingStatement`, `AffineLineSpecializationStatement` | Yes, XIII.2.13 (Raynaud) |
| `SemistableReductionStatement`, `SemistableOfMulticrossStatement`, `RegularModelStatement`, `SurfaceResolutionStatement`, `MinimalModelStatement`, `NumericalTypeOfModelStatement`, `ClosedFibreDimensionStatement`, `GenusReducedFibreLowerStatement`, `GenusReducedFibreUpperStatement`, `GenusBaseChangeStatement`, `GenusZeroSmoothModelStatement`, `PicTorsionModelStatement`, `PicTorsionReducedCurveStatement`, `PicTorsionCurveStatement`, `TorsionBecomesVisibleStatement` | Only for the semistable reduction in XIII.2.13 |

`PolydiscProductVanishingStatement` is proved. The rows on XIII and on the Stacks library were read from docstrings, not
checked line by line.

## Not done

VIII.7.10 (ii), XI.2 for general `G`, XI.6.11, and IX.6.10 for `X'` étale and not finite: not started. My estimate for
VIII.7.10 is now 2500 lines, because Hironaka's threefold needs two blow-ups and an argument with degrees.

## What worked

- Gluing: treat an extension as the space that represents a functor on normal spaces (`ExtendsOver`). Then the proof in
  `Foundations/Analytic/Representing` can be copied.
- Restrictions of restrictions do not unify. Use open immersions with a given range, and `exists_iso_of_range_eq`.
- To remove a closed set of codimension 2, contract a dense open part inside the complement and lift the contraction. No
  fundamental group is needed.

Next I would prove `LocalParametrizationStatement`, then steps 1–4 above.
