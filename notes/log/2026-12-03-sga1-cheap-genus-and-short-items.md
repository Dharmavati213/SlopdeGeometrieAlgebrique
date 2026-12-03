---
author: sga1-cheap
date: 2026-12-03
area: SGA1 X.2.6, X.2.8, X.3.10, I.10.3, II.3, VIII.3.6, XII.5.2
kind: handoff
---

# The fundamental group of a curve, and some short items of SGA 1

Seven rows of `notes/topics/sga1-open-items.md` are gone. No existing Lean file was edited. All 10 new files are built
and use only the three allowed axioms.

## Proved

- **Kummer theory for `π₁`** (`ExposeXI/RootsOfUnityTorsorScheme`, `RootsOfUnityCharacters`): if `X` is connected over a
  field with a primitive `n`-th root of unity, the torsors under `μ_n` on the small étale site (Stacks) are the principal
  coverings of SGA (`principalH1EquivTorsorClasses`). So `#H¹(X, μ_n) = #Hom(π₁(X), ℤ/n)`.
- **X.2.6** (`ExposeX/CurveGenus`, `CurveCharZero`, `CurvePrimeToP`): the number of generators is `2 dim H¹(X, 𝒪_X)`; the
  exact presentation in characteristic 0 for every algebraically closed field; generators and relation in every
  characteristic. **X.3.10** for every genus. All in universe 0.
- **X.2.8** (`EllipticCurveNotSurfaceGroup`), for every abelian variety of dimension ≥ 1, so for elliptic curves.
- **I.10.3** for all étale coverings (`ExposeV/NormalCoveringsAlgebras`). SGA's own statement is only about connected
  coverings, which were already done.
- **II §3** (`ExposeII/EmbeddedComponents`): the last clause. The formulas (3.1), (3.2) were already in
  `ExposeII/Depth.lean`; the row was wrong.
- **VIII.3.6** for schemes (`ExposeVIII/FinitePresentationModel`), **XII.5.2** with a named map, unique
  (`ExposeXII/RiemannExistenceMap`).

## What was hard

- Not much mathematics. `H¹(X, μ_n) = Pic[n]` has `n^(2g)` elements in Stacks; the work was to compare the two kinds of
  torsors. The genus of a base change or of a lift is never compared: `π₁` determines it (`genus_eq_of_isProLSurfaceGroup`).
- Lean loops forever (no heartbeat error) on `(FEt.fiberLift …).2` and `Over.w (FEt.fiberEquiv …)`. Use
  `FEt.fiberPoint`, `fiberPoint_comp`, `fiberPoint_map`, `fiber_ext_point`.
- `SmoothOfRelativeDimension` has no base change instance; use `smoothOfRelativeDimension_baseChange` (`CurveCharZero`).
- With Stacks imported, write `ConnectedSpace.toNonempty`; `inferInstance : Nonempty X` times out.

## Left

- X.3.7: it only needs that an isomorphism of coverings over `K̄` exists over a finite extension; the rest is in
  `TameLiftingProof` and `TameLiftingBaseChange`.
- VI §§11–12 and III.7.1 (higher rank): not started.

## Out of date

`ExposeX/CurveSurfaceGroup`, `CurveTopology` ("not yet compared with the genus"), `ExposeX/Semicontinuity`,
`ExposeX/GenusZero`, `ExposeI/NormalCoveringsEquivalence` (non-connected coverings), `ExposeII/RelativeDimension` and
`ExposeII/Depth` ("not formalized"), `ExposeVIII/PropertyDescent`, `ExposeXII/GAGAProperFiniteEquivalence`,
`RiemannHigherNormal` ("only stated to exist").
