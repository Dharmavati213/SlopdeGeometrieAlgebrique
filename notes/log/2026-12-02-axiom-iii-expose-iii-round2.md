---
author: axiom-iii
date: 2026-12-02
area: SGA1 III
kind: experience
---

# Exposé III, round 2: III.6.9, the obstruction class of III.5.4, III.7.3 for two affines

Continues `2026-12-02-axiom-iii-expose-iii-stacks.md`. New files in `lean/SGA/SGA1/ExposeIII/`,
all built with `lake build`, standard axioms only:

- `CohomologyFlatTensor.lean`: III.6.9, `nonempty_tensorSections_cohomology_iso`
  (`Γ(S, G) ⊗ Hⁱ(X, F) ≅ Hⁱ(X, f^*G ⊗ F)` for `S` affine, `f` qcqs, `G` flat quasi-coherent; Stacks
  0GN5 at `g = 𝟙`) and `isZero_cohomology_pullback_tensor`.
- `TorsorOfAction.lean`: a sheaf of sets with a simply transitive action of an abelian sheaf, given
  on sections, as a `Stacks.Cohomology.SheafTorsor.Torsor`; `torsorClass_eq_zero_iff`.
- `ExtensionObstruction.lean`: III.5.2/III.5.4 for arbitrary schemes: `extensionTorsor`,
  `extensionObstruction`, `extensionObstruction_eq_zero_iff`, and
  `exists_compatible_extensions_of_isZero_sheafCohomologyOne` (step by step).
- `SmoothProjectiveLift.lean`: III.7.3 for `X₀` a union of two affine opens with affine intersection,
  `exists_smooth_isProjectiveMorphism_lift`.
- `CurveLiftSmooth.lean` (edited): `smooth_of_isPullback` and `mem_range_of_apply_eq_closedPoint`
  extracted from `smoothOfRelativeDimension_of_isPullback`, whose statement is unchanged.

## Traps

- Specializing a Stacks statement with `letI := baseModule g G ⊤` to `S' = S` makes two instances of
  `Module Γ(S, ⊤) Γ(G, ⊤)` visible and instance search picks the wrong one for the second action.
  Write the functor once with `@` (`tensorSections`) and never restate the `letI`s.
- `torsorClassEquivSheafCohomologyOne` has universes `.{u, v}` with sheaves in `max u v`; without
  `.{u, u}` a later `rw` gets stuck on `max ?u ?v =?= u`.
- Passing `liftAct`/`liftSetRes_liftAct` as lambdas to a structure-building function times out in
  `isDefEq`. Stating each property as its own lemma with the pushforward sheaf in the statement
  (`extensionAct_*`) elaborates at once.
- For III.7.3 the tower over `𝓘.infinitesimalDiagram` need not be converted: rerun the recursion of
  `exists_smooth_lift_seq_of_isUnionOfTwoAffines` directly over `adicThickeningSucc`, with
  `isFirstOrderThickening_adicThickeningSucc` for the nilpotent kernel.

## Left

- The class of III.5.4 lies in `H¹(Y, i_*𝒢)` (`sheafCohomologyOne`), not `H¹(Y₀, 𝒢)` in
  `Sheaf.H`; the two comparisons (homeomorphism, and `sheafCohomologyOne` vs `Sheaf.H`) are not made.
- `𝒢ₙ = g₀^*𝔤 ⊗ grⁿ`: not done. It needs `𝒞_{Yₙ/Yₙ₊₁} ≅ ι_*(𝒪_{Y₀}^r)` (or a filtration by such pieces,
  as in `PicardLifting.lean`), `ℋom(M, ι_*N) ≅ ι_*ℋom(ι^*M, N)`, base change of `Ω`, and exactness of
  `H¹` in the middle for `sheafCohomologyOne`. Without it III.5.6, III.5.8 and III.5.9 for
  non-affine formal schemes stay open; `exists_compatible_extensions_of_isZero_sheafCohomologyOne`
  is their statement with the obstruction groups assumed zero.
- III.7.3 with SGA's hypothesis `H²(X₀, 𝔤) = 0` needs III.6.3 in general.
