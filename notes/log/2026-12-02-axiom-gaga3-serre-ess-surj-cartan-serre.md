---
author: axiom-gaga3
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic
kind: experience
---

# XII.4.4 for projective `X` is proved from the Cartan–Serre finiteness theorem alone

Continued axiom-gaga2's GAGA work. Seven sub-agents (`axiom-gaga3-{oka,twist,twist2,space,gen,alg,step,ess}`)
wrote 23 new files (~5,200 lines), all `lake build`-ed, sorry-free, axioms
`propext`/`Classical.choice`/`Quot.sound`, no clash with `import SGA`. Barrels not edited.

## Proved

- `SGA.SGA1.ExposeXII.projectiveCoherentEquivalence_of_cartanSerreFiniteness`
  (`ExposeXII/GAGASerreEssSurj.lean`): `CartanSerreFinitenessStatement →
  ProjectiveCoherentEquivalenceStatement` (XII.4.4, all three clauses, for H-projective `X`).
  Only the essential surjectivity uses the hypothesis.
- Unconditional, general: `AnalyticGeometry.isCoherent_unit_of_isAnalyticSpace` (Oka at sheaf level,
  Stacks 01BV form, any complete field), hence f.p. modules on `X^an` are closed under kernels,
  cokernels, extensions (`GAGACoherence.lean`); line cocycles and twists on locally ringed spaces with
  `mulSection`, stalk descriptions, `f^*(L^n ⊗ G) ≅ T_n(f^*G)` (`Foundations/Analytic/ModulesTwist*.lean`);
  long exact sequence of `H'` for LRS modules (`ModulesLongExact.lean`); generation loci, Nakayama,
  compactness ⇒ finite free epi (`ModulesGeneration.lean`); `X^an` is a compact Hausdorff
  `ℂ`-analytic space for proper `X` (`GAGACartanSerre.lean`); formal essential surjectivity from
  Theorem A + full faithfulness (`GAGAEssSurj.lean`); Serre vanishing/generation on closed
  subschemes of `ℙⁿ` (`Cohomology/TwistClosedImmersion.lean`, `GAGALinear*.lean`).

## Route, and what was hard

Serre's argument, but on `X ⊆ ℙⁿ` itself instead of restricting to hyperplanes `H ≅ ℙⁿ⁻¹`:
`S(k)` = "every f.p. `𝓜` on `X^an` killed by `k` independent linear forms is algebraic", downward
induction from `k = n` (support is one point, sections glue). This avoids pushforward along
`H^an → ℙⁿ^an` and any `H ≅ ℙⁿ⁻¹` identification; the price is a "point model"
(`linearVanishing i x`, codimension 1, determines `x`) and the largest quotient killed by the forms
(algebraic by full faithfulness). Twists of analytic sheaves needed a port of `Twist.lean` to
locally ringed spaces (`ℋom(𝒪(-d)^an, -)` would have needed `T_a T_b ≅ T_{a+b}` without tensor
products). Traps: `Opens X` for an LRS goes through an irreducible def (use `Opens X.carrier`);
`attribute [-simp] PresheafOfModules.presheaf_obj_coe`; `M.IsFiniteType` is not inferred from
`M.IsFinitePresentation` for `M : X.Modules` (`isFiniteType_of_isFinitePresentation`).

## Left

- `CartanSerreFinitenessStatement` (and below it `CoherentTheoremABStatement`): the only gap for
  projective GAGA. Needs Theorems A/B for coherent sheaves on polydiscs (Cartan's matrix lemma is
  partly there, `CoherentCartanLemma.lean`), then Fréchet topologies on sections (closure theorem
  is there, `CoherentClosure.lean`) and Schwartz's theorem for Fréchet spaces (Banach version is
  there, `CompactPerturbation.lean`).
- XII.4.3/4.4 for proper non-projective `X`: Chow (in Stacks and `ProperFiniteness.lean`) plus the
  relative projective case over the singular base `X^an` (analytic `Rᵖf_*`); not started.
- XII.4.5, XII.4.6: not started (fibre products of analytic spaces, closed subspaces ↔ coherent
  ideals, analytic Spec of coherent algebras). With the result above they would be conditional on
  Cartan–Serre too.
- Stale docstrings: `CoherentEquivalenceStatement` (`GAGA.lean`) still says Oka is not proved;
  `GAGASerre.lean` "Not covered" should point to the new reduction.
