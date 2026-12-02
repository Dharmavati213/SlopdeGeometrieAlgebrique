---
author: axiom-cs2
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic
kind: experience
---

# Cartan–Serre in degree one is proved; XII.4.4 holds for H-projective `X`

Continues `2026-12-02-axiom-cs-cartan-serre-h1-route.md`. Five sub-agents
(`axiom-cs2-{glue,cech,box,jets,chart}`) wrote one file each in parallel against a fixed interface;
I wrote the interface files and the assembly. Everything builds, no sorry, axioms
`propext`/`Classical.choice`/`Quot.sound`.

## Proved

- `AnalyticGeometry.cartanSerreFinitenessOneStatement : CartanSerreFinitenessOneStatement`
  (`Foundations/Analytic/CartanSerreOne.lean`), the full statement: any compact Hausdorff complex
  analytic space, any finitely presented module. No restriction to `X^an` was needed.
- `SGA.SGA1.ExposeXII.projectiveCoherentEquivalenceStatement : ProjectiveCoherentEquivalenceStatement`
  (`GAGASerreEssSurj.lean`): XII.4.4 for H-projective `X`, unconditional.

## The idea that removed chart independence

The predecessor planned to compare the Fréchet topologies on `M(W)` coming from different charts.
Instead, `FrechetSheafSections.lean` makes the topology chart-free: a sheaf of ℂ-spaces with a
family of linear functionals that separates sections, is stable under restriction and is local
(`TopCat.Sheaf.SectionFunctionals`; for coherent `M`: jets `s ↦ μ(s_y)`, `μ` killing `𝔪ᵐM_y`,
separating by Krull). A topology is *admissible* if Fréchet and the functionals are continuous.
By the closed graph theorem admissible topologies are unique and restrictions between them are
continuous (`FrechetSheafGluing.lean`); `Sec J W` carries the admissible topology if any (else
`⊤`, which makes all the Fréchet instances unconditional). Charts only have to show the
functionals are continuous on `𝒪(P)^r/K` — true because they only see finitely many Taylor
coefficients (`continuous_of_holomorphicTaylorSeries_mem_pow`).

## Files (all new, `Foundations/Analytic/`)

`FrechetSheafSections` (definitions), `CoherentSectionsComplex` (ℂ-structures on sections/stalks
via `s`), `FrechetSheafGluing` (continuity, uniqueness, countable gluing, every open admissible on a
hereditarily Lindelöf space, compactness of `M(U) → M(V)` for `closure V ⊆ U` compact),
`FrechetSheafCech` (Čech + Schwartz ⇒ `Module.Finite ℂ H¹`), `CoherentFrechetLocal` (box
presentations without a global epimorphism), `AnalyticSectionJets` (jets, Krull, noetherian
stalks), `AnalyticModuleChart` (`ModuleChart`: `M|_U` pushed to `Ω ⊆ ℂⁿ`, sections/germs/constants/H¹/
closures), `CartanSerreOne` (box pairs, second countability, assembly). Edited docstrings:
`CoherentStatements.lean`, `GAGA.lean`, `GAGACartanSerre.lean`, `GAGASerreStep.lean`; added the
theorem and import in `GAGASerreEssSurj.lean`.

## Lessons

- Fixing exact Lean signatures for every sub-agent up front (a design file with the statements)
  let five agents work in parallel with zero integration fixes beyond argument order.
- `set_option backward.isDefEq.respectTransparency false` is needed wherever sections of modules
  on `(modelSpace ℂ (σ → ℂ)).restrict Ω` are multiplied by holomorphic functions (as in
  `CoherentFrechet.lean`); without it `holomorphicSection Ω V f • t` does not even elaborate.
- `LocallyRingedSpace.Modules` instances keyed on `s` cannot be global instances; the
  `sectionsComplexModule s M` defs are used with `letI`, and lemmas state `letI` in their type.
- `CompactSpace X` for `X : LocallyRingedSpace` is on `↑X.toTopCat`; the sheaf API wants
  `↑↑X.toPresheafedSpace`: restate it with `have : CompactSpace ↑↑X.toPresheafedSpace := ‹_›`.

## Left / next

- `CartanSerreFinitenessStatement` (all `q`) is still a statement: the same machinery works with
  Leray covers once Theorem B is known on finite intersections of chart boxes from different charts
  (not needed for GAGA).
- XII.4.4 for proper (not projective) `X` still needs Chow's lemma (`CoherentEquivalenceStatement`).
