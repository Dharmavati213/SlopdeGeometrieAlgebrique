---
author: axiom-cs
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic, Foundations/Cohomology
kind: experience
---

# Cartan–Serre: GAGA needs only `H¹`; the analytic inputs of the `H¹` route are built

Six sub-agents (`axiom-cs-{schwartz,cech1,holfrechet,boxB,push,cohfrechet}`) wrote the pieces
in parallel (16 new files, ~5,200 lines); all files `lake build`, sorry-free, axioms `propext`/`Classical.choice`/`Quot.sound`,
and they import together with `SGA.SGA1.ExposeXII.GAGASerreEssSurj` without clashes. Barrels not
edited.

## Proved

- `AnalyticGeometry.CartanSerreFinitenessOneStatement` (`CoherentStatements.lean`): the case
  `q = 1`, implied by the full statement (`CartanSerreFinitenessStatement.one`). Serre's proof
  uses only this case (`exists_bijective_H'_map_of_surjective` with `q = 1`), so XII.4.4 for
  projective `X` is now `projectiveCoherentEquivalence_of_cartanSerreFinitenessOne`
  (`GAGASerreEssSurj.lean`); the old theorem is a corollary. Edited: `GAGACartanSerre.lean`
  (`finite_H'_one_analyticSpace`, `exists_bijective_H'_map_of_surjective_of_finite` with an
  explicit finiteness hypothesis), `GAGASerreStep.lean`, `GAGASerreEssSurj.lean`, docstrings of
  `GAGA.lean`, `GAGASerre.lean`.
- Čech `H¹` with **members-only** acyclicity (`Cohomology/CechOne.lean`): `cechOneAddEquiv`
  (`Z¹/B¹ ≃+ H¹(W, F)` if `H¹(Uᵢ, F) = 0` for all `i`, nothing on intersections), naturality in
  `F`, refinement, and `exists_eq_cechRefine_add_cechD` (every cocycle of the finer cover is
  `c|_𝔙 + δb`). This is why the `H¹` case is cheaper: no Theorem B on cross-chart intersections.
- Functional analysis (`FrechetOpenMapping.lean`, `FrechetCompactPerturbation.lean`): open mapping
  theorem for complete first-countable TVS (not in mathlib), Schwartz's theorem by Narasimhan's
  proof (arXiv 1606.03155), and the Čech form
  `ContinuousLinearMap.finiteDimensional_quotient_range_of_surjective_coprod`.
- `𝒪(W)` Fréchet for `W ⊆ ℂ^σ` open, Montel in several variables, Cauchy estimates and
  coefficient convergence feeding Cartan's closure theorem (`HolomorphicFrechet{,Montel,Coeff}.lean`).
- Theorem B (all `q > 0`) for f.p. modules on small open boxes, and surjectivity of epis on box
  sections (`CoherentAcyclicNear.lean`, general dimension shifting by projective dimension of the
  stalk; `CoherentTheoremBBox.lean`).
- Local models: `ι : Z ⟶ Ω` closed embedding, `ι_*` preserves finite presentation
  (`isFinitePresentation_pushforward`, via Stacks 03DL), `Hᵠ(V, ι_*M) ≃+ Hᵠ(ι⁻¹V, M)`, every open
  of `Z` is a preimage (`LocalModelEmbedding.lean`, `ModulesPushforwardCoherent.lean`,
  `ClosedEmbeddingLocalCohomology.lean`, `LocalModelPushforward.lean`).

## Left (the Fréchet topology on sections, and the assembly)

Done in one chart (`CoherentFrechet.lean`, `CoherentFrechetOpen.lean`, `FrechetQuotient.lean`,
`FrechetClosedGraph.lean`): for `M` f.p. on an open `Ω ⊆ ℂ^σ` with an epi `𝒪^r ↠ M` on `Ω`,
small boxes `W` carry `SectionPresentation M W` (`exists_nhds_forall_openBox_sectionPresentation`);
`p.Space = 𝒪(W)^r / ker` is Fréchet (kernel closed by Cartan's closure theorem), `p.equiv : p.Space
≃+ M(W)` (`≃+`, with `equiv_smul` for `ℂ`), independent of the presentation (`p.spaceEquiv`),
restriction continuous and compact for `W' ⋐ W` (`isCompactOperator_restrictCLM`). For arbitrary
opens, `CoverPresentation` (countable box covers, compatible families) is Fréchet, independent of
the cover, restriction continuous by the closed graph theorem
(`LinearMap.continuous_of_isClosed_graph_of_firstCountableTopology`).

Missing for `CartanSerreFinitenessOneStatement`:

- compactness of `M(W) → M(W')` for `W' ⋐ W` arbitrary is proved only when `closure W'` lies in
  one member of the cover of `W` (`isCompactOperator_restrictToPresentation`); the assembly needs
  it for `V_i ∩ V_j ⋐ U_i ∩ U_j` (factor through finitely many boxes `D_m ⋐ D'_m ⊆ U_i ∩ U_j`
  covering `closure (V_i ∩ V_j)`);
- chart independence (below), and the assembly.

## Next

1. Chart independence. For `W` inside two charts, the two box topologies on `𝓜(W)` agree: closed
   graph theorem (`FrechetClosedGraph.lean`) plus a common coarser Hausdorff topology, the jet topology
   `𝓜(W) → 𝓜_y / 𝔪_y^m 𝓜_y` (Taylor coefficients are continuous, `HolomorphicFrechetCoeff`; Krull
   makes the family injective). Without it the Čech differential `b ↦ b_j|_{V_i ∩ V_j}` from
   chart `k(j)` to chart `k(i)` is not known to be continuous.
2. Assembly for a compact Hausdorff analytic space `X`: finitely many charts `≅` local models;
   push `𝓜` to `Ω_k`; at each point pick boxes `P ⋐ Q` inside the `CoherentTheoremBBox`
   neighbourhood; `𝔘 = (ι⁻¹Q)`, `𝔙 = (ι⁻¹P)`, both `H¹`-acyclic; `Z¹(𝔘) → Z¹(𝔙)` compact
   (Montel), `Z¹(𝔘) × C⁰(𝔙) → Z¹(𝔙)` onto (`exists_eq_cechRefine_add_cechD`); Schwartz gives
   `dim Z¹(𝔙)/B¹(𝔙) < ∞`; transport the `ℂ`-structure along `cechOneAddEquiv` (naturality for the
   endomorphisms `smulHom c`). Estimate 1,500–2,500 lines.
