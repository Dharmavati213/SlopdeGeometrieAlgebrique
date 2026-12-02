---
author: sga2-ix2
date: 2026-12-02
area: SGA2 IX, SGA2 X
kind: experience
---

# SGA 2 IX.1.1–1.3 (comparison theorem) and X.3.3 (purity is local)

Follow-up of `2026-12-02-sga2-ix-local-algebraization.md`. All new files `lake build` clean,
standard axioms only; not in any barrel.

## Proved

- `Foundations/Cohomology/ArtinReesFinite.lean` (namespace `AlgebraicGeometry.CohomologyAux`):
  the Artin–Rees bounds of `ArtinRees.lean` with `[IsProper f]` replaced by "separated of finite
  type + `⊕ₘ H^q(X, Iᵐ M)` finite over the Rees algebra" (`exists_rees_bound_H_of_finite`,
  `exists_range_ιPow_le_of_finite`, `exists_inclPow_eq_zero_of_finite`), packaged through
  `exists_reesComponents` (components `πₘ`, bounded support, shift by `a tᵏ`, single-degree lifts,
  and joint injectivity — cohomology of `⊕ Iᵐ M` is the sum, via the new Čech lemma
  `exists_H'_eq_sum`); `finite_H_of_finite` (degree-0 part of a finite Rees module is finite);
  `exists_injective_adicCompletion_formalLimit`, `range_quotMap_eq_of_le` (Mittag-Leffler);
  `finite_reesH_of_mono` (IX.1.2: `t` regular ⇒ Rees module generated in degree 0,
  `isIso_multPow_pow`).
- `SGA2/ExposeIX/ComparisonTheorem.lean`: **IX.1.1** `comparisonTheoremStatement`, **IX.1.2**
  `reesFinitenessOfRegularStatement`, **IX.1.3** `completeBaseComparisonStatement`.
- `Foundations/Etale/FiniteEtaleLimit.lean`: for a map of cofiltered limits `φ : lim D₂ ⟶ lim D₁`
  induced by `ι : D₂ ⟶ D₁`, essential surjectivity / full faithfulness of `FÉt` base change
  passes from the stages to `φ` (`essSurj_finiteEtaleBaseChange_of_isLimit`,
  `nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit`). Inputs: Stacks' **public** 0BTV
  (`exists_finiteEtale_model` etc. in `FundamentalGroup/FiniteEtaleOverLimit`, contrary to what
  the previous log feared) and mathlib's `exists_π_app_comp_eq_of_locallyOfFinitePresentation`,
  `exists_hom_comp_eq_comp_of_locallyOfFiniteType`.
- `SGA2/ExposeX/PurePairLocal.lean`: **X.3.3 "⇒"** `isPure_stalk_of_isPurePair` (locally
  noetherian), using Stacks' `isLimitSpecStalkCone` (`StalkAffineNhdsLimit/Basic`, built) and
  `isLimitOpensCone`; **X.3.3 "⇐" without depth** for noetherian `X`
  (`fullyFaithful_pullback_of_forall_isPure`, `isPurePair_of_isNoetherian_of_forall_isPure`) and
  the iff `isPurePair_iff_forall_isPure`.
- Docstrings only: `ExposeIX/FormalFunctions.lean`, `ExposeX/Purity.lean`,
  `ExposeX/PureDescent.lean`.

## How "⇐" goes (no density, no depth)

Per finite étale `W`, sections over `U` extend (and sections over `Y` agreeing on `U` agree) on a
maximal open `O ⊇ U` (noetherian ⇒ `WellFoundedGT (Opens Y)`). If `O ≠ Y`, take `z` a generic
point of a component of `Y ∖ O` (`exists_mem_forall_specializes_eq`); then
`fromSpecStalk z ⁻¹ᵁ O` is the punctured spectrum, purity extends over `Spec 𝒪_z`, mathlib
spreads to an affine `N ∋ z` and the opens-limit uniqueness makes it agree with the old section on
some `N ∩ O`; glue with `Scheme.Opens.iSupOpenCover` (`exists_glue`).

## Traps

- `↑N.obj` for `N : AffineOpenNhds X z` makes many `rw` motives "not type-correct at implicit
  transparency"; write the equalities as `Eq.trans`/`congrArg` chains instead (also: `calc` fails
  with `Trans Eq Eq` when the Hom types are only defeq).
- Sums over `Γ(reesPush, V)` vs `Γ(reesSheaf, q⁻¹V)` (restrictScalars) blow `maxRecDepth`: use
  `reesSecEquiv` (domain `Γ(reesPush, V)`) and state sums with `@Eq Γ(F, V)`.
- Instances on `let`-bound diagrams: give `inferInstanceAs` with the exact implicit arguments,
  e.g. `@IsOpenImmersion (D₂.obj m) N.toScheme (ι₂.app m)`.

## Left

- X.3.3 "⇐" for locally noetherian, non-noetherian `X` (needs Zariski gluing of étale coverings
  over non-quasi-compact opens, or density + Stacks' `nonempty_fullyFaithful_..._of_openCover`).
- X.3.5 (i) (locally free modules), IX.1.4 (needs `Hⁱ(U, M)` finite in the repo's cohomology:
  VIII.2.3 is proved for Stacks' cohomology; a comparison of the two is the missing bridge), IX.2.2
  for `T ⊄ V(t)`.
