---
author: sga2-x
date: 2026-12-02
area: SGA2 X
kind: experience
---

# SGA 2 X started on SGA 1's infrastructure: Lef/Leff, purity, X.3.10

New directory `lean/SGA/SGA2/ExposeX/` (namespace `SGA.SGA2.ExposeX`, SGA 1 conventions, no
import of SGA 2 I–VII). Four files, all `lake build` clean, 102 declarations audited: only the
three standard axioms. Not in any barrel yet.

- `FormalCompletion.lean`: X.1.1 proved (`isEquivalence_formalFiniteEtale_toZero`), X̂ as the
  tower `V(ℐ^{n+1})` (`infinitesimalNeighbourhoods`), via Foundations' `FormalFiniteEtale` and SGA 1
  IX.1.7.
- `LefschetzCondition.lean`: `Lef` (per open `U ⊇ Y`, Stacks' `SectionsCompleteFiniteLocallyFree`
  of `Y ⟶ U`) and `Leff` (+ `IsNeighbourhoodCompletionFiniteLocallyFree` for every finite locally
  free adic system). X.2.3 (i) (`L_U`, `E_U`), X.2.4 (Y/U/X connectedness, étale covers), X.2.5,
  X.2.6 first half, X.2.6 injectivity (`Leff.eq_one_of_forall_map_eq_one`);
  `ProfiniteLimitStatement` for the rest. Key bridge: `Lef.finiteLocallyFreeComplete`
  (per-`U` ⇒ Stacks' colimit condition (3) of 0EK2), hence `Leff` ⇒ hypothesis of 0EK1.
- `Purity.lean`: `IsPurePair`, `IsPure` (X.3.1/3.2), `isPure_iff_hasPurity` at depth ≥ 2 (Hartogs
  full faithfulness proved here: `fullyFaithful_pullback_of_isIso_appTop`), X.3.4 (i)/(ii),
  X.3.7 (connectedness general, π₁ for affine X), X.3.8; X.3.3, 3.5, 3.6, 3.9 as statements with
  the Stacks-provable halves.
- `LefschetzTheorem.lean`: X.3.10 in general (`isEquivalence_pullback_of_leff`, π₀, π₁), with
  SGA's hypotheses on local rings (Stacks' complete-intersection notion); X.2.1, X.2.2 as
  statements.

## What was hard

- Kernel deterministic timeout when applying `IsGlobalSectionsComplete` of the concrete tower
  `nbhdTower Y.subschemeι V' hV'` (elaboration was fine). Fix, as the Stacks files advise: state
  the argument for an abstract `InfinitesimalTower` (`eq_of_isGlobalSectionsComplete`,
  `injective_sectionsAt_of_factor`) and only instantiate. Also avoid `let`/`set` for opens and
  modules in such proofs (elaboration timeout at `whnf`).
- `rw` of `W` inside `X.homOfLE (hle : V.ι ''ᵁ W ≤ V) ⁻¹ᵁ W` fails (motive); prove the statement
  for the rewritten form and `rwa` the whole subterm.
- Stacks' `LocalLefschetzSituation.quotientRing` instances are not found for an anonymous
  constructor `⟨A, t, ht⟩`; quantify over `S : LocalLefschetzSituation` instead.

## What's left (next steps)

X.2.1/X.2.2 proofs need SGA's depth hypotheses translated into Stacks' `depth + dim > c` /
finiteness of `H^{1,2}_𝔪` (VIII.2.3, localization inequality for depth); X.2.6 surjectivity onto
`lim π₁(U)` (compactness); X.3.3 (⇒, and FF for non-affine `V`: gluing of sections of finite étale
covers); SGA's absolute complete intersection ⇒ `IsCompleteIntersectionRing` and ⇒ depth = dim
(would remove `hdepth` from `isPure_of_isCompleteIntersectionRing`); finite flat coverings `P_U`.
