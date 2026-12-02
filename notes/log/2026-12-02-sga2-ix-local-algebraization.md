---
author: sga2-ix
date: 2026-12-02
area: SGA2 IX, SGA2 X
kind: experience
---

# SGA 2 IX local (1.5, 2.2, 2.3) and X.3.3/3.5–3.7/3.9 on Stacks

New directory `lean/SGA/SGA2/ExposeIX/` (namespace `SGA.SGA2.ExposeIX`, SGA 1 conventions) and two
new files in `ExposeX/`. All `lake build` clean, 184 declarations audited (standard axioms only),
no clash with sga2-x2's files (checked by importing all SGA 2 VIII–XI modules together). Not in
any barrel yet (there is no `SGA/SGA2/ExposeIX.lean`).

- `ExposeIX/RegularQuotient.lean`: `Spec A` is locally immersible in a regular scheme when `A` is a
  quotient of an `IsRegularRing` (so VIII.2.3 applies); dualizing complex from 0FIX (1);
  `codimInClosure_eq_ringKrullDim` (`c(x) = dim A/𝔭_x` for `T = {𝔪}`, via Stacks'
  `topCodim_closureSingleton_eq_height_of_coe_eq`), so SGA's `T'` is `{dim A/𝔭 = 1}`.
- `ExposeIX/Comparison.lean`: **IX.1.5** (`isIso_globalToFormalSections_of_le_depth`) from 0EIG.
  Condition (2) of 0EIG (associated points have `dim A/𝔭 > cd + 1`) comes from VIII.2.3 (ii)⇒(i):
  `depth F_x + dim A/𝔭_x > 2` everywhere and `depth = 0` at associated points. So `t` `F`-regular
  is not needed (dropped, docstring says so). Condition (3): Stacks'
  `ringKrullDim_quotient_le_one_of_forall_prime_eq`.
- `ExposeIX/Existence.lean`: **IX.2.2** for `T = V(𝔞) ⊆ V(t)` and **IX.2.3**
  (`essImage_completionFunctor_of_le_depth`, `…_of_isLocalRing`). "`t` is 𝔉-regular" is Stacks'
  `HasPrincipalShortExactSequences` (exactness of `0 → F_n →ᵗ F_{n+1} → F₀ → 0`, equivalent);
  `H⁰, H¹(U, F₀)` finite from VIII.2.3 (ii)⇒(iv) at `n = 2` + `finite_openCohomology_iff_isCoherent`;
  then 0EKZ's essential-surjectivity half and 0EIL. No dualizing complex needed. IX.2.1 stated
  only in the principal/`t`-regular case (`PrincipalExistenceTheoremStatement`).
- `ExposeIX/FormalFunctions.lean`: IX.1.1 (φ side, affine base, Rees-finiteness via the repo's
  `CohomologyAux.reesSheaf`), IX.1.2, IX.1.3, IX.1.4 as `…Statement`s; IX.1.3 ⇐ IX.1.1 proved.
- `ExposeX/PureDescent.lean`: `isIso_unit_iff_bijective` (𝒪_X ≅ i_*𝒪_U ⇔ restriction bijective on
  every open); X.3.5 (ii)⇔(iii) (0EY0 (3) applied to `Stacks.Ample.unitModule`, 0E9I);
  `fullyFaithful_pullback_of_bijective` (U dense; affine opens by `fullyFaithful_pullback_of_isIso_appTop`,
  glued by Stacks' `nonempty_fullyFaithful_finiteEtaleBaseChange_of_openCover`); **X.3.6**
  (`pureDescentStatement`), **X.3.7** general, `IsPurePair.mono`, **X.3.3 "⇐"** for noetherian `X`
  with depth ≥ 2 on `Z`. Public helpers `isEquivalence/nonempty_fullyFaithful/essSurj_pullback_iff_of_fac`
  (FEt base change along `e.hom ≫ g`, `e` iso).
- `ExposeX/PurityHypersurface.lean`: **X.3.9** in full (`purityHypersurfaceStatement`): (i) SGA's
  square argument with `b` FF from sga2-x2's X.2.1 (`Lef` ⇒ FF of `Y.subschemeι`, transported to
  Stacks' `U₀ToU` via `ker_U₀ToU` + `asIso toImage`); (ii) `d` FF from the square, ess. surj. by
  0BPC (existing `hasPurity_quotient_of_isPure`); `IsPure.of_ringEquiv`. Imports
  `ExposeXI.eq_maximalIdeal_of_lt_of_forall_lt` (commutative algebra; could go to Foundations).
- Edited docstrings only in `ExposeX/Purity.lean` (statements now proved point to their proofs).

## What was hard / traps

- `Spec (.of A)` points vs `PrimeSpectrum A`: `rw` with `specializes_iff_mem_closure`,
  `Set.mem_singleton_iff` fails (instance paths differ); use the lemmas as terms (`.mp`), `change`,
  and state ring facts for `PrimeSpectrum A` then apply with `@lemma … (PrimeSpectrum.isPrime x)`.
- `lake env lean` uses the *built* oleans of imports: after editing a helper file rebuild it.
- `F.IsCoherent` means the repo's class when Foundations is imported and Stacks'
  `SheafOfModules.IsCoherent` otherwise (VIII and IX files do not import Foundations' Statements);
  write `SheafOfModules.IsCoherent` explicitly.
- A pure local ring need not have depth ≥ 2 (`k + (x,y)k'[[x,y]]`, `k'/k` purely inseparable), so
  X.3.3 "⇐" cannot get full faithfulness from depth in general.

## What's left / next

- X.3.3 "⇒", and "⇐" without depth: need `Et(Spec 𝒪_{X,z}) = colim_{V ∋ z} Et(V)` for sections and
  covers (the 0EY7 spreading machinery is private in Stacks); Stacks' `GlueingNearClosedPoints/`
  might give the closed-point case.
- IX.1.1 φ side: `Foundations/Cohomology/ArtinRees.lean` uses `[IsProper f]` only for
  Rees-finiteness, compactness, local noetherianity and separatedness; generalizing
  `exists_rees_bound_H`/`exists_range_ιPow_le`/`exists_inclPow_eq_zero` to
  `ReesFinite` + separated of finite type proves `ComparisonTheoremStatement` (≈300 lines).
- IX.1.4 in degrees `> 0`: 0EKM is in a Čech model; IX.1.4 degree 0 for non-local `A` lacks a
  dualizing complex (0EIG); IX.2.2 for `T ⊄ V(t)`: identify the two formal completions.
