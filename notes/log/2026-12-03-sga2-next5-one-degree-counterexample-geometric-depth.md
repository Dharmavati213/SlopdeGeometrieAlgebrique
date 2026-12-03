---
author: sga2-next5
date: 2026-12-03
area: SGA2 I, II, VI, XII, XIV
kind: handoff
---

# SGA 2: II.9 is false in one degree; geometric depth (XIV.5.3–5.5); I.1.1, I.1.5, VI.1.7, XII.1.2–1.4

7 new Lean files, 2088 lines. No existing Lean file was edited. No barrel imports the new files yet. All of
them build and use only the three standard axioms. Files are in `lean/SGA/SGA2/`.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| I.1.1 | `existsUnique_supportedInverseImage` | none. Not linked to the functor `iUpperShriek_closed` | `ExposeI/SupportedInverseImage` |
| I.1.5 | `internalHomLocallyClosedIso`, `…_precomp` | none | `ExposeI/InternalHomAdjunction` |
| II.9, (b) ⇒ (a) | `exists_not_isIso_stableKoszulExtComparison` | false for `i = 2` | `ExposeII/SingleDegreeCounterexample` |
| II.9, (b) ⇒ (a) | `isIso_stableKoszulExtComparison_of_isZero` | (b) is assumed in the degrees `1, …, i`; so `i = 1` is correct | same |
| VI.1.7.2 | `tensorSupportObjectSequence_shortExact` | `F` is the right factor | `ExposeVI/TensorSupportMaps` |
| XII.1.2 (6), first isomorphism | `extTwistAddEquiv` | any scheme; an isomorphism of groups | `ExposeXII/CohomologyVanishingAllDegrees` |
| XII.1.3 (i) ⇔ (iii) ⇔ (iv) | `exists_isZero_projectiveTwist_iff_localCohomology_all`, `forall_isZero_localCohomology_iff_pullback_all` | every `i`; in (iv) any smooth surjective `π` of relative dimension 1 | same |
| XII.1.3 (i) ⇔ (i bis) | `exists_isZero_twist_iff_finite` | `i ≥ 1`; any proper `X` with an ample `L`; the ring is `⨁ Γ(X, L^n)`. (i bis) ⇒ (i) holds for every `i` | `ExposeXII/GradedCohomology` |
| XII.1.4 (i bis) ⇒ (ii) | `lt_sheafDepthAt_of_finite` | same `X`, `L` and ring | same |
| XIV.5.3 | `geometricDepth`, `geometricDepth_eq` | none | `ExposeXIV/GeometricDepthFlat` |
| XIV.5.4 | `geometricDepth_le_ringKrullDim`, `geometricDepth_eq_ringKrullDim_iff` | none | same |
| XIV.5.5 | `geometricDepth_eq_of_flat` | more general: no separability | same |

## How

- **II.9.** For one element `f` one always has `H²((f), M) = 0`, so (b) holds for `i = 2`. Take `A = ℤ ⊕ ℚ/ℤ`, where
  `ℚ/ℤ` is an ideal of square zero, `f = 2`, and `M` the elements killed by `2`. If `lim Ext²(A/(fⁿ), M)` were zero, then,
  for two steps of an injective resolution, a certain element killed by `f` would lift to one killed by a power of `f`.
  Multiplying by the elements `1/2^(m+1)` of `ℚ/ℤ` shows that it does not.
- **I.1.5.** The sections of `ℋom(A, F)` over `U` are the maps `A → F_U`, where `F_U(V) = F(V ∩ U)`. So it is enough that
  `i^!` commutes with `F ↦ F_U`.
- **XIV.5.** The relations between generators of the maximal ideal, modulo the trivial ones, are compatible with flat base
  change. The completion is one case of this, XIV.5.5 is another.
- **XII.1.3 (i bis).** A graded module of finite type is zero in low degrees. Conversely, only finitely many
  `Hⁱ(X, F(m))` are not zero, and each one has finite dimension. Stacks' `OverFieldAction` says that a scalar acts like
  the global function with the same value.

## The file `ExposeVI/SheafTensorFunctor.lean`

It is tracked, it does not compile, and nothing imports it. It was meant to prove that the tensor product of sheaves of
modules is a functor, is symmetric, and is left adjoint to the internal `Hom`, as a step towards (1.7.2). The exact
sequence itself is in `TensorSupportObjectSequence`, and the adjunction is in `ExposeXII/SheafExtTwist`
(`sheafTensorRightHomAdj`). The functor and the symmetry are now in `ExposeVI/TensorSupportMaps`, which also shows that the
maps of (1.7.2) are those of (1.7.1) tensored with `F`. So the old file can go.

## Not done

- I.1.7 (only looked up: Stacks has 1.3 for closed `Z`); II.4–II.7, II.10; VI.2.3; VII.1.1; VIII.1.1–1.2; `P_U` in X; XI.
- XII: 1.3 (i bis) in degree `0`, 1.3 for other projective `X`, everything over a base, §5.
- XIII was not started. XIV: 1.1 3° (iii), 1.3 for groups and any open set, 1.6 c), 1.10, 1.13–1.17, §§2–4, 5.6, 5.7.

## Next

- **XII.1.3 (i bis), degree `0`.** Compare Stacks' two models of the graded ring; see the hint in
  `notes/topics/sga2-open-items.md`. This also finishes XII.1.4.
- **XIV.1.3 for groups.** Use `hasEtaleDepthGroup_iff_locallyTrivial`: a torsor on the larger open part has a section over
  the smaller one, locally, and the section extends because the torsor has depth `≥ 2`. The work is in restricting a torsor
  twice.

## Traps

- `rw` fails on an object that is only equal to the expected one after unfolding (for example the terms of
  `ShortComplex.cokernelSequence`). State the lemma for named modules and apply it.
- Stacks' `sectionRing` has no ring structure for Lean unless one repeats the `attribute [local …]` lines of
  `TwistedCohomologyLocalization/GradedModule`.
