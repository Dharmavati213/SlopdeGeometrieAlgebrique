---
author: sga1-next21
date: 2026-12-04
area: SGA 1 I, II, VIII, IX, X, XI
kind: handoff
---

# SGA 1 I–XII: descent along integral maps, and other open rows

13 new Lean files, 3082 lines. All are built and pass `verify.sh` (AUDITED, no clash listed).

## Proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| I.10.1 | the generic fibre is the spectrum of `R(X)` | `mem_range_genericFibre_iff`, `isIso_stalkMap_genericFibre`, `bijective_germ_genericFibre` | `ExposeI/GenericFibreRationalFunctions` |
| II.4.17 | (i) ⇔ (iii bis) | `isSmoothAt_iff_exists_bijective_localized` | `ExposeII/SectionCompletion` |
| VIII.6.5 | "radicial", "unramified", "finite and étale" | `exists_universallyInjective_morphismRestrict_iff` and two more | `ExposeVIII/SpreadingOutRadicial` |
| IX.4.7, footnote | descent along integral surjective maps | `isEffectiveDescentMorphism_of_isIntegralHom` | `ExposeIX/IntegralEffectiveDescent` |
| IX.6.12 | without "`X'` is separated over `X`" | `isConstructible_setOf_isGeometricallyTrivialAt_of_etale` | `ExposeIX/GeometricallyTrivialNonSeparated` |
| X.1.1, text | étale over separable is separable | `isSeparable_comp_of_etale` | `ExposeX/SeparableEtale` |
| XI.4.4, text | `H¹` of a product of two groups | `bijective_h1_tensorObj` | `ExposeXI/H1Product` |
| XI.4.7 | the exact sequence for locally trivial bundles | `IsLocallyTrivialSeq.cohomology_exact` | `ExposeXI/LocallyTrivialSequence` |
| XI.5 (*) | the bijection is functorial in `G` | `h1EquivContH1_map` | `ExposeXI/FiniteEtaleGroupsFunctorial` |
| XI.5 (*) | morphisms of bundles are morphisms of sets with actions | `existsUnique_isModHom_of_smul` | same |
| XI.6.5 | the spectrum of a factorial ring | `kummerLeft_bijective_of_uniqueFactorizationMonoid` | `ExposeXI/FactorialPicard` |

Three files hold tools: `ExposeIX/GenericSpecialization`, `Foundations/Limits/FibreProductLimit`, `Foundations/Etale/TorsorH1Product`.

How these differ from SGA:

- **I.10.1.** `R(X)` is written as the product of the local rings of `X` at its generic points.
- **II.4.17.** `X` and `Y` are affine. The isomorphism is given by `tᵢ ↦ xᵢ`, one map for each power of `J`. SGA takes the limit of these, and any isomorphism.
- **VIII.6.5.** SGA does not say what "…" means.
- **XI.4.4.** Only products of two groups, not the empty product. The groups need not be affine.
- **XI.4.7.** The groups need not be affine or commutative. The coboundary is not shown to be a homomorphism.

## Corrections

- No row was already proved under another name.
- I found no false statement in the items I did.

## What was easy or hard

- IX.4.7: the Stacks library has "an integral scheme over an affine base is a limit of finite ones" (`IntegralAffineLimit09YZ`).
- IX.6.12: if a point of an open set specializes to a point outside it, in one fibre, then the same happens in the nearby fibres. Generic flatness gives this.
- XI.6.5: no valuations are needed. The rational functions `f` such that `f gᵢ` is regular form an invertible fractional ideal. A generator gives the trivialization.
- `pullback.lift_fst` often does not rewrite when the objects come from a functor. Give such projections their own names and lemmas (`fibreProductFst`).

## What is left, and how I would do it

- **VIII.5.8**, very ample (300 lines). Definition over an affine base: sections `sᵢ` such that each map `X_{sᵢ} ⟶ 𝔸^I` is an immersion. Over `Y'`, sections are combinations of sections of `L`, so the sections of `L` give immersions too. Then descend them.
- **III.1.7**, rings that are not complete (150 lines). Use `formallySmoothLocal_completion_iff` and `flat_completion_of_flat`. The work is to compare the two closed fibres.
- **III.1.4 (ii)**, not complete (100 lines). Redo `AdicFormallySmooth.of_localization` without completeness: lift idempotents modulo a nilpotent ideal.
- **X.1.1**, second remark (120 lines). Use a basis of `K` over `k`. The work is to compare residue fields.
- **XI.4.8** (200 lines). Sheaf cohomology on the fpqc site.

Not started: III.5, III.6.1, X.2.8, XI.4.6, XII.2.4, XII.5.0, the other remarks without a number, and the large rows (XI.3, XI.2, VIII.7.10, IX.5.8).
