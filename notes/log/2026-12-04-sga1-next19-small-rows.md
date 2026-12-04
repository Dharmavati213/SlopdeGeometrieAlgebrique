---
author: sga1-next19
date: 2026-12-04
area: SGA 1 II, V, VIII, IX, XII
kind: handoff
---

# SGA 1 I–XII: the small open rows

10 new Lean files, about 2600 lines. All are built and pass `verify.sh` (AUDITED, no name clash).

## Proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| II.4.9 | the four conditions are equivalent | `formallyEtale_coordinates_tfae` | `ExposeII/CoordinatesMinimalGenerators` |
| II.4.9, last sentence | the `gᵢ` give a basis of `J/J²` | `exists_basis_cotangent` | same |
| II.4.11 | the four conditions are equivalent | `minimalGenerators_tfae` | same |
| II.5.6 | for a local Artin ring `K` | `isSeparable_tfae_of_isArtinianRing`, `isSeparable_iff_exists_bijective_powerSeriesMap` | `ExposeII/FieldArtinian` |
| V.6.12, first sentence | an object that is no `H(X)` | `exists_injective_autWhiskerLeft_and_isEmpty_iso` | `ExposeV/ExactFunctorsExample` |
| VIII.1.12 | descent over schemes, also for rank `n` | `exists_finite_modules_of_descentData` | `ExposeVIII/LocallyFreeRankDescent` |
| VIII.5.1 a) | ringed spaces | `epi_toShHom` | `ExposeVIII/EffectiveEpimorphisms` |
| VIII.5.1 b) | schemes, locally ringed spaces, ringed spaces | `isColimit_cofork_scheme` and two more, `effectiveEpi_of_isQuotientMap` | same |
| VIII.6.5 | "quasi-affine" and "affine" | `exists_isQuasiAffineMorphism_morphismRestrict_iff`, `exists_isAffineHom_morphismRestrict_iff` | `ExposeVIII/QuasiAffineSpreadingOut` |
| IX.1.1, 1.2, 1.9 | SGA's étale is mathlib's étale; étale at a point; étale coverings of a scheme | `isEtaleAt_iff`, `isEtaleAt_iff_flat_and_isUnramifiedAt`, `isFinite_and_etale_iff` | `ExposeIX/EtaleDefinition` |
| IX.6.4 | a point with radicial residue field | `exists_section_etaleFundamentalGroup_map_of_isPurelyInseparable` | `ExposeIX/RadicialSection` |
| XII.3.3 | both examples | `exists_isLocalIsomorphism_map_and_not_isLocalIso`, `exists_isClosedEmbedding_map_and_not_isClosedImmersion` | `ExposeXII/MorphismComparisonExamples` |
| XII.5.1 | coverings of `X^an`, `X` not separated | `analyticRiemannExistence_anyScheme` | `ExposeXII/RiemannAnalyticAnyScheme` |

How these differ from SGA:

- **II.4.9, II.4.11.** They are about the local ring of `X` at `x` and the ideal `J` there, as in `Coordinates`. The point lies on `Y`.
- **II.5.6 (iii).** The completion is computed in the local ring at the diagonal point. This is the convention of `DifferentiallySmooth`.
- **VIII.6.5.** Stronger than SGA: no noetherian base and no finite type, only quasi-compact and quasi-separated. SGA also writes "resp. …". I did only "quasi-affine" and "affine" ("finite" was done before).
- **IX.1.2.** The local rings are those of an open neighbourhood `W` of `x`. They are the local rings of `X`.
- **IX.6.4.** `S` is given with a surjective closed immersion `Spec k ⟶ S`.
- **XII.5.1.** "Finite" means: proper, finite fibres, and separated. This is the notion of XII.3.2 (vi).

## Corrections of the open rows

- XII.3.3 a): the row said that `f` is not étale. That cannot happen (XII.3.1 (iii)). SGA says that `f` need not be a local isomorphism.
- II.5.6: "the transcendence degree over `K`" in the text is a misprint for "over `k`".
- No row of mine was already proved under another name.

## What was hard

- `rfl` between composites of maps of `π₁` used 13.9 GB of memory. I stopped it. The lemma `ExposeV.autMap_comp` does the same at once. Never use `rfl` there.
- `IsZariskiLocalAtSource @Etale` is not found by instance search. Use `HasRingHomProperty.instIsZariskiLocalAtSource`.
- `pullbackFreeIso` is a Stacks name. Mine is now `pullbackObjFreeIsoFree`.

## What is left, and how I would do it

- **I.8.2** (200 lines). Choose `b ∈ B₀` whose powers are a basis at `y`; they are a basis near `y`. Lift its polynomial to a monic one, then shrink, since a finite map is closed.
- **I.10.1** (200 lines). Compare the normalization in `X` with the one in `K(X)` on affine opens: `X` is normal. If `X` is not quasi-compact, glue.
- **II.4.17 (iii bis)** (150 lines). Spread out a regular system of generators to `A_g`, with `g` a multiple of `σ(g)`.
- **XI.6.1–6.3** over a scheme. Define `μ_n` by base change from `ℤ`. "Order exactly `n` on each component" is the same as "primitive in every residue field": the place where `ζⁱ = 1` is open and closed.
- **VIII.5.8**, very ample. There is no notion of "very ample" in the Lean files of SGA 1 and the foundations.

Not started: III.1.4–1.7, III.5, V.5.10, 5.11, IX.4.7 (footnote), IX.6.2, 6.12, X.2, XI.4–6, XII.2.4, 5.0, all remarks without a number, and the four large rows (XI.3, VIII.7.10, XI.2, IX.5.8).
