---
author: sga2-next12
date: 2026-12-04
area: SGA2 VII, XI, XII
kind: handoff
---

# SGA 2 XII.5.2, 5.3 and 5.5 over any base; XII.1.3 (i bis); XII.4.2; XI.3.6; VII.1.5

10 new Lean files, 1966 lines. All build. `verify.sh` says AUDITED (174 declarations) and lists no new name clash. I changed no
tracked Lean file. No barrel imports the new files yet.

I worked on part (1) of my task and on three rows of part (2). I did nothing in parts (3), (4) and (5).

## Proved

"The graded ring" is `⨁ f_*(L^k)`, `k ≥ 0`. In SGA it is a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`.

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XII.5.2 | `forall_isCoherent_iff_isLocallyFiniteGradedDirectImage` | the graded ring; `f` is proper | `ExposeXII/GradedDirectImagesNoetherian` (affine base: `GradedDirectImages`) |
| XII.5.3 a) | `isLocallyFiniteGradedDirectImage_of_isCoherent` | the graded ring | same |
| XII.5.3 b) | `isCoherent_iff_isFiniteGradedImage` | the graded ring; degree `0` (false in other degrees) | `ExposeXII/GradedSectionsNoetherian` (affine base: `GradedSectionsCoherent`) |
| XII.5.5 | `vanishing_tfae_noetherian` | the graded ring | `ExposeXII/GradedSectionsNoetherian` |
| XII.5.11 2° | `universallyCoherentImage_iff_isCoherent` | over a field; `S'` affine; `g` need not be an open immersion | `ExposeXII/UniversalCoherenceField` |
| XII.5.11 2°, example | `exists_fibres_isCoherent_and_not_isCoherent` | none | same |
| XII.1.3, (i) ⇔ (i bis), all `i` | `isFiniteTotalGradedDirectImage_iff` | any proper `X` over a noetherian ring; the graded ring | `ExposeXII/TotalGradedDirectImages` |
| XII.1.5, last part | `exists_isZero_and_isFiniteGradedDirectImage_of_relativeDepth` | affine base; the condition on the depth, on all fibres | `ExposeXII/GradedDirectImages` |
| XII.4.2 | `isRegular_localization_reesAlgebra`, `isRegular_localization_associatedGraded` | a local ring; SGA reduces to it | `ExposeXII/NormalFlatnessRegularSequences` |
| XI.3.6 | `isParafactorialPair_of_flat` | none | `ExposeXI/ParafactorialFlatDescent` |
| VII.1.5 | `ContravariantDeltaFunctor.isCoherent_iff_quotient` | the values of `T` that occur are quasi-coherent; SGA's proof uses this | `ExposeVII/CoherenceDeltaFunctor` |

General tools:

- `Foundations/Cohomology/LeftExactHomologyEdgeNaturality`: the edge map `Rⁿ(F ⋙ G) → RⁿF ⋙ G` is natural in `G`.
- `rightDerivedPushforwardFlatIso`: direct images commute with flat change of base.
- `isInvertibleModule_of_pullback_of_flat`: "invertible" descends.
- `isWeaklyRegular_of_exact`, `isWeaklyRegular_of_sum`: regular sequences on extensions and on sums.

## How

- **XII.5.3 b).** `G` is the sheaf on `X = Proj` of the graded ring that belongs to the graded module `⨁ Γ(X, G(m))`. Stacks has
  this (Tag 01QJ). This is shorter than the old hint.
- **XII.5.2.** Write `Rⁱh_*(F(m))` as the derived functor of `N ↦ f_*((g_*N)(m))`. Then a section of `L^k` acts by a map of
  functors. So the map to `f_*((Rⁱg_*F)(m))` is compatible with it, and no construction of a graded module is needed. "Of finite
  type" is written with generators.
- **XI.3.6.** SGA's proof. The direct image of an invertible module is invertible, because it is so on `X₁`.

## Not done

- XII: 5.9 for other `F`, 5.10 (ii), 4.10, 5.6, 2.6; 2.x, 3.x and 4.9 over any base; 1.5 in one degree.
- I–XI: all other rows. I did not reread the Lean statements of I–VI against the text.
- XIII, XIV, the Lean counterexamples for XII.4.9 b) and XII.5.7: nothing.

I looked at XIV.1.3 for groups and at XII.2.6. Both are longer than the list says. The reasons are in the hints of
`notes/topics/sga2-open-items.md`.

I found no new mistake in SGA, except that VII.1.5 needs quasi-coherent values in its proof. I have no counterexample.

## Traps

- There are two tensor products of modules in Stacks. `AlgebraicGeometry.schemeModulesMonoidal` is the one that agrees, by `rfl`,
  with `twistPow` and `twistPowFunctor` of this repository.
- `rw` often fails on these twists, because two types agree only after unfolding. State the equation with `have … := rfl` first, or
  use `.trans`.
- `kernel` and `⨁` of modules may be read in the wrong category. Name them: `let K : X.Modules := kernel π`.
- A quotient of a Rees algebra slows the search for instances a lot. Prove the lemma for any algebra first.

## Mistake of mine

I wrote scratch output to `a.log` many times over. Nothing was lost, but an error from an earlier check could not be read again.
