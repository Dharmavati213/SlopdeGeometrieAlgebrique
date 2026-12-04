---
author: axiom-xiii32
date: 2026-12-04
area: SGA1 XIII §§2, 4
kind: handoff
---

# XIII tame coverings and tame torsors, and 4.4 and 4.5 for normal crossings over any base

14 new files, all in `lean/SGA/SGA1/ExposeXIII/`. All are built. No existing Lean file was edited. No new mistake in SGA was found, and no open row was already done under another name.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 2.0.3, last claim | tame over a tame extension means tame | `IsTameAlgebra.of_isTameExtension_of_tensorProduct` | `TameTransitivity` |
| 2.1.4 | twists of tame torsors are tame, for every sheaf of groups; a change of group keeps tame torsors tame | `isTamelyRamifiedSheaf_groupSheaf_of_torsor`, `map_mem_H1Tame` | `TameQuotients` |
| 2.1.6, first sequence | `R¹` of the direct image is the tame, locally trivial part of `H¹` | `h1TameEquiv` | `TameExactSequence` |
| 2.1.3 | the tame coverings form a Galois category; its group is a quotient of `π₁(U)` | `galoisCategory_tameCoverings`, `surjective_toTameFundamentalGroup` | `TameGaloisCategory` |
| 2.8 for groups | the specialization maps of `R¹_tame` are injective, over any base | `exists_iso_of_specialization_of_isTame` | `TameSpecializationInjective` |
| 4.3.1 | a section comes from a covering | `exists_covering_of_section` | `RigidTorsorSection` |
| 4.8 | "topologically of finite presentation" | `IsProLFinitelyPresented.closedCoinvariants` | `ProLFinitePresentation` |
| 4.7.1, profinite groups | the pushout of topological groups | `existsUnique_continuous_closedPushout` | `CoinvariantsPushout` |
| — | near a point of the divisor there is a smooth map to an affine space which gives the divisor | `exists_smooth_chart` | `NormalCrossingsSmoothCharts` |
| — | such a chart comes from a noetherian base | `exists_chart_model` | `NormalCrossingsModel` |
| — | a divisor with normal crossings in a proper smooth scheme comes from a noetherian base | `exists_normalCrossings_noetherianModel` | `NormalCrossingsNoetherianModel` |
| 2.8, constant sheaf | `f_* C` is locally constant, over any base, `U ≠ X` | `isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup` | `NormalCrossingsAnyBase` |
| 2.9, constant group | `R¹f_* C` is locally constant, over any base, `U ≠ X` | `isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup` | `NormalCrossingsAnyBase` |
| 4.4, third part | the exact sequence, over any connected base, if `Z` is smooth | `isProLExact_restrict_of_isProper_of_smooth` | `NormalCrossingsExactAnyBase` |
| 4.4, the last sentence | the short exact sequence, over any connected base | `isProLShortExact_restrict_of_isProper_of_smooth` | `NormalCrossingsExactAnyBase` |
| 4.5, normal crossings | the semidirect product, over any connected base | `isSemidirectBySection_restrict_of_isProper_of_smooth` | `NormalCrossingsExactAnyBase` |

Useful for others:

- The inclusion of the complement of a divisor with normal crossings is quasi-compact (`quasiCompact_ι_of_isNormalCrossingsSupport`).
- The quotient of a torsor by a subgroup is unique, and it is locally constant if the groups are constant and finite (`nonempty_iso_of_isQuotient`, `isLocallyConstantFiniteSheaf_of_isQuotient`).
- After a change of base, a torsor comes locally from a torsor (`exists_isR1Inverse_local`). This works for any inverse image of the group.
- The sheaf of the automorphisms of `P` is the quotient of `P × P` by the diagonal (`isQuotient_homSheaf_self`).

## How the statements differ from SGA

- 2.1.4: all torsors are left torsors. The hypothesis "`F` is tame" is not needed when an `F`-torsor is tame, because it follows.
- 2.1.6: the last map of the sequence is replaced by "trivial locally on `X`". The second sequence is not written.
- 2.8 for `R¹_tame`: groups only, for torsors on `U` over `S`, without "resp.".
- 2.8 and 2.9 over any base: only constant sheaves. SGA allows every tame locally constant sheaf.
- 4.3.1: the sheaves of automorphisms are assumed locally constant finite. SGA assumes constructible and uses 1.16.
- 4.4, third part, over any base: `Z` is smooth. In SGA, `Z` is flat with separable fibres. The last sentence of 4.4 has no such difference, because `Z` is then smooth.

## How it works

1. Near a point of the divisor, take a smooth map from an étale neighbourhood to an affine space over the base. The divisor is the inverse image of the coordinate planes.
2. Such a map comes from a finitely generated subring. So does the equality of the two open sets. Finitely many charts cover the divisor, so one subring is enough.
3. `R¹f_* C` commutes with every change of base, so 2.9 for a constant group follows from the noetherian case.
4. For 4.4, a torsor `P` on `X` need not come from the noetherian base. But it does so locally on `S`, because the base change map for `R¹` is surjective. So the direct image of `P/H` is, locally on `S`, the inverse image of a locally constant sheaf.
5. The two families of sheaves in the hypotheses of 4.3 are of the form `P/H`.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 4.4, third part, `Z` flat | in `exists_proper_smooth_limitModel`, use limits of flat morphisms and of reduced connected fibres | 200 |
| 2.8, 2.9 over any base, any tame sheaf | a tame covering comes, locally on `S`, from a noetherian base: use a Galois closure and `exists_isR1Inverse_local` | 400 |
| 1.5 c) for groups, which gives 2.10 from `S` | the form with `homSheaf`, and `IsSurjectiveBaseChangeR1` | 250 |
| 1.8 for stacks, dimension ≤ -1 | where two sections agree is open; remove the closed image of the complement | 100 |
| 1.8 relative to `S`, 1.17, extension of a small stack | shrink the hom sets (`ShrinkHoms`), then the pullback of stacks in Stacks | 1500 |
| 1.2, 1.3.1 | a big presheaf from the uniqueness of `sheafUnitMap` | 400 |
| 5.6.1, the limit | make `isPullback_globalKummer` natural | 120 |
| 2.1.6, second sequence | write it as sheaves on `T` | 80 |
| 4.7.4 without "flat", 5.3, 5.4, 4.5.2 for twisted groups, 3.x, 4.6 in characteristic `p`, 6.1–6.3, 2.12 in other universes, counterexamples to 2.5 and 2.11 | not started | — |

## Lean lessons

- Do not mix `pullback.fst M.hom (E.map a.hom)` with the objects of `baseChangeDiagramOver`: `rw` fails. Give the map a name with its type (`let pX a : D.obj a ⟶ M.obj := ...`) and prove its equations once.
- If a theorem about an open `Γ(S, V)` is slow, first prove it over `Spec A` for a variable `A`, then apply it.
- `Algebra`-shaped instance searches on `U.hom` with `U : S.Etale` can time out. Write `let e : U.left ⟶ S := U.hom` first.
- A long proof with many `choose` runs out of heartbeats. Move the gluing step, the chart step and the base change step to lemmas.
- `P.smul _ g x` can pick the wrong object. Write the object: `P.smul (op ((Scheme.Etale.map e).obj W)) g x`.
- The sheaf of the locally constant functions with values in a finite set `M` is `locConstGroup` for any group structure on `M` (`nonempty_group_of_finite`).
