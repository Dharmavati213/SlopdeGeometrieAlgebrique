---
author: sga2-next24
date: 2026-12-04
area: SGA2 XIV
kind: handoff
---

# SGA 2 XIV.4.2 (ii) ⇒ (i) over a complete strictly local base, from 3.1 and a duality `…Statement`

I wrote 1 new Lean file, 152 lines. It builds. `verify.sh` says AUDITED (51 declarations) and lists no clash. I
changed no tracked Lean file, and no barrel imports the new file yet. The module list is
`scratchpad/sga2-next24/modules.txt`. This continues sga2-next23 and the plan of sga2-next19.

## Proved

| Statement | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| SGA 5 I 3.4.3, 1.12, 4.5.3, in the two forms XIV.4.2 uses them | `EtaleLocalDualityStatement` (a `Prop`, not proved) | keeps only "zero iff zero" from each duality isomorphism, in a range of degrees: (a) 4.2.2: `prof_x(F) ≥ k - δ(x)` iff `ℋ^q(D F)` has zero stalks over `x` for `q > -k - δ(x)`; (b) `prof_t(R_!f₁(F|U₁)) ≥ k` iff `Hⁱ(U₁, D F) = 0` for `i > -k`, for every étale `U₁ → U`. Also: `D F` is bounded below with torsion cohomology. Base: `Spec A`, `A` complete, strictly henselian, noetherian, `ℚ ⊆ A`; `m` a prime power; `F` bounded with constructible cohomology | `ExposeXIV/LocalDualityStatement` |
| XIV.4.2, (ii) ⇒ (i) | `hasEtaleDepthComplex_derivedLowerShriek_of_pointDelta` | only over a complete strictly local excellent base, `T = {t}` (part 2° of SGA's proof); uses `AffineLefschetzStatement` and `EtaleLocalDualityStatement`; `F` bounded (SGA truncates); `R_!` through any compactification; `δ_t(u)` is `pointDelta` | same |
| `δ(x)` is a natural number over a noetherian local base | `exists_pointDelta_eq_natCast` | tool | same |

## How

SGA's proof, part 2°: (ii) plus clause (a) gives `(**)`, the vanishing of the stalks of `ℋ^q(D F)`. Then 3.1, through
next20's `subsingleton_etaleDerivedCohomology_of_pointDelta_le`, gives `(***)`: `Hⁱ(U₁, D F) = 0` for `i > -n`. Clause
(b) turns `(***)` into (i). The whole proof is 15 lines once the statement is written down.

## Rows corrected

- XIV 4.2–4.9: 4.2 (ii) ⇒ (i) over a complete strictly local base is done; what 4.2 and 4.3 still need is listed.
- I–VII: I did not reach the small rows. I checked by grep that none is proved under another name. `HigherVanishingOnStructure`
  (III.3.12) and `KoszulSupportedComparison` (II.5) only cover cases the rows already name. The rows are unchanged.
- I found no misquoted statement in XIV.4.2–4.9; checked against `translation/SGA2/ExposeXIV/en-4a.tex`, `en-4b.tex`.

## Not done, and the next step

1. **XIV.4.3 over the same base (M, about 300 lines).** You need `Hⁱ(U, D F) = 0` for `i > -n + c`. Then clause (b)
   with `e = 𝟙 U` and `k = n - c` gives 4.3.
   - Pass from `D F` to the sheaves `G = ℋ^q(D F)` with `subsingleton_etaleDerivedCohomology_of_isGE` and
     `subsingleton_etaleDerivedCohomology_single` (`AffineLefschetzComplexes`).
   - For one sheaf, do induction on the number of affine opens. The step is Stacks'
     `MayerVietoris.subsingleton_cohomologySup_of_subsingleton` (`ClosedFibreTwoChartVanishing`, built). It lives on
     Stacks' one-universe model `MayerVietoris.Site X`; read `G` there with `mayerVietorisRestrict`. Intersections of
     affine opens are affine (`IsAffineOpen.inf`, `U` is separated). Write `U₀ ⊓ (U₁ ⊔ … ⊔ U_c)` as
     `(U₀ ⊓ U₁) ⊔ … ⊔ (U₀ ⊓ U_c)`.
   - Base case: `subsingleton_opensCohomology_of_subsingleton_H_smallEtale` (`OpensAcyclicityTransport`, built) needs the
     vanishing for `smallEtaleOpensRestrict U V G`. But 3.1 (`subsingleton_sheafH_of_pointDelta_le`) gives it for
     `smallEtalePullbackAb V.ι G`. **Missing piece:** `smallEtalePullbackAb V.ι ≅ smallEtaleOpensRestrict U V` (inverse
     image along an open immersion is restriction). I found it nowhere in Stacks or the repo. Instead, you could prove
     that the restriction is torsion and has the right support, and call `AffineLefschetzStatement` on `V` directly.
   - Last step, from the model's cohomology over `⊤` to `H(U, G)`: `cohomologyTopIsoH` and
     `subsingleton_H_of_subsingleton_H_restriction_of_isDenseSubsite`. `subsingleton_H_smallEtale_of_affineOpens_acyclic`
     (`DenseSubsiteSheafVanishingTransport`) shows how they fit together.
2. **4.4 and 4.6** then follow over the same base: 4.4 from 4.3 and 4.1 (i) ⇒ (iii) with `S' = S`. 4.6 is the case of a
   separably closed field of characteristic 0 (`T = S`, so `δ_t(u) = deg.tr. k(u)/k`).
   - Over any field and any base: you need the reduction 4.2.1. That needs base change of `R_!` along
     `S' → S`, the completion of a strict localization. Stacks Tag 0F7L, `derivedLowerShriekBaseChangeIso`, covers
     `D⁺_tors`. It also needs XIV.1.16, and XIV.2.2.1 with excellence.
   - With remark 4.2.3 (a dualizing complex on `S`), you can skip the completion. Then the statement must be
     restated for a strictly local `A` that has a dualizing complex.
3. **4.2 (i) ⇒ (ii)** needs 3.6 or 3.7 (i) ⇒ (ii) for `D F` (XL, resolution).
4. **4.5, 4.8, 4.7, 4.9** come after 4.3–4.4, as in the row.

## Stacks modules

I requested `StacksFrontier.AlgebraicGeometry.EtaleCohomology.MayerVietorisAbsolute`. It turned out not to be needed:
`ClosedFibreTwoChartVanishing` and `OpensAcyclicityTransport` are already built and suffice.

## Traps

- `[StrictlyHenselianLocalRing A]` already gives `IsLocalRing A`. The linter flags an extra `[IsLocalRing A]` as
  overlapping.
- `puncturedSpec A` (the complement of the closed point) already exists in `EtaleDepthPointwise`.
