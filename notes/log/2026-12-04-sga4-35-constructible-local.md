---
author: sga4-35
date: 2026-12-04
area: SGA4 IX XIV XVI
kind: handoff
---

# SGA 4 IX 2.4 (ii) for `IsConstructibleSheaf`, and XIV 1.1 for sets over any base

I wrote 2 new files, 239 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (8 declarations). It prints "211 clashes"
and, after its filter, lists no name of mine. My module list is `scratchpad/sga4-35/modules.txt`.

## What is proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| IX 2.4 (i), the gluing step | `isConstructibleSheaf_of_isCompact_cover` | IX `ConstructibleLocal` | none: `X` quasi-separated, a finite cover by quasi-compact open sets (SGA: affine ones) |
| IX 2.4 (ii) | `isConstructibleSheaf_of_iSup_eq_top` | same file | `X` is quasi-compact and quasi-separated, because `IsConstructibleSheaf` is defined only there |
| IX 2.3 = 2.4 (i) | `isConstructibleSheaf_iff_forall_affineOpens` | same file | `X` quasi-compact and quasi-separated: SGA's definition (on each affine open) agrees with `IsConstructibleSheaf` |
| IX 2.4 (ii), any `X` | `isConstructibleSheaf_etalePullback_ι_of_forall_affineOpens` | same file | SGA-constructible on `X` gives constructible on each quasi-compact quasi-separated open set |
| XIV 1.1, sets | `isConstructibleSheaf_etalePushforward_of_isProper_of_forall_affineOpens` | XIV `ConstructibleDirectImageAnyBase` | none: any base, `f` proper of finite presentation, SGA's definition in the hypothesis and the conclusion |

All of this is for the repository's `IsConstructibleSheaf` (values in `Type u`). For Stacks' notion (`Type (u + 1)`), IX 2.4 (ii)
was already proved (`isConstructible_iff_forall_openCover`, IX `ConstructibleSetsFunctoriality`).

Rows: I deleted the XIV 1.1 row for sets and changed the XIV header. I added the new names to the IX 2.3–2.8 row. I found no
mistake in SGA.

## How the proof goes

It is SGA's proof. Number the open sets `U 0, …, U (m-1)`. The pieces of `X` are the pieces of each `U k`, minus
`U 0 ∪ … ∪ U (k-1)`. To cut an immersion down to the part outside an open set, take the reduced closed subscheme on the
complement (`exists_isClosedImmersion_range_comp_eq_diff`, with `IdealSheafData.vanishingIdeal`). A piece is constructible in
`X` because a quasi-compact open subset of a quasi-separated space is retrocompact (mathlib `IsConstructible.image_of_isOpenEmbedding`).

## What was hard

Nothing. The first file passed on its second check. Note: `iSup_affineOpens_eq_top` is in the namespace `AlgebraicGeometry`,
not `AlgebraicGeometry.Scheme`, so write `iSup_affineOpens_eq_top X`, not `X.iSup_affineOpens_eq_top`.

## Not done, and why

The rest of my task was too large for what was left of my context. I started none of it. What I found:

- **XIV 1.1 for groups.** SGA's proof (1.6–1.10) needs: twisting a sheaf by a torsor (1.8, 1.9); the exact sequence
  `0 → R¹f_* π_* F → R¹(fπ)_* F → f_* R¹π_* F` (XII 3.2); Chow's lemma and a reduction to projective morphisms of relative
  dimension 1 (1.10). The sga4-20 plan (specialization maps, reduced fibres, noetherian induction) avoids twisting, but still
  needs the generic step: over an integral noetherian `S`, `R¹f_* F` is locally constant with finite values on a non-empty
  open set. Proper base change for `R¹` is there (XII `exists_isInverseImage_baseChangeR1_of_isProper`). I think 1300 lines is
  too low for SGA's route.
- **XVI 3.3 over any base.** For a Nagata base: Stacks has `isFinite_fromNormalization_fromSpecResidueField` (Tag 0AVK at one
  point). So for an integral noetherian Nagata `S`, the normalization of `S` in `Spec κ(η)` is a finite map. It is surjective,
  because it is integral and its image contains `η`. What is missing: that this normalization is normal (I found no such lemma
  in Stacks), and, for several irreducible components, finite morphisms out of a finite disjoint union (I found nothing in
  mathlib or Stacks).
- **XVI 3.5, SGA's global form.** By `exists_fEt_of_hasSections` (XVI `RelativePurity`), one must show that `V'` is trivial on
  the strict localizations of `X'`, and compare them with `relativeAbhyankarRing`. I estimate 500 lines.
- **XVIII and XVII items.** Not looked at.

## Next

The cheapest next step is XIV 1.1 for modules over any base. The row says it is cheap with IX 2.4 (ii). Stacks has 2.4 (ii) for
modules (095F). One still needs `R^q f_*` to commute with restriction to an open set of the base.
