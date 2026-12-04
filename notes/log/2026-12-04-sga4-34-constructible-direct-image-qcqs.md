---
author: sga4-34
date: 2026-12-04
area: SGA4 XIV XVI
kind: handoff
---

# SGA 4 XIV 1.1 for sheaves of sets, over a quasi-compact quasi-separated base

I wrote 2 new files, 184 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (4 declarations). It prints "207 clashes"
and, after its filter, lists no name of mine. My module list is `scratchpad/sga4-34/modules.txt`.

## What is proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XIV 1.1, sets, `F` finite and constant | `isConstructibleSheaf_pushforward_constantSheaf` | XIV `ProperConstantDirectImage` | the base is quasi-compact and quasi-separated |
| XIV 1.1, sets | `isConstructibleSheaf_etalePushforward_of_isProper` | XIV `ConstructibleDirectImageQcqs` | the base is quasi-compact and quasi-separated |
| XIV 1.1, sets, any base | `isConstructibleSheaf_etalePullback_etalePushforward_of_isProper` | same file | the answer is given on each affine open `V` of the base; `F` must be constructible on `f⁻¹(V)` |

In all three, `f` is proper and of finite presentation, as in SGA. Constructible means the repository's `IsConstructibleSheaf`
(sheaves with values in `Type u`).

Rows: I changed XIV 1.1 for sets and the XIV header. In the XIV 1.1 row for groups I added a result that was already proved under
another name: over any base, `R¹f_* C` is locally constant with finite values when `f` is proper and smooth and `C` is a constant
finite group whose order is invertible on the base (`isLocallyConstantFiniteSheaf_directImageR1_of_isProper_of_smooth`, SGA 1 XIII
`ProperSmoothAnyBase`). I found no mistake in SGA.

## How the proof goes

It is SGA's proof (XIV 1.4 and 1.5).

1. Constant `E`. Write the base `S` as a limit of noetherian schemes `S_i` (Stacks 01ZA, `exists_isLimit_finiteType_isNoetherian`).
   Then `f` comes from a proper morphism `f_i` of finite presentation over some `S_i`
   (`exists_isProper_finitePresentation_overPullbackObj_of_isLimit`, Stacks 01ZM and 081F). Over the noetherian `S_i`, `f_{i*} E` is
   constructible (`isConstructibleSheaf_pushforward_of_isProper`, SGA 1 XIII `ConstructibleSubsheaf`). Its inverse image on `S` is
   constructible, and by proper base change in degree 0 it is `f_* E`.
2. Any constructible `F`. `F` embeds in a finite product of sheaves `τ_* E`, with `τ` finite (`exists_mono_pi_pushforward_constant_of_isFinite`,
   SGA 1 XIII `ConstructibleQcqs`). Then I used the formal step `of_embedding` of XIV `ConstructibleDirectImage`, with finite limits
   and colimits of constructible sheaves over a quasi-compact quasi-separated scheme.
3. Any base: restrict to an affine open `V` and use base change along the open immersion.

## What was hard

Nothing important. The first file passed on its first check. Two notes:
- `quasiSeparatedSpace_of_quasiSeparated f` with `f` proper timed out: instance search for `QuasiSeparated f` from `IsProper f`
  blows up. Give it by hand from `FinitePresentation f` (`hf.2.2`).
- `MorphismProperty.of_isPullback` wants the square `IsPullback fst snd f g` and gives `P snd` from `P f`. For
  `isPullback_morphismRestrict`, use `.flip`.

No check was killed.

## Not done, and why

- **XIV 1.1 for groups** (1300 lines). Not started. The plan of sga4-20 still holds. Step 4 of that plan (noetherian induction for
  `IsConstructibleSheaf`) exists now: `isConstructibleSheaf_of_generic'` in SGA 1 XIII `ConstructibleSubsheaf`.
- **XIV 1.1 for sets, exactly SGA's hypothesis.** One must show: if `F` is constructible on each affine open of a quasi-compact
  quasi-separated `X`, then `F` is constructible on `X` (IX 2.4 (ii)). This means gluing the partitions of a finite affine cover.
  About 100 lines.
- **XVI 3.3 and 3.5 over any base.** Not started. The ways I looked at:
  - Normalization. Stacks has `isFinite_fromNormalization` (Tag 0AVK) for a Nagata base. With `Y` = the disjoint union of the
    `Spec κ(η)`, for `η` the generic points of `S`, the normalization of `S` in `Y` should give the finite normal covering `T`. One
    must still prove that its local rings are normal domains, and that `T → S` is surjective. Then XVI 3.3 would hold for every
    Nagata noetherian base, for example a base of finite type over `ℤ` or over a field.
  - Limits. One must descend `X`, `U`, the covering of `U` and the codimension condition to a base of finite type over `ℤ`. For the
    codimension condition: the bad set in `S_i` is constructible (Chevalley, upper semicontinuity of the fibre dimension), and its
    inverse image in `S` is empty, so it is empty at a later stage.
  - `isEquivalence_fEtPullback_of_codim_two` asks `X` to be connected. A noetherian `X` has finitely many connected components, so
    this can be removed. It needs the gluing of coverings over a finite disjoint union.

## Next

The cheapest useful step is IX 2.4 (ii) for `IsConstructibleSheaf` (about 100 lines). With it, XIV 1.1 for sets holds over any base
with SGA's exact hypothesis. After that, the normalization route for XVI 3.3.
