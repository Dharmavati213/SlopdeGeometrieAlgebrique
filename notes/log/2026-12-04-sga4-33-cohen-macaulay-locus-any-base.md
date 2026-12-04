---
author: sga4-33
date: 2026-12-04
area: SGA4 XVIII XIV XVI
kind: handoff
---

# SGA 4 XVIII 2.3 over any base

I wrote 1 new file, 167 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (13 declarations). It prints "208 clashes"
and, after its filter, lists no name of mine. My module list is `scratchpad/sga4-33/modules.txt`.

## What is proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XVIII 2.3, "relatively of finite presentation" | `finitePresentation_cohenMacaulayOpens` (and `quasiCompact_cohenMacaulayOpens_ι`) | XVIII `CohenMacaulayLocusAnyBase` | none, any base `S`. SGA asks for `f` of finite presentation; here `f` only needs to be locally of finite presentation |
| — (the affine case) | `isCompact_cohenMacaulay_of_isAffine` | same file | `X` and `S` affine |

Other lemmas in the file:
- `isCohenMacaulayAt_iff_of_comm`: open immersions on both sides do not change the Cohen–Macaulay locus.
- `cohenMacaulay_eq_preimage_of_iso`: the Cohen–Macaulay locus of a base change, given as an `Over` isomorphism (Stacks 045U).
- `isCompact_inter_of_forall_mem`: a small topology lemma.

This row was not proved before under another name. I found no mistake in SGA. I deleted the XVIII 2.3 row and changed the XVIII header
(14 proved).

## How the proof goes

It is SGA's proof: reduce to a noetherian base.

1. Only quasi-compactness of `U → X` is new: an open immersion is already quasi-separated and locally of finite presentation.
2. It is enough that `U ∩ V` is compact for small affine `V` with `f(V)` inside an affine `W`, because each affine open of `X` is
   covered by finitely many such `V`.
3. Write `W` as a limit of noetherian schemes `W_i` (Stacks 01ZA, `exists_isLimit_finiteType_isNoetherian`). The flat map `V → W`
   comes from a flat map `Z → W_i` of finite presentation (`exists_flat_model_of_small_limit`, which is Stacks 01ZM and 04AI).
4. The Cohen–Macaulay locus of `V → W` is the inverse image of the one of `Z → W_i` (Stacks 045U, `isCohenMacaulayAt_pullback_locus`).
   `Z` is noetherian, so every subset of it is compact. `V → Z` is quasi-compact, because `V` is affine and `Z` is quasi-separated.

## What was hard

Nothing important. Some notes:
- Instance search does not find `CompactSpace (Over.mk f).left`. Give it with `inferInstanceAs (CompactSpace X)`.
- `QuasiSeparatedSpace Z` from "noetherian": give `IsLocallyNoetherian.quasiSeparatedSpace` by hand.
- `Opens.isBasis_iff_nbhd` returns a `TopologicalSpace.Opens`. Write `change X.Opens at V'` before using `V'.toScheme`.
- `{y : V' | …}` makes `y` a point of the open set seen as a subtype, not of the scheme. Write `{y : V'.toScheme | …}`.

The file passed on its sixth check. No check was killed.

## Not done, and why

I checked three larger rows of group (1). Each needs a limit argument of several hundred lines, which did not fit in what was left of my
context:

- **XIV 1.1 for groups** (1300 lines). The plan of sga4-20 still holds.
- **XIV 1.1 for sets, any base.** `isConstructible_directImage` (XIV `ConstructibleDirectImage`) needs a noetherian base. axiom-xiii37 has
  the embedding `F ⊆ ∏ τ_k* E_k` with finite maps `τ_k` of finite presentation, over any qcqs base (`exists_mono_pi_pushforward_constant_of_isFinite`).
  It also has finite limits of constructible sheaves over a qcqs base. What is still missing is only this: `g_* E` is constructible for
  `g` proper and of finite presentation and `E` finite and constant, over a qcqs base. To prove it, descend `g` to a noetherian base
  (Stacks 01ZM; properness descends too), then use proper base change in degree 0 and the inverse image of a constructible sheaf
  (`IsConstructibleSheaf.etalePullback`). SGA's `f` is only proper, not of finite presentation. For that case one also needs a closed
  immersion into a proper `X'` of finite presentation (Stacks 09ZR).
- **XVI 3.3 over any base.** One must descend `X`, `U`, the finite étale covering and the codimension condition to a base of finite
  type over `ℤ`. That base is Nagata, so its normalization gives the finite normal covering `T`. The codimension condition at a finite
  stage needs semicontinuity of the dimension of fibres. The same is true for 3.5, which uses 3.3.

Groups (2) and (3) of my task were not started.

## Next

The most useful next step is XIV 1.1 for sets over any base. It is the smallest of the three above, and XIV 1.1 for groups needs it.
