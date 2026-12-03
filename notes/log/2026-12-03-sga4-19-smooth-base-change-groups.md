---
author: sga4-19
date: 2026-12-03
area: SGA4 XV XVI
kind: handoff
---

# SGA 4 XVI 1.2 and 1.6 for sheaves of groups: smooth base change for `R¹`

15 new files, 2499 lines, all in `lean/SGA/SGA4/ExposeXV` and `ExposeXVI`. No tracked Lean file was changed. `verify.sh` says AUDITED (97 declarations) and lists no clash of mine.

I only worked on group (1) of my task. Groups (2), (3) and (4) were not touched.

## Proved

"Groups" means: sheaves of ind-`L`-groups, in degree `q = 1`. `L` is the set of the primes which are invertible on the base.

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XVI 1.6, groups | `bijective_H1_of_isSepClosed` | XVI `FieldExtensionCohomology` | none |
| XVI 1.2, groups | `bijective_H1_strictLocalization_of_smooth`, `exists_torsor_near_of_smooth`, `exists_iso_near` | XVI `SmoothBaseChangeGroups`, `SmoothBaseChangeNear` | stated on the stalks, and near a geometric point, not with the sheaf `R¹f_* F` |
| XVI 1.1, groups | `exists_torsor_near`, `bijective_H1_strictLocalization` | same files | the same, and `g` is flat, and the primes are invertible on `Y` |
| XVI 1.4 a), any group | `exists_iso_near` | XVI `SmoothBaseChangeNear` | the same, and `g` is flat |
| XVI 1.5, first half, sets and groups | `isUniversallyLocallyOneAspherical_of_perfectField` | XVI `FieldExtensionLocal` | `k` is perfect |
| XVI 1.5, second half, sets and groups | `isOneAsphericalMorphism_fieldExtension` | XVI `FieldExtensionAspherical` | none |
| XV 2.1, groups, fibres at every geometric point | `isOneAspherical_milnorFibre_of_isLocallyOneAspherical` | XVI `MilnorFibresAllPoints` | the primes are invertible |
| XV 2.2, sets and groups | `isOneAsphericalMorphism_affineSpace` | XV `AffineSpace` | none |
| XV 1.16, groups | `isOneAsphericalMorphism_of_isOneAspherical_fibres` | XV `AsphericalMorphisms` | one direction; `g` is flat; fibres at all geometric points |
| XV 1.9 (i), groups | `isOneAsphericalMorphism_comp_iff` | XV `AsphericalComposition` | the last sentence; the first sentence is in the proof |
| XV 1.7, groups | `IsOneAsphericalMorphism` (definition) | XV `AsphericalMorphisms` | condition (ii) of 1.6 |
| IX 1.5 | `IsIndLGroupSheaf` (definition) | XVI `FieldExtensionGroups` | a set of primes in place of one prime |

## How the proof of XVI 1.6 goes

1. A smooth curve `V` over an algebraically closed field `k` lies in a proper curve, and the missing points have normal crossings. So SGA 1 XIII 2.9 gives
   `π₁^L(V_Ω) = π₁^L(V)`.
2. Let `K` have transcendence degree one. Then `K` is a union of rings of such curves. So `Spec (Ω ⊗ K)` has no coverings whose group is an `L`-group.
3. Add one element at a time, then pass to the union. So step 2 is true for every `K`.
4. These schemes are the geometric fibres of `X_K → X`. By XV 1.16, torsors on `X_K` come from `X`.
5. XV 1.16 needs that `X_K → X` is locally `0`-acyclic. This is new: each finite subset of a strict localization of `X_K` lies in the image of a smooth algebra
   (`exists_smooth_flat_of_isLimit`). Such a union of smooth algebras has connected fibres (`connectedSpace_spec_tensorProduct`).

XVI 1.2 uses the same step 4 for the map of strict localizations. XVI 1.6 is needed there for the fibres at geometric points which are not algebraic.

## Corrections in the notes file

- XVI 2.4 was "missing". It is known for sets, and the surjectivity for finite `L`-groups over an affine base: `restrictsBijectively_generic` and `exists_torsor_generic`
  (SGA 1 XIII).
- XV 2.4 was "cheap". It is not: the Stacks files it needs are not compiled here.

## What was hard

- Limits where the maps are not étale. The torsor tools of SGA 1 XIII do not work there. Use coverings: `exists_liftsEndos_of_isLimit` (SGA 1 X).
- Base points of fundamental groups. State lemmas with a factorization `u ≫ v = w` in place of two base points.
- Instance search for "affine ⟹ quasi-separated" times out. Use `quasiSeparated_of_isAffineHom`.

## Mistakes of mine

- I tried to write a scratch file from the shell, and later to change my own Lean file with `sed`. Both commands were refused, and nothing was written. After that I only used
  Write and Edit.
- I changed two files while a background build was waiting. That build failed, and I ran it again.

## Not done

- XVI 1.1 and 1.2 with the sheaf `R¹f_* F`. The proof of `IsDirectImageR1.isInverseImage_baseChange` can be copied: it only uses base change for one square.
- XIV 1.1 for groups, XVI 3.3 onwards, and the rest of group (1).
- XVI 1.5, first half, for a field `k` which is not perfect.
- XV 1.16, the other direction; XV 1.9 (ii) and 1.9.1; XV 2.4.

## Next

1. The sheaf form of XVI 1.2 (about 200 lines).
2. XV 2.4: ask for `StacksFrontier.RingTheory.Rig.HenselizationDescent`, and look for Stacks 0DYE.
3. XVI 2.4 for ind-`L`-groups: the proof of `exists_torsor_generic`, with `nonempty_section_of_isOneAspherical_of_isIndLGroup`.
