---
author: sga4-20
date: 2026-12-03
area: SGA4 XV XVI
kind: handoff
---

# SGA 4 XVI 3.3 (relative purity), base change for the sheaf `R¹f_* F`, and the ring `A{t}`

7 new files, 1597 lines. No tracked Lean file was changed. `verify.sh` says AUDITED (127 declarations) and lists no clash of mine.

I worked only on group (1) of my task. I did not touch groups (2), (3) and (4).

## Proved

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| XVI 1.2, groups, `q = 1` | `isInverseImage_baseChangeR1_of_smooth` | XVI `SmoothBaseChangeSheaf` | none |
| XVI 1.1, groups, `q = 1` | `isInverseImage_baseChangeR1` | same file | `g` is flat, and the primes are invertible on the base |
| XVI 1.4 a), any group | `injective_baseChangeR1` | same file | `g` is flat |
| XV 2.3 | `HenselizedPolynomial` | XV `HenselizedPolynomials` | `A` is any local ring |
| XV 2.4 | `bijective_tensorMap`, `baseChangeEquiv` | same file | `A'` is local, and integral over `A` is enough. SGA takes a finite product of such rings |
| XVI 3.2.1 | `full_faithful_fEtPullback_of_dense_fibres`, `nonempty_iso_of_etaleRestrictTorsor_iso` | XVI `CoveringsDenseOpen` | `j` is quasi-compact |
| XVI 3.2.2 | `full_fEtPullback_of_clopensBijective`, `faithful_fEtPullback_of_clopensBijective` | same file | only (ii) ⟹ (i), the form "fully faithful" |
| XVI 3.3 | `isEquivalence_fEtPullback_of_codim_two` | XVI `RelativePurity` | `S` is noetherian and has a finite surjective normal covering; `X` is connected, and quasi-compact over `S` |
| XVI 3.4 | `exists_section_of_torsor_of_codim_two` | XVI `RelativePurityTorsors` | a locally constant sheaf of finite groups on `U`; the same bases; stated with torsors |

Helper files: `Foundations/CommAlg/HenselianIntegral`, XVI `RelativePuritySections`.

## The proof of XVI 3.3 is not SGA's

Let `T → S` be the finite normal covering, and `E` a covering of `U`.

1. Over `T` the local rings outside `U_T` are pure. So `E` extends to `X_T`.
2. Look at a strict localization of `X`. The ring of `X_T` over it is again strictly local. So `E` becomes trivial there.
3. The part over `U` has connected geometric fibres over the strict localization of `S`. So triviality over the branches of `S` gives triviality over `S`
   (tools of SGA 1 XIII 5.5).
4. Triviality spreads to an étale neighbourhood. So Galois coverings extend, and every covering is a quotient of a Galois covering.

SGA uses XV 3.3 and induction on the dimension. This is not needed.

## What was hard

- Algebra structures given by `let` are not found by instance search. Move such steps into a lemma about plain rings (`hasSections_of_branch`).
- Two `FEt` and two `ClosedFibre` exist. Write `open … hiding FEt` and `_root_.ClosedFibre`.

## A mistake of mine

I declared `HenselianLocalRing.of_isIntegral`. Stacks has this name already. I removed mine before the check. I should have searched Stacks first.

## Not done

XIV 1.1 for groups, XV 1.9 (ii), XVI 3.5 and later, and all of groups (2), (3) and (4).

## Next

- **XIV 1.1 for a constant finite group `C`**, `f` proper, `S` noetherian. Steps:
  1. If `f` is flat with reduced geometric fibres, the specialization maps of `R¹f_* C` are injective (`isLocallyIsoOverAt_of_specialization`).
  2. A sheaf with injective specialization maps and a finite generic stalk is constant near the generic point. Use `IsGoodAt` in SGA 1 XIII `LocalValues`.
  3. For any `f`, make the fibres reduced after a finite universal homeomorphism of the base (Stacks 0550, compiled) and 0578
     (`MoreMorphisms.ReducedFibre.OpenLocus`, not compiled).
  4. Noetherian induction on closed sets. Nobody has written this for `IsConstructibleSheaf`.
  5. `X_s` may have several components: `finite_H1_of_isTopologicallyFG` is for connected schemes only.
- **XVI 3.3 for any base**: pass to bases of finite type over `ℤ`. One must show that the codimension condition holds at a finite stage (semicontinuity of the dimension of fibres).
- **XV 2.5 for a henselian `A`**: take the strict henselization of `A`. One must show that it is integral over `A`. Then use `bijective_tensorMap` and `isOneAspherical_spec_tensorProduct_of_smooth`.
- **XIX 4.1 for sets and groups**: Popescu's theorem (Stacks 07GC, compiled) writes a regular algebra as a union of smooth ones. The maps are not flat, so
  `isOneAspherical_spec_tensorProduct` does not apply as it stands; use limits of Milnor fibres. Then 4.2 follows from `isInverseImage_baseChangeR1`.
