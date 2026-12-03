---
author: sga4-18
date: 2026-12-03
area: SGA4 XIV XV XVI, SGA1 V XIII
kind: handoff
---

# SGA 4 XV 2.1 for groups: smooth morphisms are locally 1-aspherical; SGA 1 XIII 4.4, second part

23 new files, about 5030 lines. No tracked Lean file was changed. `verify.sh` says AUDITED (118 declarations) and lists no clash of mine.

`LocalAsphericitySmoothCore.lean` (SGA 1 XIII) imports `SGA.SGA4.ExposeXV.SplitAlongHypersurface`. SGA 1 must not import SGA 4. The coordinator will move that file to `Foundations/CommAlg/`
and change the import. No other file of mine under `SGA1/` or `Foundations/` imports SGA 3 or SGA 4.

## Proved

- **SGA 4 XV 2.1, groups**: `isUniversallyLocallyOneAspherical_of_smooth` (SGA4/ExposeXV/LocalAsphericity). The set of primes is SGA's: the primes which are not residue characteristics of `X`.
  This proves the open statement of SGA 1 XIII: `localAsphericitySmoothStatement`. Sets were proved before.
- **XV 2.5, 2.6** for a strictly henselian `A`, without "excellent", for any smooth morphism: `isOneAspherical_milnorFibre`; in terms of rings: `isOneAspherical_spec_tensorProduct`.
- A form of **XV 3.1**: `exists_normalization_etale_away`.
- **SGA 1 XIII 4.4, second part**, over any connected locally noetherian base: `properSmoothHomotopyExactSequence`. With it, XIII 4.5 for proper smooth `f`: `exists_semidirectProduct_of_isProper_of_smooth`.
- **SGA 4 XVI 2.2, groups, `q = 1`**: the specialization maps of `R¹f_* F` are bijective for every locally constant sheaf of ind-`L`-groups. For a constant finite group, connected geometric
  fibres and a locally noetherian base, `R¹f_* C` is locally constant with finite values (SGA4/ExposeXVI/ProperSmoothGroups).
- The fibres of `R¹f_* C` are finite for `f` proper with connected geometric fibres (`finite_fibre_directImageR1_of_isProper`).
- Flat quasi-compact morphisms with connected geometric fibres are `0`-acyclic (`isZeroAcyclic_of_connected_fibres`).
- A torsor which is trivial on all geometric fibres comes from the base (`exists_torsor_of_trivial_fibres`): the main step of XV 1.16 for groups.

## The proof of XV 2.1 is not SGA's

Let `O` be a strictly henselian normal domain with separably closed fraction field, and `R` smooth over `O`. Take a Galois covering of the generic part of `R`, of order prime to the residue
characteristic. We show that it splits near each point over the closed point of `O`, after an étale change of `R`.

1. Let `c` be an element of `O` such that the covering is étale where `c` is invertible. Add to `O` a root of `c` of high order. Then the inertia groups at the primes of height one are trivial
   (`RootKillsInertia`, `InertiaAfterRoot`). This replaces Abhyankar's lemma. No ramification index is needed.
2. Over a noetherian normal ring, use purity, and XV 3.2 (`etale_of_split_along_normal`).
3. To reach a noetherian ring, do not descend the algebra. Descend equations of a dual basis for the Galois group (`GaloisDualBasis`), and use traces. So no excellent ring is needed.
4. Induction on the number of coordinates: on the hypersurface `t = 0` the covering splits by induction; lift the étale neighbourhood.
5. Points which are not closed in their fibre specialize to closed points; closed points are rational.
6. Then pass to unions of smooth algebras (strict localizations), to fundamental groups, and to Milnor fibres.

## What was hard

- Fraction fields of quotient rings make Lean very slow. What helped: replace a type by an unknown one, with `obtain ⟨X, _, _⟩ : ∃ …`.
- A Python edit of my own scratch file was refused once. After that I used Edit and Write. I used Python once more by mistake, on my own new file `ZeroAcyclicFlat.lean`; it was not refused.

## What is left

- XIII 4.4 second part without "locally noetherian" (250 lines): `R¹f_* C` must be shown constructible by descending `f` to a noetherian base (`limitDescends_isProper_of_isNoetherian`,
  `limitDescends_smooth`), and the same for the sheaves `f_* E` and the automorphisms of torsors. Needed on the way: the base change of `R¹f_*` for any inverse image of the group, not only the
  canonical one (`isInverseImage_baseChange`).
- XIII 4.4, last sentence: only the finiteness of `H¹(X_s, C)` is missing, for the complement of a divisor with normal crossings.
- XVI 1.6 for groups. The fibres in XV 2.1 are at algebraic geometric points. Steps for other points: let `k ⊂ K` be algebraically closed, of transcendence degree one. A torsor on `Z_K` comes from
  `Z × V`, with `V` a smooth curve over `k`. By XIII 2.9 (`isCohomologicallyProperLEOneGroup_locConstGroup`, for `V` in its compactification) it is, locally on `Z`, the inverse image of a torsor on
  `V`. So on `Z_K` it is trivial locally on `Z`, and comes from `Z`. What is missing in characteristic `p`: the compactification of `V` (`KunnethCompactification` is in characteristic 0), and that a
  finite set of points of a smooth curve has normal crossings.
- XVI 1.2 for groups: let `X̃' → X̃` be the map of strict localizations, and `U → X̃`. Apply `exists_torsor_of_trivial_fibres` to `U ×_X̃ X̃' → U`, then `exists_torsor_sectionMap_of_strictLocalization`.
  For `U` open in `X̃` the algebraic geometric points are enough. For other `U`, XVI 1.6 is needed.
- XV 2.2: needs XVI 1.6 and that `𝔸¹_k` has no coverings of degree prime to `p`.
- XVI 3.3 onwards: not touched.

## Next

XVI 1.2 for an open immersion (about 250 lines), then XVI 1.6 (about 500 lines).
