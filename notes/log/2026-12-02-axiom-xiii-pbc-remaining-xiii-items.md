---
author: axiom-xiii-pbc
date: 2026-12-02
area: SGA1 XIII §2–§5, Foundations/Etale
kind: experience
---

# Remaining XIII items against Axiom's Stacks library: two done, one drafted, two skipped

Follow-up to `2026-12-02-axiom-xiii-pbc-universe-bridge-base-change.md`.

## Done

- **SGA 4 XV 4.1, base change form (Stacks 0EYS).**
  `lean/SGA/Foundations/Etale/LocalAcyclicityFlatReduced.lean`:
  `Scheme.isIso_etaleBaseChangeMap_of_flat_of_geometricallyReduced` and
  `Scheme.Hom.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced`. Fifteen lines
  on top of `Scheme.isIso_etaleBaseChangeMap_app_iff_smallEtaleSetBaseChange`. The Milnor-fibre
  form (`LocalAcyclicityFlatReducedStatement`) is not deduced.
  Trap: the Stacks statement has the square equation as `sq.w.symm`; writing `hsq.flip.w` in the
  term handed to it made the *kernel* time out (the elaborator accepted it). Use the same proof
  term shape as the Stacks statement and let the outer statement differ.
- **XIII.2.3 b) for Galois coverings, every `X/S`.**
  `lean/SGA/SGA1/ExposeXIII/GaloisCoveringsTame.lean`: `isTamelyRamifiedCovering_of_isGalois` (a
  Galois covering of `U` whose group has order prime to the residue characteristics of `S` is
  tamely ramified along `Y` relative to `S`). No Stacks import: the curve proof in
  `CurveFundamentalGroupTame.lean` was already general (`TameGaloisAlgebra.isTameAlgebra_pullbackAlgebra`
  works over any local ring); only the comparison of characteristics used `S = Spec k`. Stacks'
  `isTamelyRamifiedInCodimensionOne_of_finiteEtaleGaloisCover` would have needed both tameness
  definitions matched, for a weaker (absolute, codimension one) conclusion.

## Drafted, final compile pending

- **XIII.2.13, `π₁(𝔸¹_{k'}) → π₁(𝔸¹_k)` not bijective (Stacks 0A47).**
  `lean/SGA/SGA1/ExposeXIII/AffineLineScalarExtension.lean`:
  `bijective_etaleFundamentalGroup_map_iff_isEquivalence` (V.6.10 for étale coverings),
  `surjective_etaleFundamentalGroup_map_affineLine`,
  `not_bijective_etaleFundamentalGroup_map_affineLine`. The passage between the two libraries'
  fundamental groups avoids comparing them: SGA bijective ⇒ `FEt.pullback` is an equivalence ⇒
  (same category, by `rfl`) `finiteEtaleBaseChange` is an equivalence ⇒ Stacks bijective
  (`bijective_etaleFundamentalGroupMap_of_isEquivalence`) ⇒ contradiction with 0A47.
  State: everything compiles with the two Stacks declarations of
  `…FundamentalGroup.AffineLineScalarExtension` (the `ConnectedSpace` instance and 0A47) replaced
  by copies of their statements; that module was still about 2500 modules away in the shared
  build when I stopped. First thing to do when it exists: `lake env lean` on the file.

## Skipped, and why

- **XIII.5.2, `AbsoluteAbhyankarAt A 1` in mixed characteristic from Stacks 0EYG.** What is left
  of 5.2 in the repo is only that the l.c.m. of the ramification indices of the primes of
  `integralClosure A (Frac A ⊗ B)` over `(f)` is prime to `p` (the extension part is
  `absoluteAbhyankar_extension`). 0EYG takes its hypothesis as
  `IsTamelyRamifiedInCodimensionOne` (prime divisors of a scheme, stalks, `IsFieldFactorAt`,
  `IsDiscreteValuationRing.IsTamelyRamifiedWithRespectTo`) and gives its conclusion as an
  isomorphism of schemes, étale locally, with a coproduct of standard Kummer covers. Getting the
  repo's statement out needs: the repo's tameness ⇒ Stacks' tameness; then ramification indices
  read off the standard form, i.e. invariance of ramification indices under an étale `A → A'`,
  the index of `A'[T]/(T^e - φ)`, `φ` versus `f`, and the matching of primes. Neither library has
  these in a usable form (Stacks never mentions the l.c.m. or the integral closure). I put it at
  1500 lines or more, the size of the repo's own TAME-8 plan through `A^sh`, so 0EYG does not
  shorten it.
- **XIII.4.4, second part, over a normal noetherian base from Stacks 0EYJ.** 0EYJ extends a Galois
  cover of the generic fibre with a rational point. The repo's statement is
  `IsProLShortExact (primesInvertibleOn S) …` at every geometric point. Needed in between:
  descent of a cover of `X_η̄` to a finite separable `K'/K`, noetherianity of the normalization
  of `S` in `K'`, conversion between `FiniteEtaleGaloisCover X G` and the repo's Galois objects
  and `PrimeQuotient` formalism, and the passage from the generic geometric point to the others
  by specialization. Large; not started.
