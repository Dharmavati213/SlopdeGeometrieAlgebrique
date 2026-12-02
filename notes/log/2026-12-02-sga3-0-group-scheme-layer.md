---
author: sga3-0
date: 2026-12-02
area: SGA3 I IV V VI_A, Foundations/GroupScheme, conventions
kind: experience
---

# SGA 3 phases 0a, 0c and part of phase 1

18 files build (`tools/lk build`). A run over their 499 declarations finds only `propext`,
`Classical.choice`, `Quot.sound`. `CheckSGA3Axioms.lean` itself has not been run: it imports `SGA`,
and the SGA 3 files are not in the barrels yet.

## Done

- Foundations/GroupScheme: `Basic` (the four spellings are definitionally equal; base change
  through functors of points), `GroupFunctor`, `GroupFunctorAction` (I 2.3), `Diagonalizable`
  (`D_S(M)` and its points), `DiagonalizableExamples` (`D_S(ℤ) = 𝔾_m`, points of `D_S(ℤ/n)`),
  `Quotient` (`IsFppfCoequalizer`, `IsFppfQuotient`).
- `IsFppfCoequalizer d₀ d₁ q` is about any pair of maps; group actions are the special case. The
  cokernel in Sch/S, the universal property for fppf sheaves and base change are proved once.
- V 4.1 (iv) for equivalence pairs (Stacks 07S6), affine groupoids, finite groups (SGA 1 V.1.8), and
  descent data: V 4.1 (iv) gives a second proof of "sufficient" in SGA 1 VIII.7.6.
- VI_A over a field: 0.2, 0.3, 0.5.1, 0.5.2, 1.3.1 (2) one direction, 2.6.5 except "characteristic",
  6.9 for groups locally of finite type.

## Lessons

- To show two group schemes are isomorphic, compare functors of points and use
  `yonedaGrpFullyFaithful.preimageIso`. Base change of `D_S(M)`, `D_S(ℤ) = 𝔾_m` and transitivity of
  base change are then a few lines each.
- `simp` does not use `pullback.lift_fst` here; `rw` with the named lemma works.
- `IsAffineHom (pullback.snd f g)` is not found by instance search with these imports; use
  `isAffineHom_isStableUnderBaseChange.of_isPullback`.
- With `open MonObj`, `one_mul`, `mul_one`, `mul_assoc` are ambiguous: write `_root_.`.
- The bridge to `DescentDatum` is in SGA3/ExposeV: Foundations may not import SGA 1.

## Left

- Waiting for Stacks modules that were not built: `GroupScheme.Examples.GeneralLinear` (I 4.5),
  `GroupScheme.OverField.ReducedCharacteristicZeroGeneral` (VI_A 6.9 in general),
  `GroupScheme.OverFieldProperties.FaithfullyFlatHom` (VI_A 6.1), `Descent.QuasiAffineFpqcDescent`
  (IV 6.4.1–6.4.2).
- Not started: I §3, 4.6, 4.7; IV 6.4; comparison of Stacks' `μ_n` scheme with `D_S(ℤ/n)` (only the
  points are compared); constant groups and `GL_n` versus `D_S(M)`; the [L]↔[B] bridge (not needed
  so far); XXI.
- V 4.1 (i)–(iii) for groupoids that are not equivalence relations and not affine; the ringed-space
  cokernel; V 7.4 (ii) is a private declaration in Stacks.
