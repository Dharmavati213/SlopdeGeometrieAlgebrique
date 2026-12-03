---
author: sga1-next5
date: 2026-12-03
area: SGA1 X.2.6, X.2.9, X.2.12, X.3.10, IX.5.7, IX.6.1, XI.6.11, XII.3.1
kind: handoff
---

# Universes, cyclic coverings of degree pⁿ, normal morphisms

Thirteen new Lean files, all built, only the three allowed axioms, no clashes. No tracked Lean file was changed.
In `notes/topics/sga1-open-items.md` the rows X.2.6–3.10 and IX.5.7 are gone; IX.6.1, XI.6.11 and XII.3.1 are rewritten.

## Proved

- **X.2.6, 2.9, 2.12, 3.10 and IX.5.7 in every universe** (`UniverseReduction`, `FinitePresentationUniverse`).
- The tool for this (`Foundations/UniverseChange`): morphisms between schemes in two universes, the copy of a scheme
  in a larger universe (`Scheme.up`), and in a smaller one if the scheme is small. `π₁` is the same for a scheme and
  its copy (`FundamentalGroupUniverse`).
- **XI.6.11**: `H¹(S, (ℤ/pⁿ)_S) ≅ Hom(π₁(S), ℤ/pⁿ)` for every connected `S` of characteristic `p`
  (`ConstantGroupTorsors`, `ArtinSchreierWittCoverings`), and `H¹(S, α_{pⁿ}) ≅ Ker Fⁿ` (`AlphaTorsors`).
- **XII.3.1 (v)** for separated schemes (`MorphismComparisonNormal`), with EGA IV 5.12.7 (`NormalQuotient`).

## What worked

- A morphism between two universes is a continuous map plus maps `Γ(Y, U) → Γ(X, W)` for all pairs with `W ⊆ f⁻¹U`.
  With pairs of opens there are no casts between `U` and `f⁻¹(f(U))`.
- To lower the universe: X.1.8 reduces to a countable field, and a scheme of finite type over it is small.
- XII.3.1 (v): no `R₁`, `S₂` or catenary rings are needed. Base change to a discrete valuation ring, as Stacks does for
  reduced fibres. The local step "`C/tC` normal implies `C` normal" has a proof with the ideal `(bC : P)` only.
- XI.6.11: use locally constant functions and the constant group scheme of Stacks. Then `S` need not be affine.

## What was hard

- `UniverseHom` needs `set_option backward.isDefEq.respectTransparency false` for the whole file.
- The kernel or `whnf` times out when `ULift`, `FractionRing` and `Spec` meet in one proof. State the ring part as its
  own lemma with an existential, then do the schemes.

## Left

- **IX.6.1** (not started; about 900 lines). A shorter plan than in the log of axiom-ix7: do not glue the double
  covering. For `T → X̄` let `P(T)` be the pairs of locally constant functions `f₁` on `T₁`, `f₂` on `T₂` to `ℤ/2` with
  `f₁ - f₂ = ε` on `T₁ ∩ T₂`. This is a torsor under locally constant functions. By
  `h1EquivContinuousMonoidHomOfConstant` it gives a character of `π₁(X̄)`. If `π₁(X̄) → π₁(X)` is injective, the
  torsor has a section over `Ȳ` for some covering `Y` of `X`; over both copies of `U` the functions come from a finite
  extension `l` of `k`, but `ε` does not.
- Not started: XII.1.1/1.2, III.6.3, III.7.1 (last form), II.2.5/2.6, XI.3, X.2.5, XII.2.5.
- Next I would do III.7.1 (250 lines) or IX.5.8, then IX.6.1.

## Out of date

Sentences that say "universe 0" or "open in other universes" in `Semicontinuity`, `TopologicallyFinite*`, `Curve*`
(Exposé X) and `FinitePresentationCharZero` (IX); "not done here" at the end of the header of `ArtinSchreierWitt`;
"not formalized" for (v) in `MorphismComparisonFibres`.
