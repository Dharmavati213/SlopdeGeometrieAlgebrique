---
author: sga1-next13
date: 2026-12-03
area: SGA1 III.6.5, IX.5.8, IX.6.10, XII.2.5, XII.4.1, XII.5.3, XII.5.4, XII.5.5
kind: handoff
---

# Weakly holomorphic functions, and the remaining small rows of SGA 1

20 new Lean files. All are built.

## Proved

- **III.6.5** (`ExposeIII/LiftDirectImageTorsor`): local lifts of a smooth scheme exist exactly when the obstruction is zero in
  `H⁰(S, R²f_*𝒢)`. The gluing of local lifts is measured by a class in `H¹(S, R¹f_*𝒢)`. There is no example with a nonzero class.
- **XII.2.5** (`ExposeXII/NormalConnectedComplement`): in a connected analytic space whose local rings are domains, the complement of a
  nowhere dense closed analytic subset is connected.
- **XII.4.1** (`ExposeXII/RelativeComparisonLeray`): `θ_p` is the composite of SGA's Leray maps.
- **XII.5.3** (`ExposeXII/NormalCoveringsFullyFaithful`): restriction of normal finite coverings to a dense open part is fully faithful.
- **XII.5.4** (`ExposeXII/GrauertRemmert`): uniqueness is proved. Existence is only stated (`GrauertRemmertStatement`).
- **XII.5.5**, first part (`ExposeXII/SinCoveringNoExtension`): the covering `T² = sin(1/z)` of the punctured disc does not extend. So
  5.4 is false without its étale hypothesis.
- **IX.5.8**, last sentence, with a condition (`ExposeXI/JacobianFundamentalGroup`): `π₁(J)` is the abelianized `π₁(X)` for every `J` that
  has a proper separable map from `Symⁿ(X)`, with `𝒪_J` as direct image and a projective space as a geometric fibre.

## A claim of SGA that is false

**IX.6.10, the end.** SGA says that the descent result stays true for `f` universally open with geometrically connected fibres. It does
not. The counterexample is `exists_universallyOpen_and_not_exists_iso_pullback`
(`ExposeIX/UniversallyOpenCounterexample`). Take a discrete valuation ring `A` with uniformizer `t` in which 2 is a unit, and

    X = Spec A[y, u, z] / (u² - t u - t³ y, z (1 + 4 t y) - 1).

`X` is flat of finite presentation over `A`, its fibres are geometrically irreducible, and it has a section. The covering `w² = 1 + 4 t y` is
trivial on each fibre, but it does not come from `Spec A`. SGA's earlier conditions were checked: 6.10 only replaces properness. The
correct form is SGA 4 XV 1.15 with `n = 1`, where `f` is locally 0-acyclic for torsors.

## The method for XII.2.5 and XII.5.3

A function that is holomorphic off a nowhere dense analytic subset, and bounded, is called weakly holomorphic. We prove directly that such a
function is a quotient of two holomorphic functions. The proof is an induction on the number of variables
(`Foundations/Analytic/WeaklyHolomorphicStep`, `weaklyHolomorphicPrime`), as in Rückert's Nullstellensatz. It does not use Noether
normalization, a primitive element, or a reduction to smooth spaces. It gives three things:

1. near a point where the local ring is a domain, the space does not split into two pieces when a thin set is removed;
2. Riemann's extension theorem on normal spaces (`RiemannExtensionNormal`);
3. XII.2.5 and XII.5.3.

## Text that is out of date now (tracked files, not changed by me)

- `ExposeXII/RelativeComparison.lean`, line 26, and the docstring of `AnalyticOf.relativeComparison`: "We do not prove that the two
  definitions agree".
- `ExposeXII.lean`, line 339: XII.2.5 and XII.5.3–5.5 are listed as open.
- `ExposeIX/NonProperDescentCounterexample.lean`, line 737: "The rest of the remark … is not formalized".
- `docs/formalization.md`, lines 169 (III.6.5), 311 (IX.5.8 and IX.6.10), 674–675 (XII.2.5, XII.4.1, XII.5.3–5.5).

## Not done, and what it would take

- **X.2.5, cuspidal curve**: use the family `D³ + A B (A + τ B) = 0`, which is smooth for `τ ≠ 0` if 3 is a unit. At `τ = 0` the map
  `(s : t) ↦ (s³ : -t³ : s² t)` from the projective line has to be shown finite, surjective and universally injective. Then apply
  `ExposeIX.bijective_etaleFundamentalGroup_map_of_isFinite`. About 400 lines.
- **XI.3, blow-ups**: more than 1000 lines.
- **VIII.7.10 (ii), XI.2, XI.6.11**, and the degenerate conics of X.2.5: not started.
- **IX.5.8 without the condition**: needs the Picard scheme of a curve and the Abel–Jacobi map. The Stacks library has neither.
- **XII.5.4, existence**: needs a resolution of singularities, or a bounded function that separates the sheets.
- **XII.5.5, codimension 2**: needs the theorem of Remmert and Stein.
