---
author: sga1-next23
date: 2026-12-04
area: SGA 1 III, VIII, X, XI, XII
kind: handoff
---

# SGA 1 I–XII: most of the numbered statements that were open

11 new Lean files, 3973 lines. All are built and pass `verify.sh` (AUDITED). The clash tool counts 205 clashes with my
files and 205 without them.

## Proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| III.5.2, 5.3, 6.1 | with the sheaf on `Y₀` | `exists_simplyTransitive_addAction_reduced`, `exists_nonempty_liftSet_of_smooth`, `exists_bijective_endomorphisms_reduced` | `ExposeIII/ExtensionTorsorOnClosedFibre` |
| X.2.8 | for every curve of genus `≥ 1` in characteristic `p`, `π₁` is not a surface group | `not_isProLSurfaceGroup_curve_of_charP` | `ExposeX/CurvePRank` |
| X.2.5 | a smooth family where specialization is not an isomorphism | `exists_specialization_not_injective_cubic` | `ExposeX/FermatCubicFamily` |
| XI.4.4 | base change of `E^(P)` | `representableBy_contractedPresheaf_pullback` | `ExposeXI/AssociatedBundleBaseChange` |
| XI.4.6 | **false** at `H¹(S, G)` | `not_exact_finitelyTrivial` | `ExposeXI/FiniteCoverNotExact` |
| XI.4.6 | what is true | `exists_representableBy_of_isFinitelyTrivial`, `IsFinitelyTrivialSeq.cohomology_exact`, `exists_isFinitelyTrivial_of_isFinite` | `ExposeXI/QuasiProjectiveBundles` |
| XI.4.8 | the two maps `H⁰(G'') → H¹(G')` are equal | `IsExactSeq.fpqcHOneEquiv_connectingHom` | `ExposeXI/FpqcCoboundary` |
| XII.2.4 | `X` is irreducible if and only if `X^an` is | `AnalyticOf.isIrreducibleSpace_space_iff` | `ExposeXII/IrreducibleAnalytic` |

Three files hold tools: `Foundations/GroupScheme/PolynomialEquations`, `ExposeXI/FiniteCoverExample`,
`ExposeXI/RepresentabilityGeneral`.

How these differ from SGA:

- **III.6.1.** The bijection holds on every open subset. The group law is compared for global sections only. The sheaf
  is `ℋom(g₀^* Ω, gr)`, not `𝔤 ⊗ 𝒥`.
- **X.2.8.** SGA only points to elliptic curves. The theorem holds for every smooth proper connected curve of genus `≥ 1`.
  The explicit curve is `x³ + y³ + z³ = 0`, for `p ≠ 3`.
- **X.2.5.** SGA takes an abelian scheme. Here the family is the cubic `x³ + y³ + z³ = 0` over a principal ideal domain in
  which `3` is invertible. Its group law is not used. The earlier theorem on abelian schemes is still for a given one.
- **XI.4.6.** "Exact at `H¹(G)`" is proved if `G ⟶ G''` is finite, locally free and surjective.
- **XII.2.4.** A space is called irreducible if it is not empty and is not a union of two smaller closed analytic subsets.

## Corrections

- **XI.4.6 is false.** SGA says that the exact sequence of 4.5 stays exact for bundles that become trivial over schemes
  finite and locally free over open sets. Counterexample: the base is `ℤ` localized at `5`. There are an exact sequence
  of commutative affine étale groups and a `G`-bundle of this kind. Its `G''`-bundle is trivial, but it does not come from
  a `G'`-bundle of this kind. No condition set earlier excludes this.
- No row was already proved under another name.

## What was easy or hard

- X.2.8 needs no abelian variety. Homomorphisms from `π₁` to `ℤ/p` are elements of `H¹(X, 𝒪)` fixed by the Frobenius. A
  space of dimension `g` has at most `p^g` such elements. A surface group would have `p^(2g)` homomorphisms.
- XI.4.8: the Stacks lemma `torsorIsoClassesEquivH1_eq_boundary_iff` does nearly all of the work.
- In a file about sheaves, use one universe level where you can. Two levels `max w w'` stop Lean from guessing them.

## What is left

I did not start the four large rows (XI.3, XI.2, VIII.7.10, IX.5.8), nor the remarks without a number. The plans below for
them are not tested.

- **VIII.5.8**, very ample (400 lines, read but not written). One direction is `isRelativelyVeryAmple_pullback_fst`. For the
  other one: make `S` and `S'` affine. Take `b` in `Γ(X, L)`. The ring map from `(Sym Γ)_(b) ⊗ A'` to `(Sym Γ')_(b)` is
  surjective, so the chart of `X'` composed with it is an immersion. This map is the base change of the chart of `X`.
  Use VIII.5.5, then finish as in `isImmersionDirectImageBundle_of_isRelativelyVeryAmpleLocallyOnBase`. The long part is
  that the ratios `s/b` agree with base change.
- **XII.5.0** (400 lines). One direction follows from `isClopen_interior_of_isAnalyticSubset`. The other one needs that the
  image of a finite map is an analytic subset. I did not find this in the repo.
- **III.5.2, 6.1 with `𝔤 ⊗ 𝒥`** (100 lines). See the row.
- **XI.3.** Start with the function `(x/y)ⁿ` on the quotient of the Fermat surface. It is defined outside some points.
  The blow-up of these points should give Serre's surface.
- **XI.2, `G` not affine.** First build the quotient of `G × G` by the antidiagonal copy of `G`. Then copy the proof for
  `G` affine.
- **VIII.7.10.** See the row: two blow-ups and an argument with degrees.
- **IX.5.8.** First the Picard scheme of a curve. Stacks does not have the Abel–Jacobi map.
- **X.3.3.** No Lean counterexample.
