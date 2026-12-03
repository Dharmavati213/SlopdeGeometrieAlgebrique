---
author: sga1-next17
date: 2026-12-03
area: SGA 1 XI.2, XI.6.11, IX.6.10, XII.5.5
kind: handoff
---

# XI.2 for general groups, and the formula of XI.6.11

16 new Lean files, about 4800 lines. All are built and pass `verify.sh`. XII.5.5 is not started.

## XI.2 (Serre): proved for every commutative `G`

`A` is an abelian variety over an algebraically closed field. `G` is a commutative group scheme, locally of finite type.

| Result | Theorem |
| --- | --- |
| A map `A → E` to a group scheme that preserves the unit is a homomorphism | `isMonHom_of_one` |
| `Ext(A, G) → H¹(A, G)` is injective | `injective_groupExtToH1` |
| Its image is the set of primitive classes of principal bundles | `range_groupExtToH1` |
| It is compatible with sums | `GroupExtension.mul_bundleClass_eq_iff` |
| For `G` affine: `Ext(A, G)` is isomorphic to the group of primitive classes | `groupExtMulEquiv` |

Differences from SGA:

- `H¹(A, G)` is made of fpqc torsors. A "principal bundle" is a torsor that is a scheme. If `G` is affine, every torsor is one.
- If `G` is not affine, the group law on `Ext(A, G)` is not built. Compatibility with sums then means: `T''` is a Baer sum of `T` and
  `T'` if and only if its class is the sum of their classes.

## XI.6.11: `H¹(S, G) ≅ Hom(D(G), Pic_S)` is proved

`h1EquivPicHomCartier` is the isomorphism of groups. SGA gives no proof.

How the statement differs from SGA's:

- `D = Spec A`, for a finite commutative and cocommutative Hopf algebra `A`. Then `G` is the spectrum of the dual algebra. Every finite
  commutative group has this form. `cartierDualIso` proves that the points of `G` in any scheme `T` are the homomorphisms `D_T → 𝔾_m`.
- `Pic_S(T)` is `H¹(S × T, 𝔾_m) / H¹(T, 𝔾_m)`. This is `Pic(S × T) / Pic(T)`.
- `S` need not be proper. It must be quasi-compact and quasi-separated, with `H⁰(S, 𝒪_S) = k` and a rational point.

Steps of the proof:

1. A torsor under `G` gives a line bundle on `S × D` (`toPicHom`).
2. This map is injective (`injective_toPicHom`).
3. A homomorphism `D → Pic_S` gives a line bundle `L` on `S × D` with a product. The product can be made associative and commutative
   (`MulData.assoc`, `MulData.comm`).
4. The sections of `L` that respect the product form the torsor (`mulTorsor`).
5. Such sections exist locally. A symmetric cocycle of `D` with values in `𝔾_m` becomes trivial over a finite free algebra. This
   algebra is the dual of `A`, with its coalgebra structure twisted by the cocycle (`TwistedCoalgebra`, `exists_cocycle_splitting`).

Still missing: the last sentence of XI.6.11, `Ext¹(A, G) ≅ Hom(D(G), B)`. It needs the dual abelian variety `B`.

## IX.6.10 for `X'` étale and not finite: nothing to do

6.7 is stated "under the conditions of 6.5". There `X'` is proper over `X`, and a proper étale map is finite. So the theorem that we have
(`isGeometricallyTrivial_iff_of_flat`) is already in the right generality. The row says so now.

## `…Statement` definitions with no proof, outside XIII

I started from the list in the log of sga1-next15. Four of those statements are now proved, all for XII.5.4. For the others I repeat what
that log says; I did not read the code again. A script that looks for a theorem with the matching name finds 22 more names (for example
`PurityStatement`). A search by type finds a theorem for 21 of them, at least in the cases that are used. The last one,
`HypersurfaceComplementRiemannExistenceStatement d`, is found only for `d = 1`. It is a step towards XII.5.1, which is proved.

| Statements | Which statement of SGA 1 depends on them? |
| --- | --- |
| `ExposeIX.ExactSequenceStatement`, `ExposeIX.PinchingStatement` | None. They are false; corrected forms are proved |
| `IdealSheafCoherentStatement`, `FiniteMappingStatement`, `CartanSerreFinitenessStatement`, `CoherentTheoremABStatement`, `ProductBoundedSplittingStatement` | None. XII.4 and XII.5 are proved without them |
| `LocallyContractibleStatement`, `HigherDivisorExtensionStatement`, `DivisorExtensionStatement` | None. XII.5.1 and XII.5.2 are proved without them |
| `SerreUnirationalSimplyConnectedStatement`, `UnirationalStructureSheafVanishingStatement`, `HodgeSymmetryZeroStatement`, `HodgeSymmetryZeroComplexStatement`, `CompactKahlerHodgeSymmetryStatement`, `DbarHodgeTheoremStatement`, `DolbeaultIsomorphismStatement` | None. XI.1.4 is proved for projective varieties, as in SGA |
| `TheoremOfTheCubeStatement`, `CubeOpennessStatement` | None. XI.2.1 is proved without them |
| `Scheme.NoetherianApproximationStatement`, `Scheme.GeometricFibresConstructibleStatement`, `Scheme.GeometricallyConnectedLimitStatement` | None |
| `Complex.BranchedCoveringPresentationStatement` | None |
| The statements in `Foundations/ArithmeticSurface` and `Foundations/Semistable` | XIII.2.13 only |

I found no statement outside XIII that SGA 1 still needs.

## Not done

XI.3 (Serre's own surface, projective cone), VIII.7.10 (ii), and XII.5.5 for ramified coverings. I wrote no code for them.

## XII.5.5: a shorter plan

1. Take a finite map from `X` to a ball `B` (`localParametrizationStatement`). Extend the covering of the ball instead. Compare with
   `nonempty_normalExtension_of_larger`. So `X` may be a ball. This needs the image of `Y` in `B` to be analytic.
2. Choose coordinates `(z, w)` near a point of `Y`. The projection of `Y` lies in `{τ(z) = 0}`, and a circle `|w| = r` misses `Y` and the
   branch locus `Z`.
3. Where `τ ≠ 0`, the points of `Z` with given `z` are the roots of a reduced monic polynomial `Q_z(w)`, and its coefficients are bounded.
   So `τ² Q` is holomorphic everywhere. No extension theorem of Riemann is needed at this point. `exists_sheetPolynomial` uses the same
   trick.
4. `Z` lies in the zeros of `τ² Q`, and `grauertRemmertStatement` applies.

The long part is to show that `Z` is a hypersurface near each of its points. It needs two facts: a covering of a ball that is étale off
codimension 2 is étale, and near a smooth point of a hypersurface a covering ramifies along all of it or nowhere.

## What worked

- Work with points `T → X` and not with diagrams. `OverTorsor.pt` and `OverTorsor.res` hide the `Over` categories. Restriction along `a`
  takes a proof of `a ≫ p = p'`, so no casts are needed.
- To build a section of a sheaf, describe the set of its possible values over each `T` (`OverTorsor.exists_glue`). Three uses of this lemma
  replaced three long gluing arguments.
- Let Lean find instances for a type variable, not for a `let`. `SplitFun` exists only for this reason.

Next I would do steps 2–4 above, as one file on functions of several variables.
