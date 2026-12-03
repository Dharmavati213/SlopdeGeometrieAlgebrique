---
author: sga1-next14
date: 2026-12-03
area: SGA1 IX.6.10, X.2.5, XII.5.4
kind: handoff
---

# Degenerate elliptic curves, IX.6.10 corrected, and Grauert–Remmert for schemes

8 new Lean files, about 3900 lines.

## Proved

**X.2.5.** The row is deleted. All three of SGA's examples are proved, over any discrete valuation ring `A` with
uniformizer `π`. The generic fibre is a smooth plane cubic of genus 1, and it is not simply connected.

| Special fibre | Family | Units in `A` | `π₁` of the special fibre | Theorem |
| --- | --- | --- | --- | --- |
| cuspidal curve | `z³ - x²y + πxy²` | 3 | trivial | `cuspidalDegeneration` |
| conic and tangent line | `y(xy - z²) + πx³` | 2, 3 | trivial | `tangentDegeneration` |
| conic and line that meet in two points | `z(xy - z²) + π(x³ + y³)` | 3 | `ẑ` | `secantDegeneration` |

Each family is proper and separable, with geometrically connected fibres. In each case the specialization map is not
injective (`not_injective_…`). Difference from SGA: SGA names the curves and gives no equations; these families are our
choice.

General results behind this:

- `smooth_toSpec_of_jacobianCondition`: the Jacobian criterion for a projective hypersurface over a noetherian ring.
- `irreducible_of_jacobianCondition`: a plane curve that satisfies it is irreducible.
- `isSimplyConnected_of_union`: two simply connected closed subschemes that meet in one point have a simply connected
  union.
- `nonempty_freeProfiniteGroup_equiv_of_union`: if they meet in two points, `π₁` is `ẑ` (finite type over an algebraically
  closed field, one part proper).
- `Proj.powMap`: maps between projective spectra that multiply the degree.

**IX.6.10, corrected.** SGA's claim for universally open maps is false (sga1-next13). It becomes true for `f` flat and of
finite presentation, with geometrically reduced and geometrically connected fibres, and surjective
(`isGeometricallyTrivial_iff_of_flat`) or with a section (`isGeometricallyTrivial_of_section`). Difference from SGA: `X'` is
finite étale over `X`, not only étale. The proof uses EGA IV 15.6.5 from the Stacks library and constructs a descent
datum.

**XII.5.4, the algebraic case** (`nonempty_normalExtension_of_scheme`). `S` is a normal scheme, separated and locally of
finite type over `ℂ`, and `U` is an open subscheme. Every finite étale covering of `U^an` extends to a normal finite covering
of `S^an`. Resolution of singularities is not used: the covering is algebraic by XII.5.1, and one takes the normalization of
`S` in it. Differences from SGA: the space is `S^an`, SGA's `Y` is the complement of `U^an`, and the covering is étale over all
of `U^an`.

## What the rest of XII.5.4 needs

1. *Coverings of `U^an` that are étale only off a smaller closed subscheme `Z`.* Apply the theorem to `U ∖ Z`. Then compare
   the result with the given covering over `U^an`, using 5.3. The new part is to restrict a `NormalExtension` to an open
   subspace. About 150 lines.
2. *Normal crossings in a polydisc.* The complement `(D*)^p × D^(n-p)` is homotopy equivalent to `(ℂ*)^p × ℂ^(n-p)`. So a
   finite covering of the first is the restriction of a finite covering of the second, and the second is the analytic space of a
   scheme. Now use the theorem for `𝔸ⁿ` and restrict to the polydisc. Missing: coverings along a homotopy equivalence, and
   restriction to an open subspace. About 600 lines. No Kummer quotients are needed.
3. *Gluing.* Extensions are unique, so local extensions glue. The glued space must be shown to be Hausdorff. About 600 lines.
4. *The general case.* SGA needs a resolution of singularities, and the theorem that `f_*` of a coherent sheaf is coherent for
   a projective `f` between analytic spaces. Neither is available.

## XII.5.5 in codimension 2: assessment, no code

SGA needs the Remmert–Stein theorem for the branch divisor, and the coherence of `i_*` in codimension 2. In the algebraic
case the branch divisor has to be shown algebraic first.

## Reread: `docs/formalization.md`, SGA 1, Exposés I–XII

Still correct: I, II, IV, V, VI, VIII; III apart from the line below; XI.2 (Serre's theorem is proved only for a finite constant
group); XI.1.4 (proved for projective `X`; for proper `X` it depends on Hodge symmetry); Cartan–Serre in degrees above 1 is
open; so is Grauert's theorem for finite maps and modules other than the structure sheaf (`isCoherent_pushforward` is for
closed immersions); XII.2.2 for schemes is in universe 0; XII.5.1 is in universe 0 with topological coverings.

Out of date:

| Place | It says | Now |
| --- | --- | --- |
| I.10.3 | "only the objects are treated" for products of fields | `etaleCoveringEquivalence`, named two lines below |
| III.5.4, III.5.6 | the group of the obstruction is not rewritten, and the sentence of III.5.6 is not stated | done for finitely generated projective graded pieces: `gradedExtensionObstruction`, `gradedExtensionObstruction_eq_zero_iff` (`ObstructionGroupTensor`) |
| IX, "Proved", IX.6.10 | "the remarks on universally open maps are not done" | false as printed; corrected form `isGeometricallyTrivial_iff_of_flat` |
| IX, "Partial", IX.5.2 (both items) | partial | complete under IX.5.2 in "Proved" |
| IX, "Partial", IX.5.4, first item | only a consequence | complete: `PinchingData.isGaloisTypeCompletion_pinchHom` |
| IX, "Partial", IX.5.8 | "the jacobian of a curve is missing" | done for a given map `Symⁿ(X) → J` (`nonempty_jacobian_equiv`) |
| IX, "Partial", IX.6.1 | partial | false without "quasi-separated" (`not_exactSequenceStatement`), proved with it |
| IX, "Partial", IX.6.12 for `X'` proper | partial | complete under IX.6.12 in "Proved" |
| X, "Partial", X.1.7 | partial | complete (`bijective_map_prod_of_isAlgClosed`) |
| X, "Partial", X.3.10 for `g = 0` | partial | every genus: `exists_isProLSurfaceGroup_primeToP_universe` |
| X, "Proved in universe 0" | "Outside universe 0 it is open" | `topologicallyFiniteStatement_universe` |
| X, last paragraphs | X.2.5 "is in part" | complete |
| XI, "Partial", XI.2 | partial | complete (`IsIsogeny.exists_mulN_eq_comp`) |
| XII, "Partial", XII.1.1–1.2 | separated `X` only | every `X` (`AnalyticUniversal`) |
| XII.2.1 for `X` itself | `X` separated | every `X` (log of sga1-next6) |
| XII, "§3, on the spaces of points" | "in one direction" | both directions (`MorphismComparisonAnyScheme`) |
| XII, "§3, for `f^an`" | `X`, `Y` separated; (v), (vi) on fibre local rings only | all of 3.1 and 3.2, every `X` and `Y` |
| XII §4, heading "Out of scope" | out of scope | 4.1–4.6 are proved |
| XII, "Not formalized" | existence in XII.5.4 | proved in the algebraic case (`nonempty_normalExtension_of_scheme`) |
| "Corrections to SGA 1" | the list has no IX.6.10 and no XIII.4.5.1 | both are false as printed |

Also old: the header of `ExposeXI/Geometry.lean` ("§3 … is not formalized"), and the docstrings of `coneDegeneration` and
`fermatDegeneration`, which compare with SGA's degenerate curves.

## Not done

- **XI.3 over the projective line.** A short way: `FreeProduct.total` accepts any ramified cover `C' ⟶ C`. Take a curve with a
  free action of `μ_n` for `V'` (the Fermat curve, `M = 3`) and `z ↦ zⁿ` on `ℙ¹` for the cover. Then `X` is a smooth proper
  surface over `ℙ¹`, as in Zariski's example. Already there: the map (`Proj.powMap` with `e = n`), that it is finite, and the
  scheme of the universal injectivity proof in `CuspidalCubic`. Missing: the action on `ℙ¹`, flatness, and étaleness of the map
  off `0` and `∞`. About 450 lines. With `M = 3`, `serreZariskiExample` already gives a surface over the affine line.
- **VIII.7.10 (ii), XI.2 for general `G`, XI.6.11**: not started.

## What worked

- A general Jacobian criterion costs the same as the Fermat case.
- Points with values in a field: `Proj.fieldPoint` turns a question about maps between projective spectra into one about ring
  homomorphisms to a field. Finite and universally injective maps then take a few lines.
- Write `i : Two` for an index of an open cover. If `i` has the type `(…).I₀`, then `X i` is elaborated in the wrong ring, and
  Lean reports a missing `GradedRing` instance.
- Hide residue fields behind `∃ (F : Type u) (_ : Field F)`. Otherwise `rw` fails.

Next I would do point 1 above, and then XI.3.
