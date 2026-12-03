---
author: sga1-next18
date: 2026-12-03
area: SGA 1 XII.5.5, XI.6.11, I.2.2, reading of I–XII
kind: handoff
---

# XII.5.5 for ramified coverings, and a list of what is left in SGA 1 I–XII

12 new Lean files, about 3800 lines. All are built and pass `verify.sh`.

## Proved

| Item | Result | Theorem | File |
| --- | --- | --- | --- |
| XII.5.5 | If `Y` has codimension at least 2, every normal finite covering of `X ∖ Y` extends to `X`. It may ramify anywhere. | `nonempty_normalExtension_of_codimAtLeastTwo` | `GrauertRemmertRamified` |
| XI.6.11, last sentence | `Ext¹(A, G) ≅ Hom(D(G), B)`, with a functor in place of `B` | `extEquivPrimitivePicHomCartier` | `AbelianVarietyCartierDual` |
| I.2.2 | Over a complete local ring, quasi-finite means finite | `finite_quotient_iff_finite_of_isAdicComplete` | `QuasiFiniteComplete` |

How these differ from SGA:

- **XII.5.5.** Codimension at least 2 means: the ideal of germs that vanish on `Y` has height at least 2. "Finite covering" means: finite, and the
  maps of local rings are injective. For normal spaces this should be the same as SGA's condition on components. I did not prove that in Lean.
- **XI.6.11.** Our `B` is the functor of primitive line bundles on `A`. The dual abelian variety represents it. I did not prove that it is
  representable. This is the only thing missing in XI.6.11.
- **I.2.2.** No difference.

## The proof of XII.5.5

SGA uses the theorem of Remmert and Stein, and Serre's extension theorem. This proof uses neither.

1. The covering branches over a set `Z`. Near each point, `Z` lies in a hypersurface (`exists_hypersurface_branchLocus`).
2. `Z` is rigid: if it is too small in a box, the covering is trivial there, so `Z` does not meet the box (`forall_notMem_branchLocus`).
3. A rigid set is the set of roots of a monic polynomial (`exists_polynomial_of_rigid`).
4. Near a point of `Y`, choose a small circle that misses `Z` and `Y`. Inside it, `Z` is the set of roots of one polynomial. Its coefficients are bounded,
   so they become holomorphic when multiplied by `τ²`, where `τ = 0` contains the projection of `Y` (`RigidSet.exists_hypersurface_of_thin`).
5. So `Z` lies in a hypersurface, and XII.5.4 applies.

Two tools may be useful elsewhere: Riemann's extension theorem in several variables (`AnalyticGeometry.exists_extension_of_bounded`), and a
polynomial for a hypersurface in given coordinates (`exists_polynomial_of_direction`).

## What is left in SGA 1 I–XII

Four read-only helpers compared the text of I–XII with the docstrings, number by number. They compiled nothing. I compared some of their main claims with the docstrings and found no
disagreement. I did not check every line. All rows are in `notes/topics/sga1-open-items.md`.

Numbered statements that are weaker in Lean than in SGA, or missing:

| Exposé | Numbers |
| --- | --- |
| I | 8.2, 10.1 |
| II | 4.9, 4.11, 4.17 (iii bis), 5.6 |
| III | 1.4–1.7, 5.2, 5.3, 5.4, 5.8, 6.1 |
| IV, VI | none |
| V | 5.10, 5.11, first sentence of 6.12 |
| VIII | 1.12, 5.1, 5.8 (very ample), 6.5 (quasi-affine), 7.10 |
| IX | 1.1, 1.2, 1.9, 5.8 (the jacobian), 6.2, 6.4, 6.12 |
| X | 2.3 and 2.4 (the specialization map itself), 2.5, 2.8, 2.14, 3.8, 3.9 |
| XI | 2 (group law if `G` is not affine), 3 (Serre's surface), 4.6–4.8, 5 (functoriality), 6.1–6.3, 6.5, 6.6 and 6.10 (the examples), 6.11 (the dual) |
| XII | 2.4 (irreducible), 3.3 (two examples), 5.0 (the definition), 5.1 (`X^an`, `X` not separated), 5.6 (quoted) |

Also open: remarks and text without a number. One row per group is in the open-items file.

IX.6.2 is stated in Lean only for quasi-separated fibres. I believe it is true without this, but there is no proof yet.

Parts of `docs/formalization.md` and of some barrels are out of date. For example, the docs say that every numbered statement of VIII is proved. The helpers
found these places too:

- `ExposeIX.lean`, end, and `ExposeX.lean`, end: they list items as open that are proved.
- `ExposeXII.lean`: it says that the universal property is proved only for affine `X`. It is proved for all.
- `ExposeIII.lean`: "Still missing" lists items that are proved.

## Not done

- XI.3: Serre's own surface and the projective cone. What SGA wants to show is proved by other examples (see the row).
- VIII.7.10: not started. It needs Hironaka's threefold.
- XI.2: the group law of `Ext(A, G)` if `G` is not affine.
- IX.5.8: the jacobian. Not cheap.

## What I would do next

- II.4.11: (iii) follows from (i) by a change of generators; about 120 lines.
- VIII.1.12, 5.1 b) and 6.5: each is a short separate file.
- IX.6.2: try a finite affine cover, and IX.3.1 for the overlaps.
