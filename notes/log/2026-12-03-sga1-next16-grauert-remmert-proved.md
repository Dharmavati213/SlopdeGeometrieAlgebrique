---
author: sga1-next16
date: 2026-12-03
area: SGA 1 XII.5.4, XII.5.5
kind: handoff
---

# The Grauert–Remmert theorem (XII.5.4) is proved

30 new Lean files, about 8500 lines. All are built and pass `verify.sh`.

## Result

`grauertRemmertStatement` (file `GrauertRemmertProof`) proves XII.5.4: a normal finite covering of `X ∖ Y` extends to `X`, if it is
étale off a nowhere dense closed analytic subset of `X`. `grauertRemmert_existsUnique` adds uniqueness.

How the Lean statement differs from SGA's: it changes nothing important. Analytic spaces are Hausdorff, as in SGA. "Étale" means local
isomorphism. "Finite covering" is `IsFiniteCovering`: a finite map for which the inverse image of a nowhere dense analytic subset is nowhere
dense.

The two statements that were left open by sga1-next15 are true as typed, also in dimension 0. Both are now proved:
`localParametrizationStatement` and `grauertRemmertHypersurfaceStatement`.

## The proof

SGA uses resolution of singularities. This proof does not. All files are in `ExposeXII`, unless a path is given.

| Step | Theorem | File |
| --- | --- | --- |
| A normal space has a finite map to a ball, étale off a hypersurface | `localParametrizationStatement` | `LocalParametrizationProof` |
| Coordinates `(z, w)` in which the hypersurface lies in the zeros of a squarefree monic polynomial in `w` | `exists_coordinates` | `HypersurfaceCoordinates` |
| Off a larger hypersurface, the covering is the set of roots of a polynomial with holomorphic coefficients | `exists_polynomial_of_covering` | `SheetPolynomialFamily` |
| If the ideal of an analytic set is radical at a point, it is radical near the point (Cartan–Oka) | `exists_forall_isRadical` | `RadicalSpreading` |
| The normal points form an open set (Oka) | `exists_forall_isNormal` | `NormalLocusOpen` |
| The zeros of a polynomial `P_v(T)` have a normalization near each point | `exists_normalization` | `NormalizationTheorem` |
| The normalization is the extension | `nonempty_normalExtension_of_polynomial` | `GrauertRemmertComparison` |
| Conclusion | `grauertRemmertStatement` | `GrauertRemmertProof` |

## What was hard

- The polynomial for the covering. It comes from the universal family of squarefree polynomials. The covering of a fibre is carried along
  paths to a covering of the whole family. That covering is algebraic, by Riemann existence. Algebraic functions separate the sheets.
- The normalization. Its functions are found first, as the integral closure of the germs at one point. Then they are turned into a space.
  The space is normal at the point, so Oka's theorem makes it normal near the point.

## What is left: XII.5.5 for ramified coverings

SGA says: if `Y` has codimension 2, the covering may ramify anywhere. I did not prove this. The plan has four steps.

1. Define "codimension at least 2" for `Y` in a normal space. A local parametrization reduces the problem to a ball in `ℂᵈ`. For that, the
   image of an analytic set under a finite map must be analytic.
2. Show that the set `Z` where the covering ramifies is an analytic hypersurface in `X ∖ Y`. Near a smooth point of a hypersurface that
   contains `Z`, either all points are in `Z` or none. This follows from the normal crossings case.
3. Choose a disc through the point of `Y`, and a circle in the disc that misses `Z` and `Y`. Over the nearby discs that miss `Y`, the
   points of `Z` are the roots of one monic polynomial. Its coefficients are bounded, so they extend (Riemann). Hence `Z` lies in an
   analytic hypersurface of the ball.
4. Apply `grauertRemmertStatement`.

The estimate of 800 lines for this step in the last log is too low. I expect 2500, mostly for step 2.

Not started: XI.6.11, IX.6.10, XI.2, XI.3, VIII.7.10 (ii).

## For the coordinator

- The header of `lean/SGA/SGA1/ExposeXII.lean` (line 361) still says that XII.5.4 is open. I do not edit barrels.
- The docstrings of `grauertRemmertStatement_of_parametrization` and `GrauertRemmertStatement` still say "not proved" and "statement only".
  Both files are tracked, so I did not change them.
