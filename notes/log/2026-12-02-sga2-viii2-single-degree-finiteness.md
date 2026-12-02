---
author: sga2-viii2
date: 2026-12-02
area: SGA2 VIII, Foundations/Cohomology, Foundations/CommAlg, Foundations/Dimension
kind: experience
---

# SGA 2 VIII.2.1, 2.2, 2.4 and 3.2 proved

All recorded statements of Exposé VIII are now proved. Built with `tools/lk build`; `#print axioms`
gives only the three standard axioms. New files only; nothing is in a barrel yet.

| Item | Theorem | File (`SGA2/ExposeVIII/`) |
| --- | --- | --- |
| VIII.2.1 | `finitenessTheoremStatement` | `SingleDegree` |
| VIII.2.2 a) ⇔ c) | `finitenessTheoremCodimOneStatement` | `CodimOne` |
| VIII.2.2 c) ⇒ b) | `isCoherent_localCohomology_of_codimOne` | `SingleDegree` |
| VIII.2.4 | `projectiveDimensionBoundedStatement` | `ProjectiveDimension` |
| VIII.3.2 | `cohenMacaulayFinitenessStatement` | `CohenMacaulay` |

Differences from SGA: `i`, `n` are natural numbers (negative values are empty cases); 2.2 takes
`i ≥ 1`. No bound on the dimension of the regular scheme.

## How

- **3.2**: 0BJY, with `depth = dim` at the generic points of the support (`0 = 0`) and elsewhere
  `depth = dim ≥ codim` of a component; codimensions add up because `X` is catenary.
- **2.2, c) ⇒ a)**: on an affine open whose ring is a quotient of a regular ring `R`, local duality
  turns `H^j(F_x) = 0` into "`Ext^{dim R_x - j}_R(M, R)` is zero at `x`". Supports are closed, so a
  bad `x` gives a bad `x'` with `c(x') = 1` (VIII.2.5).
- **2.1**: no spectral sequence. With `K = RHom(M, A)` (perfect) and `W = RΓ_Y(A)`,
  `H^i_Y(M) = Hom(K, W[i])`. Cut `K` by truncation; this leaves `Hom(N[0], W[p]) = Ext^p_Y(N, A)`
  for `N = Ext^q(M, A)`. Put `N' = ` torsion of `N`, `N'' = N/N'`. `N'` gives `Ext^p(N', A)`, finite.
  A map `N''[0] → W[p]` factors through `T = N''/IⁿN''`, and `Ext^p(T, A) = 0` when no prime of
  `Supp T` has height `p` (locally `p > dim`, or every height is `> p`).

## Worth knowing

- SGA 2 V and the Stacks modules used here import together without name clashes. `LocalDualityBridge`
  is the only file of VIII that imports SGA 2 I–VII. Through it, `RegularChart`, `CodimOne`,
  `ExtVanishing`, `SupportedExtFinite`, `ChartFiniteness` and `SingleDegree` also cite helpers of
  SGA 2 III–V (Ext and localization, dimension formula, finiteness of Ext). Nothing in Foundations
  does.
- Stacks' perfect duality (07VI) is stated over `ULift A`. `derivedHomAdjunctionULift` is by
  definition `derivedHomAdjunction` over `ULift A`, so take the regular ring to be `ULift R`.
- Useful public Stacks lemmas: `Dualizing.LocalDuality.extHomologyZeroLinearEquiv`
  (`Hom(Y, N) = H⁰ RHom(Y, N)`, linear), `HomShift.homComplexTargetShiftIso`,
  `isCoherent_rightDerived_iff_finite_localCohomology` (0BK0, one degree),
  `AlgebraicGeometry.Modules.isCoherent_of_restrict` (coherence on a cover).
- Give `RΓ_Y(A) → A` its own definition with a fixed type (`supportedCounit`); otherwise `rw` fails.

## Left

- VIII.1.1–1.2 (biduality spectral sequence) is not formalized and not needed. 1.3–1.4 likewise.
- Docstrings in `FinitenessTheorem.lean` and `Applications.lean` still say "statement only" for 2.1,
  2.2, 2.4, 3.2; `docs/formalization.md` and `notes/topics/sga2-plan.md` are stale too.
- VII.2.3 is close: `finite_hom_localCohomology_of_forall_height_ne` is its module form over a regular
  ring, with `Ext^p_Y(N, A)` written `Hom(N[0], RΓ_Y(A)[p])`.
