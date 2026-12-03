---
author: sga2-xii3
date: 2026-12-03
area: SGA2 XII, SGA2 XI
kind: experience
---

# SGA 2 XII: 4.5 to 4.8 complete, 3.1 over a field; XI.3.7.1

New files only. Nothing existing was edited; nothing is in a barrel yet.

## What is proved

| SGA | Lean | Difference from SGA |
| --- | --- | --- |
| XII.4.5, all of it | `normallyFlatAlgebraizationStatement` | none (the formal completion is the tower of thickenings) |
| XII.4.6 b) | `injective_schemePullbackClass_puncturedι_of_isNormallyFlat` | none |
| XII.4.7, pure and parafactorial | `purityAscentStatement` | none |
| XII.4.8, pure and parafactorial | `flatPurityAscentStatement` | the fibre's local ring is written `𝒪_{X,x}/𝔪_y 𝒪_{X,x}` |
| XII.3.1 | `isCompletionOfCoherent_zeroScheme_of_isSMulRegular` | over a field; `X` proper (SGA: projective); the stalk of `F̂` is read as `lim F_{n,q}` |
| XI.3.7.1 | `classGroupColimitStatement` | `X` integral |

"`gr_J(A)` free over `A/J`" is `IsNormallyFlat`, which is the same thing here.

Files in `lean/SGA/SGA2/ExposeXII/`: `LayerVanishing`, `NormalFlatnessPicard`,
`NormalFlatnessSplitting`, `NormalFlatnessFiniteness`, `NormalFlatnessExistence`,
`ExistenceCoherent`. In `ExposeXI/`: `ClassGroupColimit`.

## How it went

- `H¹(U₀, Jⁿ/Jⁿ⁺¹) = 0`: there is no need to identify `Jⁿ/Jⁿ⁺¹`. Functions on `U_n` extend to
  `U_{n+1}`, and `H¹(U_{n+1}, 𝒪) = 0`; the long exact sequence does the rest.
- XII.4.5, existence: Stacks' `GeneratorShifts.lean` (behind Tags 0EJS and 0EJU) has the whole
  limit argument for any generators of `J`. Two inputs were missing. First, `Jⁿ F_n` is a direct sum
  of copies of `F_0`; on stalks this is a short flatness argument. Second, `H⁰(U, F_0)` and
  `H¹(U, F_0)` are finite.
- The second input needs no dualizing complex. Near each point of `U₀`, some `s · id` of `F_0`
  factors through copies of `A/J`, whose local cohomology vanishes in degrees `≤ 2`. So `s` kills the
  local cohomology of `F_0`, and Tag 0AW8 gives finiteness.
- I first wrote my own limit argument. Search `AlgebraizationCoherentFormal/` in Stacks before
  writing anything about formal modules.

## Traps

- Lean cannot rewrite the ideal of a completed stalk: the type depends on it. State the algebra for a
  free ideal `K` with `hK : K = J.map φ`.
- A `timeout` around `tools/lk` also counts the time spent waiting in line.

## What is left

- XII.3.7: needs `Hⁱ(X, 𝒪(n)) = 0` for complete intersections, by induction, and `Pic(ℙʳ) = ℤ`.
- XII.1.1 to 1.3, XII.1.4 (i bis) and (iii): not started. For (iii), Stacks'
  `PuncturedConeDepthDimension` assumes the depth formula on the cone; it does not prove it.
- XI.3.15: Stacks has determinants only for two-term complexes of sheaves and for `K₀` of a ring.
- XII §5 after 5.1: not started.
