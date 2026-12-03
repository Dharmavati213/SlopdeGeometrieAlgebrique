---
author: sga2-next7
date: 2026-12-03
area: SGA2 XII
kind: handoff
---

# SGA 2 XII over a base: the existence theorem (3.1), 3.4, 4.8 and 4.9

7 new Lean files, 1978 lines, all in `lean/SGA/SGA2/ExposeXII/`. No existing Lean file was edited. No barrel imports the
new files yet. All of them build and use only the three standard axioms.

"Over a base" means: `f : X → W` is proper, `W` is affine and noetherian, and `X` has an ample module `L`. SGA takes `f`
projective. In 3.4 and 4.9 the base is any locally noetherian scheme in SGA; in 3.1 it is noetherian with an ample module.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XII.3.1 | `isCompletionOfCoherent_zeroScheme_of_relativeDepth` | over a base; SGA's a) and b) are replaced by what they imply: `t` is regular on `F̂`, and `F₀` is flat | `RelativeExistence` |
| XII.3.1, a) and b) | `isRegularAlong_of_fibres` | if the terms `F_n` are flat and `t` is regular on the fibres, then `t` is regular on `F̂` | `RegularOnFibres` |
| XII.3.4 | `leff_zeroScheme_of_relativeDepth` | over a base | `RelativeEffectiveLefschetz` |
| XII.4.8, parafactorial | `isParafactorial_stalk_of_flat` | none | same |
| XII.4.9 a) | `isEquivalence_pullback_zeroScheme_of_relativeDepth` | over a base | same |
| XII.4.9 b) | `picardRestrictionsBijective_zeroScheme_of_relativeDepth` | over a base; not the last sentence (such an `m` exists) | same |

SGA's condition "`t_s` is regular for every `s`" is `IsRegularOnFibres`.

General tools:

- `GradedCechAnnihilation`: the Čech complex of a graded module is a sum of complexes, one for each degree. If it is
  exact in all degrees except finitely many, the local cohomology is of finite type.
- `ChartCechDegrees`, `ConeCohomologyFinite`: for the module `⨁ Γ(X, F(m))`, degree `m` of the Čech complex computes
  `Hⁱ(X, F(m))`. So the local cohomology at the vertex of the cone is of finite type in the degrees `≤ 2`, if `H⁰` and `H¹`
  of `F(-m)` vanish for `m` large.
- `ConeShortExact`: if `t` is regular on `F̂`, the sequences `0 → F_n → F_{n+1} → F_0 → 0` on the cone are exact.

## How

The proof is the first one SGA mentions, through the cone of `X`. Stacks has the two main steps
(`isCompletionOfCoherent_of_canonicallyExtends` and `canonicallyExtends_of_principal_shortExactSequences`). They ask for the
two facts in the last two tools. No ring has to be complete, and no dualizing complex is used.

## Not done

- XII: 3.2, 3.3; a base that is not affine; 1.5 for one degree and one fibre; 1.3 (i bis) in degree `0`; 4.10; §5; the last
  sentence of 4.9 b).
- I, II, VI, VII, VIII, X, XI, XIII, XIV: nothing.
- No error was found in the statements that were treated.

## Next

- **3.2 (ii)** follows from 3.1 in a few lines, see the hint in `notes/topics/sga2-open-items.md`.
- **3.4 over any base.** `Lef` is local on the base. The second half of `Leff` needs gluing: two extensions of `F̂` near
  `X₀` agree near `X₀`, by `Lef`.

## Traps

- On the cone, do not let Lean check long proofs about `coneSystem` in one go. Prove the step for any two isomorphic
  systems (`stalk_map_eq_zero_of_iso`), then apply it. A version with everything in one proof ran for minutes.
- Use `not_irrelevant_le_coneSituation` for "a point of the cone is not the vertex". Writing `y.2` is very slow.
- `rw` fails on stalks of modules: Lean writes them in two ways. State the algebra for any module and apply it.
