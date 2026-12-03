---
author: sga2-next4
date: 2026-12-03
area: SGA2 XII, XIV
kind: handoff
---

# SGA 2: duality and the sheaves Ext on projective space (XII.1.2–1.4), geometric depth (XIV.5.2)

9 new Lean files, 2243 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build and
use only the three standard axioms. Files are in `lean/SGA/SGA2/` unless another folder is given.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XII.1.2 (6) | `exists_bijective_extTwistToSections` | any proper `X` with an ample module; `Extⁿ(F(-m), G) ≅ Extⁿ(F, G(m))` is not stated | `ExposeXII/SheafExtDuality` |
| XII.1.2 (5) | `exists_bijective_projectiveSpaceDualToSheafExt` (and `exists_bijective_dualCohomologyToSheafExt`) | none (and: any proper `X` with dualizing complex `M[d]`) | same |
| XII.1.3 (i) ⇔ (ii) ⇔ (ii bis) | `exists_isZero_projectiveTwist_iff_isZero_schemeExt_canonical`, `…_unit` | `i ≤ r` | same |
| XII.1.3 (i) ⇔ (iii), (ii bis) ⇔ (iii) | `exists_isZero_projectiveTwist_iff_localCohomology`, `isZero_schemeExt_unit_iff_localCohomology` | `i ≤ r` | `ExposeXII/CohomologyVanishing` |
| XII.1.3 (iii) ⇔ (iv) | `forall_isZero_localCohomology_iff_pullback` | `i ≤ r`; any smooth surjective `π` of relative dimension 1 | `ExposeXII/ProjectingCone` |
| XII.1.4 (ii) ⇔ (iii) | `forall_lt_sheafDepthAt_iff_pullback` | `X` of finite type over a field; `π` as above | same |
| XIV.5.2 | `ringKrullDim_add_spanFinrank_eq` | none | `ExposeXIV/GeometricDepth` |
| XIV.5.4, inequality | `ringKrullDim_le_add_spanFinrank` | `A = B/I` with `B` regular | same |

General tools: `Foundations/Cohomology/LeftExactHomologyEdge` (the edge map of a composed functor, without spectral
sequences), `ExposeXII/ExtFlatBaseChange` (`S ⊗ Extⁿ_R(M, N) ≅ Extⁿ_S(S ⊗ M, S ⊗ N)`, `S` flat, `M` finite),
`ExposeXII/SheafExtTwist` (`ℰxt` and twists), `ExposeXII/LocalToGlobalExt` (`Extⁿ → H⁰(ℰxtⁿ)`, `k`-linear),
`ExposeXII/SheafExtStalk` (`ℰxtⁿ(M~, N~) = Extⁿ(M, N)~`; the stalk of `ℰxtⁿ` vanishes iff `Extⁿ` of the stalks does).

## How

- **XII.1.2.** No spectral sequence. If a complex and its cohomology consist of acyclic sheaves, then `H⁰` commutes
  with taking cohomology; this is a short induction on cycles and boundaries. Apply it to `ℋom(F, I)` for an injective
  resolution `I`. Twists are handled with adjoint functors.
- **XII.1.3 (iii), (iv).** Local duality is V.2.1. Flat base change of `Ext` does both the stalks and the cone.
- **XIV.5.2.** SGA uses completions and Cohen's theorem. Here one counts the relations between generators of the maximal
  ideal, modulo the trivial ones (Koszul `H₁`). That number minus the number of generators depends only on `A`.

## Not done

- XII: 1.3 and 1.4 (i bis); 1.3 for any projective `X`; everything over a base; §5 except 5.1 and 5.11 3°.
- I–XI, XIII: nothing. II.9 was not settled.
- XIV: 1.1 3° (iii), 1.10, 1.13–1.17, 2–4; 5.3 for rings that are not quotients of regular rings; equality in 5.4; 5.5.

## Found on the way

- The tracked file `lean/SGA/SGA2/ExposeVI/SheafTensorFunctor.lean` does not build. Nothing imports it. A repaired form
  of the part I needed is `sheafTensorRightHomAdj` in `SheafExtTwist`.
- The module docstring of `ExposeXII/DepthVanishing.lean` still says that XII.1.1–1.3 are not formalized.

## Traps

- There are two definitions of "coherent" and two of "ample". Write `SheafOfModules.IsCoherent` and
  `Stacks.Ample.IsAmple`; `Stacks.AmpleBridge.isAmple_iff_isAmple` links the two kinds of ample.
- There are two tensor products on `X.Modules`; `SheafOfModules.sheafTensorIso` links them.
