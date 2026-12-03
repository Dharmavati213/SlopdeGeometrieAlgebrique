---
author: sga2-next6
date: 2026-12-03
area: SGA2 XII, XIV
kind: handoff
---

# SGA 2: the Lefschetz theorems over a base (XII.1.5, 2.1–2.5), XII.1.3 for projective schemes

10 new Lean files, 2266 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build and
use only the three standard axioms. Files are in `lean/SGA/SGA2/`.

In the table, "over a base" means: `f : X → W` is proper, `W` is affine and noetherian, and `X` has an ample module `L`.
SGA takes `f` projective, and lets `W` be any noetherian scheme.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XII.1.3 (i) ⇔ (iii), any projective `X` over a field | `cohomologyVanishingStatement` | `X` proper with an ample module | `ExposeXII/CohomologyVanishingProjective` |
| XII.1.5, 1.6 | `exists_isZero_Hgroup_twistPow_of_relativeDepth` | over a base; the depth of `F_s` is `> n` on all fibres (SGA: one degree, near one fibre); `⨁ Rⁱf_*(F(m))` is not treated | `ExposeXII/RelativeDepthVanishing` |
| XII.2.3 | `exists_bijective_Hgroup_unit` | over a base | `ExposeXII/RelativeComparison` |
| XII.2.1, 2.2 | `injective_zeroSchemeComparison_of_relativeDepth`, `isIso_zeroSchemeComparison_of_relativeDepth` | over a base; only the map to `lim Hⁱ(X_m, F_m)`, not the cohomology of the formal scheme | same |
| XII.2.4, depth `≥ 1` | `eq_zero_of_pullbackGlobalSections_eq_zero_of_relativeDepth` | over a base; `t` need not be regular | `ExposeXII/RelativeLefschetz` |
| XII.2.4, depth `≥ 2` | `lef_zeroScheme_of_relativeDepth` | over a base | same |
| XII.2.5 | `le_sheafDepthAt_of_notMem` | over a base | same |
| XII.3.5, 3.6, 4.9, the half that needs only `Lef` | `fullyFaithful_pullback_of_relativeDepth`, `surjective_map_zeroScheme_of_relativeDepth`, `injective_schemePullbackClass_of_relativeDepth` | over a base | `ExposeXII/RelativeFundamentalGroup` |
| XIV.3.4 | `exists_etale_residueField_algEquiv` | none (it is in Stacks) | `ExposeXIV/ResidueFieldExtension` |

General tools:

- `ExposeXII/FibreSyzygy`: depth of a kernel on the fibre; a module with the largest possible depth on the fibre is free.
- `ExposeXII/NegativeTwists`: `Hᵠ(ℙʳ, K(m)) = 0` for `K` locally free, `q < r` and `m` small, over any noetherian ring.
- `ExposeXII/RelativeDepth`: the condition on the fibres (`HasRelativeDepthGT`).
- `ExposeXII/ClosedImmersionFibreDepth`: twists and closed immersions do not change the depth on the fibre.

## How

- **XII.1.5.** SGA uses duality on each fibre, and has to make the bounds independent of the fibre. Here there is no duality on
  the fibres. On `ℙʳ` write `F` as a quotient of a sum `E` of sheaves `𝒪(-a)`. The kernel `K` has one more depth than `F`,
  and `Hⁱ(F(m))` sits between `Hⁱ(E(m)) = 0` and `Hⁱ⁺¹(K(m))`. After a few steps `K` is locally free. Then
  `Hᵠ(K(m)) = Extᵠ(K^∨, 𝒪(m))`, and this vanishes for every coherent module in place of `K^∨`, by induction on `q`.
- **From `ℙʳ` to `X`.** A power `L^d` embeds `X` in `ℙʳ`. The exponents are split into `d` classes.
- **XII.2.4.** Stacks already proves that sections of the powers of `L` are enough. These come from 2.2. A closed set that
  does not meet `Y` is finite over `W`, so its points are closed in their fibres.

## Not done

- XII: 1.3 (i bis) in degree `0`; 1.5 for one degree and one fibre; 3.1–3.4 and the other half of 4.9 over a base; 4.10; §5.
- XIV §§2–4 except 3.4; XIV.1: nothing. I, II, VI, VII, VIII, X, XI, XIII: nothing.
- No error was found in the statements that were treated.

## Next

- **XII.3.1 and 3.4 over a base.** This is the best next step: 4.9 follows from it. Stacks has most of it, over any noetherian
  base. The plan is in `notes/topics/sga2-open-items.md`. What is missing is that `H¹(U, F_0)` is finite on the punctured cone.
- **XIV.1.3 for groups.** The plan is right, but a torsor on `B ⊆ A ⊆ W` has to be restricted twice, and the two group sheaves
  are only isomorphic. It needs a lemma that moves a torsor along an isomorphism of group sheaves.

## Traps

- `Stacks.Ample.tensorPowModule` and `tensorPowScheme` are two models of `L^m`, and they are not equal by `rfl`
  (`tensorPowSchemeIso`).
- Write `Stacks.Ample.unitModule X` for `𝒪_X` in statements. With `SheafOfModules.unit X.ringCatSheaf`, `rw` fails and the
  stalks have no module structure.
- In a file with several steps on `projectiveSpaceOver`, prove each isomorphism of twists first for any `X`; otherwise Lean
  runs out of time.
