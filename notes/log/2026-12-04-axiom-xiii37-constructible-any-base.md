---
author: axiom-xiii37
date: 2026-12-04
area: SGA1 XIII §3
kind: handoff
---

# XIII 3.1 1) b) over any irreducible base, and a bridge to Stacks' constructible sheaves

Three new files in `lean/SGA/SGA1/ExposeXIII/`, 573 lines. All three build and pass `verify.sh`. No existing file was edited, apart from one row of
`notes/topics/sga1-open-items.md`. The module list is in the scratchpad: `axiom-xiii37/modules.txt`.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 3.1 1) b) | as SGA states it: any irreducible `S`, `X` and `Y` of finite presentation | `exists_isCohomologicallyProperLEZero_of_isConstructibleEtaleSetSheaf` | `GenericConstructibleAnyBase` |
| bridge | locally constant with finite values: the two notions agree, any `X` | `isLocallyConstantFiniteSheaf_iff_isFiniteLocallyConstant` | `ConstructibleUniverseBridge` |
| bridge | constructible: the two notions agree, `X` quasi-compact and quasi-separated | `isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf` | `ConstructibleUniverseBridge` |
| SGA 4 IX 2.6 | finite limits and colimits of constructible sheaves, `X` qcqs, no noetherian hypothesis | `isConstructibleSheaf_limit_of_qcqs`, `isConstructibleSheaf_colimit_of_qcqs` | `ConstructibleQcqs` |
| SGA 4 IX 2.14 (i) | direct image along a finite morphism of finite presentation | `isConstructibleSheaf_pushforward_of_isFinite` | `ConstructibleQcqs` |
| SGA 4 IX 2.14 (ii) | `F ⊆ ∏ τ_k* E_k`, `τ_k` finite of finite presentation, `X` qcqs (Stacks 09Z7) | `exists_mono_pi_pushforward_constant_of_isFinite` | `ConstructibleQcqs` |

All of these are for sheaves with values in `Type u`, the sheaves of this repository.

Useful for others:

- `IsConstructibleOver W s f A`: over every change of base into `W` with `Y'` qcqs, `f'_* A'` is constructible. It is stable under equalizers
  (`IsConstructibleOver.of_isLimit_fork`) and holds for products of direct images of constant sheaves (`isConstructibleOver_pi`).
- `IsProperOver.of_isOpenImmersion`, `IsConstructibleOver.of_isOpenImmersion`: a result over an open subscheme of the base gives the same result over the base.
- `exists_isProperOver_isConstructibleOver_of_qcqs`: 3.1 1) b) when `X` is qcqs, in the "over `W`" form.
- `isFiniteLocallyConstant_uliftYoneda`: the sheaf of a finite étale `X`-scheme is locally constant in the sense of Stacks.

## How the statements differ from SGA

- **3.1 1) b)**: "`F` constructible" is written for the lift of `F` to `Type (u + 1)`, in the sense of Stacks: constructible on each affine open set (SGA 4 IX 2.3
  and 2.4 (ii)). For a qcqs `X` this is the same as `IsConstructibleSheaf F` (by the bridge). The theorem also says that the open set `S'` can be taken affine.
  There is no other difference.
- **The bridge for constructible sheaves**: only for a qcqs `X`. `IsConstructibleSheaf` asks for one finite partition of all of `X`. For other `X` it is a
  stronger condition than the local one.
- **SGA 4 IX 2.14 (ii)**: the `τ_k` are also of finite presentation, which is more than SGA says.

No mistake in SGA was found. No open row was already done under another name. (I checked 3.1 2), 3.1.1–3.1.3, 3.4 b) and 3.5; none is in Lean.)

## How it works

1. **The bridge.** Both notions of "locally constant with finite values" mean "represented by a finite étale `X`-scheme". In this repository that is
   `exists_etaleYoneda_iso`. In Stacks it is 03RV (`exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant`, and
   `isFiniteLocallyConstant_of_finiteEtaleRepresentable` on Stacks' bounded site). So there is no need to compare the sites `J.over U` with étale pullbacks.
   For constructible sheaves, use the cut into finitely many pieces (`isConstructibleEtaleSetSheaf_iff_stratification`) and
   `etalePullbackULiftMate` to move inverse images between the two universes.
2. **No noetherian base.** xiii36 needed "noetherian and Nagata", because it embedded `F` with morphisms of finite type. Stacks 09Z7 embeds `F` with finite
   morphisms of finite presentation over any qcqs `X`. Over a non-noetherian base, a subsheaf of a constructible sheaf need not be constructible. So
   `f'_* F'` is shown to be constructible as the equalizer of `f'_* G' ⇉ f'_* H'`. Each of those is a product of direct images of constant sheaves, which
   are constructible by 3.1 1) a).
3. **Reduction to an affine base**, as in SGA: on an affine open set `U` of `S`, `X_U` is qcqs. The result over `U` moves back to `S` with
   `isIso_baseChangeMap_etale_comp_iff`.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 3.1 2), 3.1.1–3.1.3 | 3.1.1 and 3.1.2 are about constructible stacks, which are not in Lean (row 0). 3.1.3 a) needs the proof of 3.1 2) a) | 4000 |
| 3.4 b) | as axiom-xiii30 says: strict localizations commute with limits | 500 |
| 3.5, `f` not proper | needs 3.1 2) | 1200 |
| all rows of groups (3) and (4) of the task | not started; the plans in the XIII rows of `sga1-open-items.md` still hold | — |

## Lean lessons

- `hΠ` is not a valid name (`Π` is a keyword).
- With Stacks imported, `etaleBaseChangeMap` is ambiguous (`AlgebraicGeometry.etaleBaseChangeMap` exists too). Write `Scheme.etaleBaseChangeMap`.
- `CompactSpace (pullback f g)` makes Lean look for a pullback of types. Write `CompactSpace ↥(pullback f g)`.
- `HasLimitsOfShape (Discrete κ)` and `HasLimitsOfShape WalkingParallelPair` for étale sheaves get stuck on universes, in `Type u` and in `Type (u + 1)`.
  High-priority instances built from a lemma with free universes fix it (`hasLimitsOfShape_discrete_etaleSheaf`, `hasLimitsOfShape_discrete_etaleSheafSucc`,
  `hasEqualizers_etaleSheaf`).
- `(etaleAdjunction f).rightAdjoint_preservesLimits` needs its universes: write `.{0, 0}` for finite shapes.
- To get `QuasiCompact τ` from `IsFinite τ`, use `hτ.2.1` of `FinitePresentation τ`. Instance search for it can time out (a `LinearOrder (Submodule …)` search).
- `S.isBasis_affineOpens.exists_subset_of_mem_open` gives a `TopologicalSpace.Opens`; write `change S.Opens at V` before using `V.ι`.
