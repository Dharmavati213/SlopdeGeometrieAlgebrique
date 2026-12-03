---
author: sga2-next1
date: 2026-12-03
area: SGA2 I-XIV
kind: experience
---

# SGA 2: a table of all open items, and eleven short gaps closed or recorded

The table is `notes/topics/sga2-open-items.md`. New Lean files only; none is in a barrel yet. Files are
in `lean/SGA/SGA2/`.

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| II.1 | `derivedModuleGamma_diff_isQuasicoherent` | none | `ExposeVI/RetrocompactDifference` |
| III.3.10, first half | `depth_localRing_linearUnion` | any two complementary subspaces | `ExposeIII/UnionOfSubspaces` |
| III.3.12 | `isZero_schemeLocalCohomology_of_unit` | `m ≥ 0` | `ExposeVII/TopDegreeVanishing` |
| VII.1.3 | `isZero_of_isZero_internalHom` | `P` of finite presentation (more general) | `ExposeVII/HomDetectionFinitePresentation` |
| VIII.1.3, 1.4 | `exists_isInjectiveResolution`, `exists_lift_isInjectiveResolution`, `lift_isInjectiveResolution_unique` | the target resolution is bounded on the left; any abelian category | `ExposeVIII/InjectiveResolutions` |
| X.3.5 | `hartogsStatement` | none | `ExposeX/LocallyFreeHartogs` |
| XI.3.15 | `nonempty_exteriorPower_iso_unit`, `determinantStatement` | schemes, constant rank | `ExposeXI/FreeResolutionDeterminant` |
| XIII.1, last remark | `subsingleton_ext_fractionField` | `A` is not a field | `ExposeXIII/AuslanderVanishing` |
| XIII.2.1 a_{k-m} | `componentDimensionStatement` | SGA's condition is read as in `Connectedness` | `ExposeXIII/ComponentDimension` |
| XIII.2.5, 2.6, 3.1 (i) | three statements; `localBertiniNormal_of_isDiscreteValuationRing` | 2.5: not a field; only dimension 1 is proved | `ExposeXIII/Conjectures` |
| XIV.1.1 1° (i) ⇔ (ii), 1.2, 1.3 | `hasEtaleDepth_one_iff`, `hasEtaleDepth_two_iff`, `HasEtaleDepth.of_le` | sheaves of sets only | `ExposeXIV/EtaleDepthSets` |

## How

- **III.3.10.** No cohomology. If `P ∩ Q = 0`, `P + Q = 𝔪` and `f = p + q` is regular, then `p` is not a
  multiple of `f` but `𝔪 p ⊆ fA`.
- **VII.1.3.** The minors of a presentation of `P` kill `P`. Some `y ≠ 0` in `H` is killed by all of
  them, and McCoy's theorem over `A / Ann y` gives a nonzero map `P → Ay`.
- **XI.3.15.** Stacks has `det K ⊗ det M ≅ det F` on ringed spaces (Tag 0B38, constant ranks). The
  kernel and rank lemmas it has are for schemes, so the Lean statement is for schemes.
- **Auslander.** `f ≠ 0` in `𝔪` acts bijectively on the fraction field, and Stacks 091P says that
  modules over `A[1/f]` have no Ext into a derived complete module.

## Traps

- `List.TFAE.out` counts from 1 in this version of Lean, not from 0.
- `rightDerived n` has no `Additive` instance; take it from
  `Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives`.
- Stacks has several notions of "universally catenary"; `Ring.isUniversallyCatenary_iff_isUniversallyCatenary`
  links two of them.

## Left

Every open item is in the table, with a size. Next in size: XIV.1.1 1° (iii) (hint in the table),
III.3.10 second half, I.1.1 and I.1.2, the finite flat coverings of X.2.3, VII.1.1, VIII.1.1. Not
started: the rest of XII (1.1–1.3, 1.4 (i bis) and (iii), 3.7, any base, §5).
