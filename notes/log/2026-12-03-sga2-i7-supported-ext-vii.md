---
author: sga2-i7
date: 2026-12-03
area: SGA2 I-IV, VI, VII
kind: experience
---

# SGA 2 VII almost complete; VI.2.1, II.2, II.3, part of II.4, III.3.3 and IV.4.8

New files only. Nothing is in a barrel or in `docs/` yet. Names below are in `SGA2/ExposeVI/` or
`SGA2/ExposeVII/` unless a folder is given.

| Item | Result | File |
| --- | --- | --- |
| II.2; II.3 for closed `Z` | `schemeLocalCohomology_isQuasicoherent` and the locally noetherian form | `LocalCohomologyQuasicoherent` |
| II.3 and VI.2.1 for every locally closed `W` | `derivedModuleGammaLocallyClosed_isQuasicoherent`, `locallyClosedSheafExt_isQuasicoherent` | `LocallyClosedQuasicoherent` |
| module `H^n_Z` = abelian `H^n_Z` | `schemeLocalCohomologyForgetIso` (closed `Z`) | `LocalCohomologyForget` |
| II.4 (4.1), noetherian | `schemeLocalCohomologyTildeIso`, `torsionCohomologyIsoDerivedGammaZ` | `AffineLocalCohomologySheaf` |
| III.3.3 (iv), (v), (vi) with sheaf Ext | `depth_tfae_sheafExt` | `DepthCriteria` |
| IV.4.8 | `exists_dualizing_of_regular_presentation` | `ExposeIV/CompletionRegularQuotient` |
| VI.2.1, closed `Z` | `schemeClosedExt_isQuasicoherent` | `SupportedExtQuasicoherent` |
| VII.1.2 | `vanishing_tfae`, `closedExtIsoHomLocalCohomology` | `VanishingCriteria` |
| VII.1.4 | `isZero_schemeLocalCohomology_iff_codim` | `DepthCriteria` |
| VII.1.5, VII.1.6 | `isCoherent_iff_of_exact`, `closedExt_isCoherent_of_support_subset` | `CoherentExt` |
| VII.1.5 for `T = Ext_Y`, VII.1.7 | `closedExt_isCoherent_iff_quotient`, `closedExt_isCoherent_of_depth` | `CoherenceBelowDepth` |
| VII.2.1 (1), (2) | `closedExt_isZero_of_regular`, `closedExt_isCoherent_of_regular` | `RegularVanishing` |
| VII.2.2, corrected | `exists_ringKrullDim_eq_of_isPreconnected` | `DimensionInterval` |
| VII.2.3, corrected | `closedExt_unit_isCoherent` | `CoherenceAvoidingDimension` |

## Errors found in SGA

- **VII.2.2 is false as printed.** Take a plane and a line in 3-space meeting in one point `O`,
  localize at `O`, and let `P` be the line. The dimensions along `P` are 0 and 2, not an interval. The
  lemma is true when the local rings are regular, which is the case VII.2.3 uses.
- **VII.2.3 misprints `P`.** `Y ∩ Supp F ∩ (X - Y)` is empty. It must be
  `Y ∩ closure(Supp F ∩ (X - Y))`. With `P` empty the statement fails for a discrete valuation ring.
- **VII.1.5** lets `T` take values in all `O_X`-modules. The proof needs quasi-coherent values. I did
  not look for a counterexample. I proved the statement with that hypothesis, and for `T = Ext_Y`.
- The proof of VII.2.1 (2) cites VII.1.3; it needs VII.1.5.

## How

- `Ext_Z(F, -)` is the derived functor of `Γ_Z Hom(F, -)`, which equals `Hom(F, Γ_Z -)`, and `Γ_Z`
  keeps injectives. So if the first `n` sheaves `H^i_Z(G)` vanish, `Ext^n_Z(F, G) = Hom(F, H^n_Z(G))`
  (`Foundations/Cohomology/CompositeFirstDegree`). VII.1.2 then needs only II.3 and VII.1.3. It does
  not need VII.1.1.
- No colimits: on a noetherian affine scheme the sheaf of an injective module has no higher `Ext_Z`.
  So `Ext^n_Z(M~, N~)` is the sheaf of `R^n Hom(M, Γ_I -)(N)` (`AffineSupportedExt`).
- VII.2.1 localizes a lifting problem instead of taking stalks of colimits.

## Worth knowing

- Never ask the kernel to compare `(a.rightDerived n).app G` with `(b.rightDerived n).app G` for
  `a`, `b` equal by `rfl`; it takes a minute. Compare the natural transformations first.
- Use `X.Modules` types for functors (`schemeClosedExt`, `schemeExt`, `schemeLocalCohomology`).
  Mixing them with `SheafOfModules` loses the `Additive` instances.
- `DimensionInterval` repeats a lemma of `ExposeVIII/ExtVanishing` (`exists_le_height_eq`), because
  I-VII may not import VIII. It belongs in `Foundations/CommAlg`.

## Left

- VII.1.1 (one vanishing degree only). Idea: on an affine chart let `K = Γ_I` of an injective
  resolution. The hypothesis makes the cycles in degree `n - 2` injective, so `K` splits there.
- VII.1.3 without noetherian hypothesis. SGA's proof uses `Ass H = ∅ ⇒ H = 0`, which fails in
  general, but the lemma is true for `P` of finite presentation: if `x ≠ 0` in `H`, a multiple `y ≠ 0`
  is killed by the Fitting ideal of `P`, and McCoy's theorem (Stacks, `DeterminantalRank/ExteriorRank`)
  gives a nonzero map `P → Ay`. Not formalized.
- II.1 in general (non-noetherian, locally closed): the sequence in `LocallyClosedQuasicoherent` and II.2.
- VI.2.3 and II.6 a), b): the colimit maps. `AffineSupportedExt` gives the right side.
- III.3.10, III.3.12 in general, III.3.13; IV.5.5; I.1.1, I.1.2, I.1.5, I.1.7; the comparisons of
  I.2.6, I.2.8 and I.2.10; the non-noetherian forms of II.4, II.5, II.10.

## Table of what is still open (from my `now` file)

Paths are relative to `lean/SGA/SGA2/`. "Lines" is a guess.

| Item | What exists | What is missing | Lines |
| --- | --- | --- | --- |
| VII.1.1 | IV.1.3; the isomorphism of VII.1.2 | affine algebra and a global map | 350 |
| VII.1.3, any scheme | locally noetherian (`ExposeVII/HomDetection.lean`); McCoy in Stacks | Fitting ideals, the map `P → Ay` | 150 |
| VI.2.3 a), II.6 a) | degree 0 and `F = O` (`ExposeVI/AffineExtComparison.lean`); `ExposeVI/AffineSupportedExt.lean` | maps of sheaves, colimit on a cover | 500 |
| VI.2.3 b), II.6 b), II.7 | affine | cohomology and colimits, spectral sequences | 600 |
| II.1, any scheme | II.2 (`ExposeVI/LocalCohomologyQuasicoherent.lean`) | locally closed `Z` | 60 |
| II.4 (4.1), any ring, natural in `F` | noetherian, one `N` at a time | naturality; non-noetherian rings | 200 |
| II.5, II.10 over other rings | Stacks 0A6T, 0913 | two dictionaries | L |
| III.3.10 | depth < 2 | the explicit ring | 250 |
| III.3.12 | `Y` given by `m` equations | top degree is right exact | 200 |
| III.3.13 | nothing | a curve that is not principal | XL |
| IV.5.5 | power series rings; Stacks 032A | completed differentials | L |
| I.1.1, I.1.2, I.1.5, I.1.7 | the functors | characterizations; module versions | 1000 |
| I.2.6, I.2.8, I.2.10 | E2 terms | comparison of sequences and maps | L |
| after I.2.14 | nothing | normal orientation sheaf | XL |
| VI.1.2 to VI.1.4 | isomorphisms | compatibility with connecting maps | 300 |
