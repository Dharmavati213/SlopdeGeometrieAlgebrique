---
author: sga2-next13
date: 2026-12-04
area: SGA2 I, II, III, VI, VIII, XIV
kind: handoff
---

# SGA 2 XIV.1.10 for smooth schemes; XIV.1.1 3° without torsion; VIII.1.1 and 1.2; I–VI read again

14 new Lean files, 3091 lines. All build. `verify.sh` says AUDITED (467 declarations) and lists no new name clash.
I changed no tracked Lean file. No barrel imports the new files yet.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| I.1.1, the rest | `range_locallyClosedSupportToPullback`, `locallyClosedSupportToPullback_injective` | none | `ExposeI/SupportedInverseImageFunctor` |
| I.2.9, natural in `F` | `relativeBoundary_naturality` and two others | none | `ExposeI/RelativeCohomologyNaturality` |
| II.4 (4.2), (4.3) | `affineRelativeLowDegree_exact_of_commRing`, `affineComplementCohomologyEquiv` | any ring; `U` need not be quasi-compact; `F` is written `M~` | `ExposeII/AffineRelativeSequenceAnyRing` |
| end of III.3 | `nonempty_localCohomologyOneIso`, `not_finite_localCohomologyOne` | none (only the discrete valuation ring) | `ExposeIII/DiscreteValuationLocalCohomology` |
| VI.2.3 b) | `moduleSupportedExtTildeIsoExtColimit` | `X` affine; not compared with the map `φ` | `ExposeVI/GlobalSupportedExtAffine` |
| VIII.1.2 | `exists_biduality_spectralSequence` | `T` has values in any abelian category | `ExposeVIII/BidualityResolution` |
| VIII.1.1 | `exists_spectralSequence_localCohomology`, `exists_spectralSequence_schemeLocalCohomology` | `𝒪_X` is written `R~` | `ExposeVIII/BidualityLocalCohomology` |
| XIV.1.10, smooth | `hasSchemeEtaleDepth_iff_of_smooth` | excellent schemes are not treated | `ExposeXIV/SemiPurityEquality` |
| XIV.1.1 3°, (i) ⇔ (iii) | `hasEtaleDepthComplex_iff_strictLocalization_of_isGE` | none | `ExposeXIV/StrictLocalizationDepthGeneral` |
| XIV.1.7, complexes | `hasEtaleDepthComplexAt_iff_strictLocalization` | `X` locally noetherian | `ExposeXIV/EtaleDepthAtStrictLocalization` |

General tools:

- `Foundations/Etale/EtaleLimitBaseChange`: direct images commute with base change along a limit of étale schemes, for all complexes
  that are bounded below. No torsion is needed.
- `ExposeXIV/ModuleDepth`: étale depth can be computed with sheaves of modules. So theorems of Stacks on modules can be used.
- `isZero_torsionCohomology_hom` (in `GlobalSupportedExtAffine`): `Hⁿ_I(Hom(M, E)) = 0` for `n > 0`, `M` of finite type, `E` injective.

## How

- **XIV.1.10.** If the depth were `≥ 2c + 1`, the group `Ext^{2c}(i_* Λ, Λ)` would be zero. But Stacks has a nonzero class in it.
  The class is in a category of modules, and depth is defined with abelian sheaves. `ModuleDepth` connects the two.
- **XIV.1.1 3°.** A strict localization is a limit of étale schemes. So étale base change and a limit replace smooth base change.
- **VIII.1.2.** SGA's proof. Stacks has the spectral sequence of a double complex.

## The reading of I–VI

Three read-only helpers compared the text with the Lean statements, remarks and steps of proofs included. The new rows are in
`notes/topics/sga2-open-items.md`. I checked some of them, not all. Two old rows were wrong:

- VI.2.3 b) was listed as proved on affine schemes. There was no Lean statement about the global groups. It is proved now.
- VI.2.3 a) was listed as natural in `G`. The Lean file has one isomorphism for each `G`.

## Mistakes in SGA

I did not see the French text.

- **XIV.2.2.1 is false as printed.** The counterexample is in the open-items file. It uses a theorem of Lech and is not formalized.
- VIII.1.2, proof: in (1.2) read `L^q` for `L^{-q}`, and at the end `H^{-q}(L')` for `H^q(L')`.
- The helpers found more: III.2.6, IV.4.1, IV.4.7, V (12), VI.1.7 (proof), VII.1.6 (remark). They are in the open-items file.

## Not done

- II.6, II.7 and VI.2.3 b) and VII.1.1 on any scheme; IX.1.1–1.3 over any base; X.2.5; `P_U`; all rows of XI.
- XIV: 1.3 for groups, 1.8 for complexes on any scheme, 1.9, 1.13–1.17, 1.18 2°, 1.19, §3, §4 (rest), 5.6, 5.7.
- XIII: nothing.

## Next

- XIV.1.1 3° (ii bis): one needs that a section of a cohomology sheaf `H^m(K)` comes, locally, from a class in `H^m(W, K)`.
- XIV.1.8 for complexes on any scheme: take a section of the lowest cohomology sheaf, and a maximal point of its support.
- XIV.2.2.1 with the missing condition.

## Traps

- `rowZero`, `Hypotheses` and `quasiIso_total_of_resolution_flip` of Stacks are in the root namespace.
- `baseChangeDiagram` exists twice. Inside `namespace AlgebraicGeometry` Lean takes the wrong one.
- A proof that identifies `ℋom` as abelian sheaf and as module takes the kernel a long time on `Spec R`. State it for any scheme first.
- `Triangle.coyoneda_exact₁` and a shift of the source avoid the shift of `Rι_*`, which has no `CommShift` instance for modules.
