---
author: sga2-next9
date: 2026-12-03
area: SGA2 I, II, VI, VII, XIII, XIV
kind: handoff
---

# SGA 2 II.10, XIII.2.4, XIV.1.4 for coverings, XIV.1.6 d), XIV.1.20 in part; VII.1.1 is false as printed

11 new Lean files, 3015 lines. All build. `verify.sh` says AUDITED (268 declarations) and lists no name clash.
I changed no tracked Lean file. No barrel imports the new files yet.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| I.1.7: 1.3 for modules | `moduleShriekAdjunction` | none (`Z` locally closed) | `ExposeI/ModuleSupportAdjunction` |
| I.1.7: 1.4 and the first formula of 1.6 | `injective_moduleUpperShriek`, `moduleShriekUnitHomEquiv` | the second is a bijection of sets | same |
| II.4 (4.1) | `nonempty_tildeDerivedSectionsWithSupportIso` | any ring; functors on `D(A)`; `ℋ_Y` is derived on modules | `ExposeII/DerivedLocalCohomology` |
| II.5 | `cechIsoDerivedSectionsWithSupport` | any ring; functors on `D(A)`; with the complex `A → ∏ A_{f_i} → ⋯`, not the limit of the Koszul complexes | same |
| II.10 | `stableKoszulCohomology_isZero_iff_flasque` | none, with condition (b) of II.9; (c) is in `koszulHomology_isEssentiallyZero_iff_flasque` | `ExposeII/NoetherianSpectrumFlasque` |
| VI.2.3 a) | `schemeClosedExtTildeIsoExtColimit` | affine `X`; the map is not compared with SGA's `φ` | `ExposeVI/SupportedExtColimit` |
| VII.1.1, corrected | `schemeClosedExtIsoHomOfExtVanishes` | affine `X`, `n ≥ 2`; `Z` and `Y` meet `Supp(F)` in the same set | `ExposeVII/SingleDegreeHom` |
| XIII.2.4 | `normalSectionStatement` | none | `ExposeXIII/NormalSection` |
| XIV.1.4, coverings | `forall_hasEtaleDepth_one_iff_faithful`, `forall_hasEtaleDepth_two_iff_fullyFaithful`, `hasHomotopicalDepthThree_iff_isEquivalence` | depth `≥ 1, 2`: all constant sheaves of finite sets; in the third, `U` is retrocompact | `ExposeXIV/EtaleCoveringsDepth` |
| XIV.1.5 | `supportedCohomologyAddEquivSections` | `K` need not be bounded below | `ExposeXIV/EtaleDepthLowestDegreeAdditive` |
| XIV.1.6 d) | `isPurePair_of_hasHomotopicalDepthThree` | `U` retrocompact | `ExposeXIV/EtaleCoveringsDepth` |
| XIV.1.20 a), b) | `hasHomotopicalDepthThree_of_smooth` | `f` smooth, `S` normal; c) is not treated | `ExposeXIV/SmoothPurity` |

General tools:

- `Foundations/Etale/FrameTorsor`: the torsor of the numberings by `1, …, n` of a locally constant sheaf with `n` values.
- `LocallyConstantDepth`: if constant sheaves have depth `≥ n` (`n ≤ 2`), locally constant ones do too.
- `hasHomotopicalDepthThree_of_hasPurity`: `prof hop ≥ 3`, from the purity of the local rings of étale schemes.
- `rightDerivedConnectingSequence`: use it with `ConnectingSequence.extendNatIso` to compare derived functors.

## How

- **II.10.** No use of II.5. The last term of the exact sequence for `H₁(f, g)` is zero in the limit exactly when fractions
  `x / gⁿ` with support in `V(f)` come from elements of the module.
- **XIII.2.4.** A connected covering of `X'` is open in the spectrum of a finite `A`-algebra `B`. `B` is a complete local
  domain. In the spectrum of a domain only the whole space disconnects, so 2.1 applies to `B`.
- **XIV.1.4.** To extend a covering of degree `n`, extend the torsor of its numberings. The degree extends because it is a
  locally constant function.
- **VII.1.1.** The hypothesis says that one kernel in the injective resolution is injective. So one map is split, and every
  additive functor keeps its cokernel.

## VII.1.1 is false as printed

It asks for `Y ⊇ Supp(F) ∩ Z`. The proof needs `Y ∩ Supp(F) = Z ∩ Supp(F)`. The counterexample (on paper) is in
`notes/topics/sga2-open-items.md`. I checked the conditions set earlier in the section: none excludes it. I did not see the
French text. VII.1.2 is not affected.

## Not done

- II.6, II.7, VI.2.3 b) on schemes that are not affine; VIII.1.1, 1.2; the rows of XI.
- X.2.3, 2.4 (`P_U`): the row says S, but it is M for (i) and L for (ii). Idea for (i): sections over finite flat coverings are
  complete too, so `SectionsCompleteFiniteLocallyFree` passes from `U` to the covering. Then copy the proof for étale coverings.
  For (ii), the Stacks theorems one needs are private.
- XIV: 1.3 for groups and any open sets (the groups on nested open sets differ by an isomorphism); 1.1 3° (iii); 1.10; 1.13–1.17;
  1.18 2°; 1.19; 5.6, 5.7; §§2–4. I added no `…Statement`.
- XIII 2.2, 2.3, 3.1 (ii), §§4–6; all of XII.

## Traps

- If an equality of maps of étale schemes is needed on points, `rw [Scheme.Hom.comp_apply]` often fails. Use
  `(Scheme.Hom.comp_apply _ _ _).symm.trans`, and name the type of the map in `congrArg`.
- For cocones in functor categories, do not close naturality with `rfl`. The kernel runs out of time. Use `LinearMap.ext` and
  `Subtype.ext rfl`.
- `restrictGroup (restrictGroup (locConstGroup X C) _) _ = locConstGroup _ C` is true by `rfl`. So torsors under constant groups
  can be moved between nested open sets.
