---
updated: 2026-12-03
---

# SGA 2: what is proved and what is open

"Proved" means: a Lean file builds and uses only the three standard axioms. Only statements that are
missing, partly proved, or proved with a stronger hypothesis than SGA's are listed. Everything else in
I–XIII is proved; see `docs/formalization.md`. Sizes are guesses in lines of Lean: S < 300, M < 1000,
L < 4000, XL more. The reasons and the architecture are in `sga2-plan.md`.

Checked against `translation/SGA2` statement by statement on 2026-12-03 (sga2-next1).

## I (cohomology with support)

| Item | State | Open part, size |
|---|---|---|
| 1.1 | proved (`SupportedInverseImage`): the subsheaf exists and is unique | that it is the repository's functor `iUpperShriek_closed`, S |
| 1.2 | proved (`ClosedSupportSubsheaf`), for any subspace | |
| 1.5 | proved (`InternalHomAdjunction`) | |
| 1.7 | 1.6 for modules, closed `Z`; 1.3 for modules, closed `Z`, is in Stacks (`modulePushforward_supportedSectionsOnClosed_adjunction`) | 1.3 for locally closed `Z`, S; 1.5 for modules, M |
| 2.6 | spectral sequence, all pages | comparison with the Leray sequence of `Z → X`, L |
| 2.8, 2.10 | both sequences are exact | the second is the sheafification of the first, M |
| (30)–(32), after 2.14 | open | orientation sheaf and Gysin map, XL |

## II, III, IV

| Item | State | Open part, size |
|---|---|---|
| II.1 | proved (`RetrocompactDifference`); `Z = U ∖ V` with the open `U` as its neighbourhood | |
| II.4 (4.1) | noetherian ring, one module at a time | any ring; natural in the module, M |
| II.5 | noetherian ring; any ring in degree 0 or for one element | any ring, L |
| II.6 a), b), II.7 | affine schemes | maps of sheaves and a colimit on a cover, M–L |
| II.9 | (b) ⇔ (c) in one degree; (a) ⇔ (b) for all degrees together; (b) in the degrees `1, …, i` gives (a) in degree `i`. In one degree, (b) ⇒ (a) is true for `i = 1` and false for `i = 2` (`SingleDegreeCounterexample`) | |
| II.10 | noetherian ring | a ring with noetherian spectrum, M |
| III.3.10 | proved: the depth is 1 (`UnionOfSubspaces`); not a complete intersection, even as a set (`SetTheoreticIntersection`, for two closed sets that meet in one point) | |
| III.3.12 | proved (`ExposeVII/TopDegreeVanishing`) | |
| III.3.13 | open | a curve that is not cut out by one equation, XL |
| IV.5.5 | power series rings | complete regular rings, differentials, L |

## VI, VII

| Item | State | Open part, size |
|---|---|---|
| VI.1.2–1.4 | isomorphisms in each degree | compatibility with connecting maps, M |
| VI.1.7 | proved. `TensorSupportObjectSequence`: a sequence with these terms is exact; `TensorSupportMaps`: its maps are those of (1.7.1) tensored with `F`. The old file `SheafTensorFunctor` does not compile and is not needed | |
| VI.2.3 a) | degree 0; `F = 𝒪` | in general, M |
| VI.2.3 b) | affine | after II.7, M–L |
| VII.1.1 | follows from 1.2 when all lower degrees vanish | one degree only, M |
| VII.1.3 | proved for `P` of finite presentation, any scheme (`HomDetectionFinitePresentation`) | |
| VII.1.5 | one exact sequence of quasi-coherent modules; `T = ℰxt_Y` | any `T` with quasi-coherent values, S |
| VII.2.2, 2.3 | proved after correction; false as printed, see the log of 2026-12-03 | |

## VIII, IX, X

| Item | State | Open part, size |
|---|---|---|
| VIII.1.1, 1.2 | open (not used by the proofs of §2) | the spectral sequence, M |
| VIII.1.3, 1.4 | proved (`InjectiveResolutions`). In 1.4 the target resolution must be bounded on the left; the counterexample is in `DualNumberCounterexample` | |
| IX.1.1, 1.4 | the maps `φ`, `φ'` | the maps `ψ`, `ρ` (cohomology of a formal scheme), L |
| IX.2.1 | IX.2.3 only | in general, L |
| IX.2.2 | for `T ⊆ V(t)` | two formal completions, M |
| X.2.3, 2.4 | étale coverings | the finite flat coverings `P_U`, S |
| X.3.3 "⇐" | noetherian `X` | locally noetherian, M |

## XI

| Item | State | Open part, size |
|---|---|---|
| 2.1, 2.2, 3.12, 3.18 | noetherian `X` | locally noetherian, M |
| 3.7.1, 3.8 | integral `X` | normal, not connected, S |
| 3.15 | proved on schemes, constant rank (`FreeResolutionDeterminant`) | any ringed space, S–M |

## XII

| Item | State | Open part, size |
|---|---|---|
| 1.1 | proved (`ProjectiveDuality`), for `F` quasi-coherent | |
| 1.2 | proved (`SheafExtDuality`), also for proper `X` with an ample module and dualizing complex `M[d]`; the first isomorphism of (6) is in `CohomologyVanishingAllDegrees`, as one of groups | |
| 1.3 | on `ℙʳ_k`: (i) ⇔ (ii) ⇔ (ii bis) (`SheafExtDuality`), ⇔ (iii) (`CohomologyVanishing`), ⇔ (iv) (`ProjectingCone`); (i) ⇔ (iii) ⇔ (iv) for every `i` (`CohomologyVanishingAllDegrees`); (i) ⇔ (i bis) for `i ≥ 1`, any proper `X` with an ample module (`GradedCohomology`) | (i) ⇒ (i bis) for `i = 0` (Serre: `⨁ H⁰(X, F(m))`, `m ≥ 0`, is of finite type), M; (i) ⇔ (iii) for any projective `X` (`CohomologyVanishingStatement`), M |
| 1.4 | (i) ⇔ (ii) (`DepthVanishingIff`); (ii) ⇔ (iii) (`ProjectingCone`); (i bis) ⇒ (ii) (`GradedCohomology`) | (ii) ⇒ (i bis): only `i = 0` is missing, see 1.3 |
| 1.5, 1.6 | open | any base, L |
| 2.1, 2.2 | over a field, in the form `lim Hⁱ(X_m, F_m)` | any base, L; formal scheme cohomology, L |
| 2.4, 3.1, 3.4, 4.9 | over a field | any base, M–L |
| 3.2, 3.3 | open | L |
| 3.7 | proved (`CompleteIntersectionPicard`); the complete intersection is cut out one hypersurface at a time | |
| 4.1, 4.3, 4.4 | `J` principal, or 4.5 | M–L |
| 4.2 | depth bounds | the sequences, S |
| 4.10 | open | Picard functors, L |
| 5.2, 5.4, 5.5 | open | M |
| 5.3 | open | S–M |
| 5.7, 5.8 | open | M |
| 5.9, 5.10 | open | L |
| 5.11 3) | proved (`UniversalFiniteness`) | |

## XIII

| Item | State | Open part, size |
|---|---|---|
| 1.1 | `J = 𝔪`; false in general (Hartshorne) | the counterexample, M |
| 1.2 | open; false in general (Hartshorne) | statement, S |
| 1.3 | open | (i) statement, S |
| 1.4, 3.2, 3.3, 3.4 | problems without a precise statement | |
| Auslander's remark (`Extⁱ(K, M) = 0`) | proved (`AuslanderVanishing`) | his theorem on limits, M |
| 2.1 | `a_{k-m}` (`ComponentDimension`) and `b_{k-m}` | `a_k`, `b_k` against the Stacks form, M |
| 2.2, 2.3 | open | L |
| 2.4 | statement | L |
| 2.5, 2.6, 3.1 (i) | statements (`Conjectures`); 2.5 in dimension 1 | 2.5, 2.6: L; 3.1: XL |
| 3.1 (ii) | open | statement, S |
| 3.5 | open problem | statement, S |
| 3.6–3.8, 4–6 | open | topology of complex analytic spaces, XL |

## XIV

| Item | State | Open part, size |
|---|---|---|
| 1.1 | 1° and 2° proved (`EtaleDepthPointwise`, `EtaleDepthGroups`, `EtaleDepthGroupsPointwise`); 3° (i) ⇔ (ii) (`EtaleDepthComplexes`, `EtaleDepthConverse`) | 3° (iii), M; 2° with the sheaf `R¹i_*` itself, S |
| 1.2 | sets, groups, complexes, homotopical depth | the depth `prof_Y^L(X)`, S |
| 1.3 | sets, complexes; groups for retrocompact open sets (`ConstantSheafDepth`) | groups, any open sets, S |
| 1.4 | first part (torsors) proved (`EtaleDepthGroups`) | second part (étale coverings), M |
| 1.6 | b) (`ConstantSheafDepth`); e), g) (`EtaleDepthComplexes`) | c), S; d), M |
| 1.7 | sets, groups; complexes by another definition, see `EtaleDepthComplexesPointwise`. SGA prints `> n`, read `≥ n` | complexes: compare the two definitions, M |
| 1.5 | proved (`EtaleDepthLowestDegree`), as a bijection of sets; `H^n_Y(X, K)` is written with the cone of `K → Rι_* ι^* K` | that the bijection is additive, S |
| 1.8 | sets and groups proved; complexes for `X` locally noetherian, with the depth at a point as in 1.7 | complexes, any `X`, M |
| 1.10 | open | smooth over a field: SGA 4 XVI 3.7, M; excellent, XL |
| 1.11 | proved for locally constant finite groups: regular (`HomotopicalDepth`), complete intersections (`CompleteIntersectionPurity`) | |
| 1.12 | proved for `n = 1, 2`, constant sheaves of sets (`CoherentDepth`) | the example with `ℤ/2`, M |
| 1.13–1.15 | open | M–L |
| 1.16 | open | XL |
| 1.18 | 1° for `f` flat (`EtaleDepthFlat`) | 1°, `f` not flat, M; 2°, L |
| 1.19 | proved if `f` is flat and locally 0-acyclic, with (b) read as depth `≥ 2` of the fibre (`ConstantSheafDepth`) | locally 0-acyclic from separable fibres (SGA 4 XV 4.1, as a statement on Milnor fibres), M; (b) from unibranch, M |
| 1.20 | finite étale form, normal base | after 1.18 2° |
| 2.1–2.3 | open | 2.1, 2.2, M; 2.3, XL |
| 3.1 | open (Artin's affine theorem over a field is in SGA 4 XIV) | XL |
| 3.2, 3.3 | open | M |
| 3.4 | Stacks 02LF | S |
| 3.5–3.7 | open | XL |
| 4.1 | open | M |
| 4.2–4.9 | open | XL |
| 5.2 | proved (`GeometricDepth`), for any two presentations, without completions | |
| 5.3 | proved (`GeometricDepthFlat`), for every noetherian local ring | |
| 5.4 | proved (`GeometricDepthFlat`), with the case of equality | |
| 5.5 | proved (`GeometricDepthFlat`); the residue field extension need not be separable | |
| 5.6, 5.7 | open | XL |
| 6 | questions | |

## Statements that need a correction

- **II.9, (b) ⇒ (a) in one degree.** False for `i = 2`, even for one element `f`: then (b) always holds, because
  `H²((f), M) = 0`. Take `A = ℤ ⊕ ℚ/ℤ` (`ℚ/ℤ` an ideal of square zero), `f = 2` and `M = {a : 2a = 0}`. Then
  `lim Ext²(A/(fⁿ), M) ≠ 0`. SGA's proof uses (b) in all the degrees `1, …, i`.
- **VII.1.5, 2.2, 2.3**: see `notes/log/2026-12-03-sga2-i7-supported-ext-vii.md`.
- **VIII.1.4**: uniqueness of `Cu` fails if `CY` is not bounded on the left, and the definition 1.3 does
  not ask for this. Over the dual numbers `A` the complex `⋯ → A → A → ⋯` with the maps `ε` is a
  resolution of `0` whose identity is not homotopic to `0`.
- **XI.3.14, XI.3.17 e), XII.4.1**: slips, see the logs of 2026-12-02.
- **XIII.1.1, 1.2**: false in general (Hartshorne).
- **XIII.2.5 and Auslander's remark**: `A` must not be a field.

## Hints

- **XII.1.3, (i) ⇔ (iii) for any projective `X`.** Embed `X` in `ℙʳ_k` with a power of the ample module. Still
  needed: `Hⁱ` of a direct image by a closed immersion, the projection formula, and that `Hⁱ_𝔪` does not change
  under a surjection of local rings. The case of `ℙʳ_k` is in `CohomologyVanishing`.
- **XII.1.3 (i bis), degree `0`.** Everything else is in `GradedCohomology`. What is missing is Serre's theorem
  that `⨁ H⁰(X, F(m))` (`m ≥ 0`) is of finite type over `⨁ Γ(X, L^{⊗ n})`. Stacks has it
  (`ProperAmpleCohomology.moduleFinite_twistModule`), but for another model of this ring and module
  (`powSections`, `twistModule`); the two models have to be compared. To use Stacks' ring
  `sectionRing`, copy the `attribute [local …]` lines of that file: without them Lean does not find its ring structure.
- **XIV.1.18 1°, `f` not flat.** `SectionsOverLocalBase` uses flatness only to lift generizations, and to
  apply Stacks 0A3H over the punctured base.
- **XIV.1.18 2°.** `GroupLocalModel` and `H1IsTrivial` (`EtaleDepthGroupsPointwise`) are the right form of
  the conclusion; what is missing is the exact sequence for `R¹(j ∘ i)_*` of sheaves of groups.
- **SGA 2 XIII and XIV may import SGA 4** (`lean/SGA/SGA1/CONVENTIONS.md`).
