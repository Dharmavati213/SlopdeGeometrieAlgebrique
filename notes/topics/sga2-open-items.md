---
updated: 2026-12-04
---

# SGA 2: what is proved and what is open

"Proved" means: a Lean file builds and uses only the three standard axioms. Only statements that are
missing, partly proved, or proved with a stronger hypothesis than SGA's are listed. Everything else in
I–XIII is proved; see `docs/formalization.md`. Sizes are guesses in lines of Lean: S < 300, M < 1000,
L < 4000, XL more. The reasons and the architecture are in `sga2-plan.md`.

Checked against `translation/SGA2` statement by statement on 2026-12-03 (sga2-next1). On 2026-12-04 (sga2-next11) the list of all
numbers in the translation was compared again with this file, with `docs/formalization.md` and with the Lean comments. Numbers
that are only definitions or history are not listed. On the same day (sga2-next13) the text of I–VI was compared with the Lean
statements themselves, remarks and steps of proofs included. The rows found in this way are marked by their small sizes.

## I (cohomology with support)

| Item | State | Open part, size |
|---|---|---|
| 1.1 | proved (`SupportedInverseImage`): the subsheaf exists and is unique; it is the functor `i^!` of 1.3 (`SupportedInverseImageFunctor`) | |
| (1), and after 2.1 | proved (`FamilyOfSupports`): `Γ_Φ`, its derived functors, and `Γ_Φ = Γ_Z` for the closed subsets of `Z` | |
| 1.2 | proved (`ClosedSupportSubsheaf`), for any subspace; it is the functor `i_!` of 1.3 (`LowerShriekSubsheaf`) | |
| (14) | proved, with (5) (`NestedSupportedSections`) | |
| 1.5 | proved (`InternalHomAdjunction`) | |
| 1.7 | for modules and locally closed `Z`: 1.3, 1.4 and the first formula of 1.6 (`ModuleSupportAdjunction`); the bijection of 1.3 with `𝒪_X` is natural and additive (`moduleShriekUnitHomEquiv_naturality`, `_add`, loop-44) | 1.1, 1.2, (13), 1.5 and the second formula of 1.6 for modules, M |
| 2.2 | proved for any `V` (`LocallyClosedExcision`) | |
| 2.2, (20), (21), (21 bis), 2.5 | proved with the connecting maps (`CohomologicalFunctors`) | |
| 2.4 | proved (`LocallyClosedSupportedSheaves`, `LocallyClosedExcision`) | |
| 2.8, (25) | the sequence is the sequence of `Ext` groups | that it is the one of an injective resolution, in all degrees, M |
| 2.9 | proved, natural in `F` (`RelativeCohomologyNaturality`) | |
| 2.6 | spectral sequence, all pages | comparison with the Leray sequence of `Z → X`, L |
| 2.8, 2.10 | both sequences are exact | the second is the sheafification of the first, M |
| (30)–(32), after 2.14 | open | orientation sheaf and Gysin map, XL |

## II, III, IV

| Item | State | Open part, size |
|---|---|---|
| II.1, II.3 | proved (`RetrocompactDifference`, `LocallyClosedQuasicoherent`); `Z = U ∖ V` with the open `U` as its neighbourhood; the sheaf is derived on modules | that it is the sheaf `ℋ_Z` of Exposé I, for `Z` locally closed and all degrees (`Z` closed: `LocalCohomologyForget`), M |
| II.4 (4.2), (4.3) | proved for any ring, natural in `F` (`AffineRelativeSequenceAnyRing`); `F = M~` | |
| II.5, (*), (**) | open: `Ext(f_*f⁻¹𝒪_X, F) ≅ H_Y(F)`, as `∂`-functors | M |
| II.4 (4.1) | proved for any ring as an isomorphism of functors on `D(A)` (`DerivedLocalCohomology`); `ℋ_Y` is derived on modules | the same with `ℋ_Y` derived on abelian sheaves, as in Exposé I, M |
| II.5 | noetherian ring; any ring, as an isomorphism of functors on `D(A)`, with the complex `A → ∏ A_{f_i} → ⋯` in place of the limit of the Koszul complexes (`DerivedLocalCohomology`) | that the limit of the Koszul complexes is this complex, M |
| II.6 a) | proved with SGA's map `φ` on sheaves, for any locally noetherian scheme (`ExposeVI/LocalCohomologyColimit`). The map is the derived map of `ℋom(𝒪_X/Jⁿ, -) → Γ_Y`; it is not compared with the map through `f_*f⁻¹𝒪_X` | |
| II.6 b), II.7 | II.6 b) is proved with the map `φ`, for any noetherian scheme (`ExposeVI/GlobalSupportedExtIso`); the argument of II.7 is in `ExposeVI/GlobalSupportedExtColimit`. `Hⁱ_Y(X, F)` is derived on modules | |
| II.9 | (b) ⇔ (c) in one degree; (a) ⇔ (b) for all degrees together; (b) in the degrees `1, …, i` gives (a) in degree `i`. In one degree, (b) ⇒ (a) is true for `i = 1` and false for `i = 2` (`SingleDegreeCounterexample`) | |
| II.10 | proved (`NoetherianSpectrumFlasque`) | |
| III.3.7 | proved, with the remark on Cohen–Macaulay schemes (`ExposeVII/LocalEquationsVanishing`) | |
| III.3.10 | proved: the depth is 1 (`UnionOfSubspaces`); not a complete intersection, even as a set (`SetTheoreticIntersection`, for two closed sets that meet in one point). Put together for the example, for the embedding in `k^{p+q}`, `p, q ≥ 2` (`not_exists_setTheoreticCompleteIntersection_linearUnion`, `LinearUnionCompleteIntersection`, sga2-next23) | SGA's two other remarks are proved: the origin disconnects `X`, and the pieces have dimensions `#sᶜ`, `#s` (`not_isPreconnected_linearUnion_diff_origin`, `ringKrullDim_linearUnion_pieces`, `LinearUnionDisconnected`, loop-44); SGA's "for no embedding in a regular scheme", only the standard one is done, M |
| III.3.12 | proved (`ExposeVII/TopDegreeVanishing`); `Y` given locally by `m` equations, any quasi-coherent `F`: proved (`ExposeVII/LocalEquationsVanishing`); `X` and `Y` nonsingular, any quasi-coherent `F`: proved on the scheme (`ExposeVII/RegularSubschemeVanishing`, sga2-next19; only the local rings of `X` at points of `Y` must be regular) | the remark "if the vanishing holds for `𝒪_X`, then for quasi-coherent `F`", M. Stacks proves it for its own model of local cohomology (`Stacks.LocalCohomology.isZero_homology_localCohomology_of_isZero_homology_self`, Tag 0DX7), but the repo's `torsionCohomology` is not compared with that model (this needs Stacks 0955, which Stacks does not have). Other way: show directly that `Hⁱ_I` commutes with direct sums |
| III.3.13 | if `X - Y` is affine (any noetherian affine `X`), then `ℋⁱ_Y(𝒪_X) = 0` for `i ≥ 2` (`ExposeIII/AffineComplementVanishing`, sga2-next19); a curve cut out by one equation (`III_3_13_principal`); a noetherian domain that is not a UFD has a height-one prime that is not principal (`III_3_13_exists_non_principal`) | that the complement of a curve in a normal local surface is affine, M–L. Check first whether this needs `A` excellent: by Hartshorne–Lichtenbaum, `X - V(𝔭)` is affine exactly when `dim Â/(𝔭Â + P) > 0` for every prime `P` of `Â` with `dim Â/P = 2`. A curve that is not cut out by one equation even as a set, XL |
| end of III.3 | proved: `H¹_𝔪(A) ≅ K/A` for a discrete valuation ring, not of finite type (`DiscreteValuationLocalCohomology`); `Hⁿ_𝔪(A)` is not of finite type for every noetherian local ring with `n = dim A > 0` (`ExposeV/TopLocalCohomologyNotFinite`, sga2-next18) | |
| IV.1, 1.3 | proved; after 1.1 the inverse functor is `T ↦ T(A)` (`InverseByEvaluation`) | |
| IV.4.3, proof | proved: the module form; the functor form, `T ∘ R` is dualizing (IV.3.1 (ii) and (i)) for `T` dualizing, through the injective representation of `T` (`supportedFunctor_exact_residue_restrictScalars`, `supportedFunctor_duality_restrictScalars`, `RestrictScalarsDualizingFunctor`, loop-44) | |
| IV, before 4.7 | injective envelopes of modules | in an abelian category, M |
| IV.5.5 | power series rings; maps `M → A'` are the linear forms on `M` that are continuous on submodules of finite type, for any module `M` (`ContinuousDualHom`, sga2-next18, for any algebra `A` over a field and any ideal) | complete regular rings, differentials, L |

## VI, VII

| Item | State | Open part, size |
|---|---|---|
| V.1.2 | proved (`CyclesAndBoundaries`) | |
| V.3.1, 3.2, proofs | proved: (16)–(18) (`SupportObjectPullback`); `Hⁱ(M) = Hⁱ(M̂)` (`LocalCohomologyCompletion`), see the correction below | |
| VI.1.2–1.4 | isomorphisms in each degree; 1.3 and `θ` in 1.4 with the connecting maps (`CohomologicalFunctorsExt`); 1.4.1 natural in `F` and `G`, 1.4.3 natural in `F`, for any locally closed `Z` (`SupportHomNaturality`, sga2-next19) | in 1.2 the restriction maps of the presheaf, S–M (the restriction maps of `Ext_{Z∩U}(U; F|U, G|U)` must first be defined, as derived maps, and then compared with those of `moduleLocallySupportedExtPresheafFunctor`); 1.4.3: the middle term `ℋom(𝒪_{X,Z}, G) ≅ Γ_Z(G)` as sheaves, S |
| VI.1.6, 1.9 | proved; natural in `G` only for some of the sequences | natural in `F` and `G`, S–M |
| VI.1.7 | proved. `TensorSupportObjectSequence`: a sequence with these terms is exact; `TensorSupportMaps`: its maps are those of (1.7.1) tensored with `F`. The old file `SheafTensorFunctor` does not compile and is not needed | |
| VI.2.3 a) | proved with SGA's map `φ`, for any locally noetherian scheme (`SupportedExtColimitGlobal`). The map is natural in `G`, because it is a derived map of functors | |
| VI.2.3 b) | proved with the map `φ`, for any noetherian scheme (`GlobalSupportedExtIso`) | |
| VII.1.1 | false as printed, see below. Proved after correction: on affine schemes (`SingleDegreeHom`); on any scheme when all lower degrees vanish (from 1.2) | any scheme, one degree only. The global map is the edge map of `G ↦ ℋom(F, Γ_Y G)` (`Foundations/Cohomology/LeftExactHomologyEdgeNaturality`). Missing: the edge map can be computed with other resolutions; the hypothesis passes to open sets (coherent sheaves extend), M–L |
| VII.1.3 | proved for `P` of finite presentation, any scheme (`HomDetectionFinitePresentation`) | |
| VII.1.5 | proved for any exact contravariant `∂`-functor `T` with quasi-coherent values (`CoherenceDeltaFunctor`); SGA does not ask for quasi-coherent values, but its proof uses them | |
| VII.2.2, 2.3 | proved after correction; false as printed, see the log of 2026-12-03 | |

## VIII, IX, X

| Item | State | Open part, size |
|---|---|---|
| VIII.1.1, 1.2 | proved: 1.2 (`BidualityResolution`), 1.1 (`BidualityLocalCohomology`) | |
| VIII.1.3, 1.4 | proved (`InjectiveResolutions`). In 1.4 the target resolution must be bounded on the left; the counterexample is in `DualNumberCounterexample` | |
| IX.1.1–1.3 | proved with the maps `φ`, `φ'`. Over any locally noetherian base (`ComparisonAnyBase`, sga2-next17): 1.1 (0) as coherence of `Rⁿf_*F` and `Rⁿ⁻¹f_*F`; 1.1 (1)–(3) on each affine open; 1.2. The hypothesis "`ℋⁱ` of finite type" is stated on each affine open (the sheaf `ℋⁱ` is not built). 1.3 has an affine base in SGA | (1)–(3) as statements on sheaves, M; the maps `ψ`, `ρ` (cohomology of a formal scheme), L |
| IX.1.4 | proved with the maps `φ'` | the maps `ψ`, `ρ'`; that `ψ_n` is an isomorphism, L |
| IX.2.1 | IX.2.3 only | in general, L |
| IX.2.2 | for `T ⊆ V(t)` | two formal completions, M |
| X.2.3, 2.4 | étale coverings | the finite flat coverings `P_U`: 2.4 and (i), M; (ii), L (the Stacks lemmas are private) |
| X.2.3–2.6, 3.10 | noetherian `X`; X.2.3 (i) for `L_U` also for locally noetherian `X` (`LefLocallyNoetherian`, sga2-next17) | the rest for locally noetherian `X`, L: [Stacks, Tags 0EL8, 0EK1] are stated for noetherian schemes, and the lemmas in their proofs are private |
| X.3.3 "⇐" | noetherian `X` | locally noetherian, M |

## XI

| Item | State | Open part, size |
|---|---|---|
| 2.1, 2.2, 3.12, 3.18 | noetherian `X`. The parts with `Lef` (2.1: `𝐏(U) → 𝐏(X̂)` fully faithful, `Pic(U) → Pic(X̂)` injective; 2.2: `Pic(U) → Pic(Y_n)` injective) also for locally noetherian `X` (`FormalPicardLocallyNoetherian`, sga2-next17) | the parts with `Leff`, 3.12, 3.18 for locally noetherian `X`: they use [Stacks, Tag 0EK1], L |
| 3.6 | proved (`ParafactorialFlatDescent`) | |
| 3.7.1, 3.8 | integral `X` | normal, not connected: Stacks defines `Cl(X)` only for integral `X`, so one needs `Cl` of a finite disjoint union first; then `Pic` and `Cl` of a disjoint union are products, M |
| 3.15 | proved on schemes, constant rank (`FreeResolutionDeterminant`) | any ringed space, S–M |

## XII

| Item | State | Open part, size |
|---|---|---|
| 1.1 | proved (`ProjectiveDuality`), for `F` quasi-coherent | |
| 1.2 | proved (`SheafExtDuality`), also for proper `X` with an ample module and dualizing complex `M[d]`; the first isomorphism of (6) is in `CohomologyVanishingAllDegrees`, as one of groups | |
| 1.3 | on `ℙʳ_k`: (i) ⇔ (ii) ⇔ (ii bis) (`SheafExtDuality`), ⇔ (iii) (`CohomologyVanishing`), ⇔ (iv) (`ProjectingCone`); (i) ⇔ (iii) ⇔ (iv) for every `i` (`CohomologyVanishingAllDegrees`); (i) ⇔ (i bis) for `i ≥ 1`, any proper `X` with an ample module (`GradedCohomology`); (i) ⇔ (iii) for any proper `X` with an ample module (`CohomologyVanishingProjective`) | (i) ⇔ (i bis) for every `i` is in `TotalGradedDirectImages`, over any noetherian ring, with another model of the graded module; the two models are not compared, M |
| 1.4 | (i) ⇔ (ii) (`DepthVanishingIff`); (ii) ⇔ (iii) (`ProjectingCone`); (i bis) ⇒ (ii) (`GradedCohomology`); (i) ⇔ (i bis) follows from 1.3 (`TotalGradedDirectImages`) | |
| 1.5, 1.6 | proved over any noetherian base, if the depth of `F_s` is `> n` on all fibres: `Rⁱf_*(F(-m)) = 0` for `i ≤ n` (`RelativeVanishingNoetherian`); `⨁ Rⁱf_*(F(m))` is of finite type, over an affine base (`GradedDirectImages`) | one integer `i` and one fibre (the condition is open in `s`), L |
| 2.1–2.3 | proved over an affine base, in the form `lim Hⁱ(X_m, F_m)` (`RelativeComparison`) | cohomology of formal schemes, L |
| 2.4, 2.5 | proved over an affine base (`RelativeLefschetz`) | 2.4 over any base (maps can be glued), M |
| 2.6 | the hypotheses on one local ring (`Comparison`) | they are stable under change of base, M (loop-44: the hypotheses of §2 must first be packaged as one predicate) |
| 3.1, 3.4 | proved over a field and over an affine noetherian base (`RelativeExistence`, `RelativeEffectiveLefschetz`) | any base: 3.1 over a noetherian base with an ample module, M; 3.4, see the hint, L |
| 3.5, 3.6 | proved (SGA takes a field) | |
| 4.8 | proved (`FlatPurityAscent`; `RelativeEffectiveLefschetz` for parafactorial rings) | |
| 4.9 | a), b) over an affine base (`RelativeEffectiveLefschetz`), with the last sentence of b) (`LayerVanishingRelative`). b) is false over some bases that are not affine, see below | a) over any base, M; b) over any base with the extra condition `i = 0`, M |
| 3.2, 3.3 | proved over an affine base (`FormalSections`). SGA uses them to prove 3.1; here 3.2 (ii) and 3.3 follow from 3.1 | any base, S–M |
| 3.7 | proved (`CompleteIntersectionPicard`); the complete intersection is cut out one hypersurface at a time | |
| 4.1, 4.3, 4.4 | `J` principal, or 4.5 | M–L |
| 4.2 | proved for a local ring (`NormalFlatnessRegularSequences`); SGA reduces to this case | |
| 4.10 | open | Picard functors, L |
| 5.2 | proved over an affine base (`GradedDirectImages`) and over any locally noetherian base (`GradedDirectImagesNoetherian`), over `⨁ f_*(L^k)` in place of `𝒮` | |
| 5.4 | proved over any noetherian base (`AsymptoticDirectImages`) | |
| 5.5 | proved over any noetherian base (`GradedSectionsNoetherian`) | |
| 5.3 | proved over any locally noetherian base: a) (`GradedDirectImagesNoetherian`), b) (`GradedSectionsNoetherian`). In b) read `f_*`, not `Rⁱf_*`: for `i > 0` it is false | |
| 5.7 | proved for `F` flat over `S`, with `S'` affine (`UniversalGraded`); false if `F` is not flat, see below | |
| 5.8 | proved: (i) (`UniversalCoherence`); (ii), (iii) and the last part for `S'` affine (`UniversalRees`) | in the last part, the cohomology of the completion, L |
| 5.9 | proved for `F = 𝒪_U` and `G'` locally free, without the condition on regular schemes (`UniversalLocallyFree`) | `F` coherent (the same proof with `ℋom(G', F')`), M; the statement on `𝒢'`, L |
| 5.10 | (i) (`UniversalLocallyFree`) | (ii), L: IX.2.1 is missing |
| 5.6 | open | the criterion over a field, if `Y` is finite, M |
| 5.11 2) | proved: over a field, and the example over a discrete valuation ring (`UniversalCoherenceField`) | |
| 5.11 3) | proved (`UniversalFiniteness`) | |

## XIII

| Item | State | Open part, size |
|---|---|---|
| 1.1 | proved for `J = 𝔪`; false in general, with a proof (`CofinitenessCounterexample`) | |
| 1.2 | (i) is true (`AffineDuality`): `RΓ_J` is fully faithful on complexes of free modules of finite type. (ii) is false (Hartshorne); not in Lean, because the ring of our counterexample to 1.1 is regular but not complete | (ii), L (size corrected by sga2-next17): move the counterexample to `A' = k[x, y][[u, v]]`, which is `J`-adically complete. This needs three things: `A'` is regular (neither mathlib nor Stacks has this for power series in several variables); `H²_J` and `Hom(A/J, -)` commute with the flat map `A → A'`; and a new proof that `Hom(A'/J, H²_J(M'))` is not of finite type (the linear forms of `CofinitenessCounterexample` are defined on polynomials only). `Hom_J(L, C(A)) = RΓ_J(Hom(L, A))`, S–M |
| 1.3 | (i): statement (`LocalProblems`) | (i), XL; the example in (ii), L |
| 1.4, 3.2, 3.3, 3.4 | problems without a precise statement | |
| Auslander's remark (`Extⁱ(K, M) = 0`) | proved (`AuslanderVanishing`) | his theorem on limits, M |
| 2.1 | `a_{k-m}` (`ComponentDimension`) and `b_{k-m}` | `a_k`, `b_k` against the Stacks form, M |
| 2.2, 2.3 | open | L |
| 2.4 | proved (`NormalSection`) | |
| 2.5, 2.6, 3.1 (i) | statements (`Conjectures`); 2.5 in dimension 1 | 2.5, 2.6: L; 3.1: XL |
| 3.1 (ii) | statement (`LocalProblems`) | XL |
| 3.5 | open problem; statement (`LocalProblems`) | |
| 4.1–4.3, 6.1, 6.2, conjectures A–D, D′ | open; A is false (note in the translation) | topology of complex analytic spaces: the definitions, M; the theorems, XL |
| 5 | problems on local Picard groups, without a precise statement | |

## XIV

| Item | State | Open part, size |
|---|---|---|
| 1.1 | 1° and 2° proved (`EtaleDepthPointwise`, `EtaleDepthGroups`, `EtaleDepthGroupsPointwise`); 3° (i) ⇔ (ii) (`EtaleDepthComplexes`, `EtaleDepthConverse`); 3° (i) ⇔ (iii) (`StrictLocalizationDepthGeneral`, without torsion); 3° (i) ⇔ (ii bis) (`EtaleDepthBijective`); 2° with the sheaf `R¹i_*` (`EtaleDepthGroupsR1`) | |
| 1.2 | all definitions; `prof_Y^L(X) ≥ n` is in `EtaleDepthOfScheme` | |
| 1.3 | proved: sets, complexes, groups (`EtaleDepthGroupsOfLe`) | |
| 1.4 | proved (`EtaleDepthGroups`; `EtaleCoveringsDepth` for étale coverings). "`prof hop ≥ 3` ⇒ equivalence" is proved for retrocompact `U`; it is false for other `U`, see below | the counterexample in Lean, M |
| 1.6 | proved: b) (`ConstantSheafDepth`); c) (`EtaleDepthColimits`); e), g) (`EtaleDepthComplexes`); d) for retrocompact `U` (`EtaleCoveringsDepth`) | |
| 1.7 | sets, groups; complexes: SGA's definition on the strict localization, any `X` (`EtaleDepthPoints`); it agrees with the one of `EtaleDepthComplexesPointwise` for `X` locally noetherian. SGA prints `> n`, read `≥ n` | |
| 1.5 | proved (`EtaleDepthLowestDegree`, `EtaleDepthLowestDegreeAdditive`); `H^n_Y(X, K)` is written with the cone of `K → Rι_* ι^* K` | |
| 1.8 | proved: sets and groups; complexes on any scheme (`EtaleDepthPoints`) | |
| 1.10 | smooth over any field: proved (`SemiPurity` for `≥`, `SemiPurityEquality` for the equality); over any base, along a smooth closed subscheme: `≥` (`RelativeSemiPurity`) | excellent, XL |
| 1.11 | proved for locally constant finite groups: regular (`HomotopicalDepth`), complete intersections (`CompleteIntersectionPurity`) | |
| 1.12 | proved for `n = 1, 2`, constant sheaves of sets (`CoherentDepth`) | the example with `ℤ/2`, M |
| 1.13–1.15 | for `f` smooth and `S` locally noetherian, any closed `Y`: 1.13.1 (`DepthSmoothBaseChange`); 1.14 (`RelativeDepthSum`); 1.13 for complexes of `L`-torsion (`RelativeDepthTorsion`) | `f` locally `n`-acyclic (needs SGA 4 XV 1.10, 1.16 in degrees `≥ 2`), L; 1.15, 1.17, M |
| 1.16 | open | XL |
| 1.18 | 1° for `f` flat (`EtaleDepthFlat`) | 1°, `f` not flat, M; 2°, L |
| 1.19 | proved if `f` is flat and locally 0-acyclic, with (b) read as depth `≥ 2` of the fibre (`ConstantSheafDepth`) | locally 0-acyclic from separable fibres (SGA 4 XV 4.1, as a statement on Milnor fibres), M; (b) from unibranch, M |
| 1.20 | proved for `f` smooth and `S` normal, with the conditions a) and b) (`SmoothPurity`) | `f` regular, S normal, S–M; `S` not normal, and c), after 1.18 2° |
| 1.6 a), 1.9 | open | a): depth on any site, M; 1.9 ("doubtless valid"): any topos locally of finite type, L |
| 2.1 | 2.1.1 proved (`DimensionFunction`); SGA prints "an inequality if and only if", read "equality" | |
| 2.2 | 2.2.1 is false as printed, see below; proved with the missing condition (`DimensionFunctionBaseChange`) | |
| 2.3 | open | 2.3.1–2.3.3: dualizing complexes, XL |
| 3.1 | statement only (`AffineLefschetzStatement`, sga2-next19): SGA 4 XIX 6.1 bis needs resolution of singularities. Over a field it is proved (SGA 4 XIV 3.1, 3.2) | over a strictly local base, XL (resolution). Plan for §§3–4: `notes/log/2026-12-04-sga2-next19-*.md` |
| 3.2, 3.3 | 3.2 proved for every `n ≥ 0`, with "constructible" read as "isomorphic, on some finite separable `K'`, to the constant sheaf of a nonzero finite group" (`exists_nontrivial_sheafH_of_iso_constantSheaf`, `TopDegreeConstructible`, sga2-next21). `ℓ ≠ char K` is not needed. Tools: the trace `π_*π^*G → G` of a finite étale surjective `π` is onto, so `cd_ℓ K' = cd_ℓ K` for `K'/K` finite separable when `cd_ℓ K` is finite (`Foundations/Etale/FiniteEtaleTraceSurjective`); the constant case (`TopDegreeNonvanishing`, sga2-next20) ; 3.3 over a separably closed field `k` (`exists_nontrivial_sheafH_of_isSepClosed`, `TopDegreeSepClosed`, sga4-42): 3.2 with `cd_ℓ K = tr.deg(K/k)`, which is SGA 4 X 2.1's equality (`etaleCohomologicalDimensionAt_eq_add_trdeg`, SGA 4 X `RationalFunctionDimension`) | 3.3 over any `k`: pass to a separable closure (EGA IV 4.5.11, and a limit over the finite extensions of `k`), M |
| 3.4 | proved (`ResidueFieldExtension`) | |
| 3.5–3.7 | 3.7 (ii) ⇒ (i) for complexes, from `AffineLefschetzStatement`: bounded below, with torsion cohomology sheaves, in the derived category of abelian sheaves (`subsingleton_etaleDerivedCohomology_of_pointDelta_le`, `AffineLefschetzComplexes`, sga2-next20; one sheaf: `subsingleton_sheafH_of_pointDelta_le`, sga2-next19) | 3.5, 3.6 and 3.7 (i) ⇒ (ii), XL: they need 3.3 for constructible sheaves, and SGA 4 XIX 4.1, 4.2, 5.1, which use resolution |
| 4.0, 4.1 | (i) ⇔ (ii) proved (`hasEtaleDepthComplex_derivedLowerShriek_iff`, `ProperSupportDepth`, sga2-next22): `R_!` through a compactification (Stacks' `derivedLowerShriek`), complexes of `Λ`-modules for any ring `Λ`, depth of the underlying abelian complexes. Tools: `ℋ^i_T` as a functor, `H^i` of `RΓ_T`, the right adjoint of the inclusion of the complexes killed by `ι^*` (`supportedCohomologySheaf`, `SupportedCohomologySheaves`; abstract part `Foundations/Triangulated/KilledObjects`); the triangle of SGA 4 XVII 5.1.16 with its two maps named (`exists_distTriang_derivedLowerShriek_openClosed_maps`, `Foundations/Etale/LowerShriekOpenClosedMaps`). 4.0: the definition `properSupportedCohomology`. (i) ⇔ (iii) proved (`hasEtaleDepthComplex_derivedLowerShriek_iff_etale`, `ProperSupportDepthEtale`, sga2-next23), same differences; `S'` runs over all étale `S'`, with `X' = X ×_S S'` and `Y' = Y ×_X X'`. Tools: base change of `R_!` along an étale map on all of `D⁺`, no torsion (`derivedLowerShriekEtaleBaseChangeIso`, `Foundations/Etale/LowerShriekEtaleBaseChange`); the form `(**)` of depth, `H^i_{T'}(S', K) = 0` for all étale `S'` and `i < n` (`hasEtaleDepthComplex_iff_forall_subsingleton`, `SupportedCohomologyGroups`). 4.0 for `g` proper proved: `H^i_{Z!}(X/S, G) ≅ H^i_Z(X, G)` (`properSupportedCohomologyEquivOfProper`, `ProperSupportDirectImage`, sga2-next23), with `R_!g` through the trivial compactification; tool `Rg_* RΓ_Z ≅ RΓ_T Rg_*` for any `g` (`nonempty_iso_directImage_supportedDerived`) | |
| 4.2–4.9 | 4.9.1 proved (`ConstructibleClosedPoints`). 4.2, (ii) ⇒ (i), proved over a complete strictly local base with `T = {t}` (part 2° of SGA's proof), from `AffineLefschetzStatement` (3.1) and `EtaleLocalDualityStatement` (SGA 5 I 3.4.3, 1.12, 4.5.3, stated in the two forms SGA uses: 4.2.2, and `prof_t(R_!f₁F) ≥ k` iff `Hⁱ(U₁, D F) = 0` for `i > -k`) (`hasEtaleDepthComplex_derivedLowerShriek_of_pointDelta`, `LocalDualityStatement`, sga2-next24). In 4.2, `U₁` runs over the affine schemes étale over `U`. 4.3 over the same base, in SGA's form (`hasEtaleDepthComplex_derivedLowerShriek_of_affine_cover`, `LocalDualityAffineCover`, sga2-next25; the Mayer–Vietoris step on the `c + 1` affine opens is in `AffineCoverLefschetz`). 4.4 over the same base (`bijective_closedRestrictionMap_of_affine_cover`, `LefschetzRestrictionAffineCover`, sga2-next25), from 4.3 and 4.1 (i) ⇒ (iii) at `S' = S` (`bijective_closedRestrictionMap_of_hasEtaleDepthComplex`). In 4.2–4.4, `F` (in 4.4, `F|_U`) is also bounded above | 4.2–4.4 over any excellent `S` and closed `T`: the reduction 4.2.1 (needs base change of `R_!` to the completion of a strict localization, XIV.1.16, XIV.2.2.1 with excellence), L. 4.2 (i) ⇒ (ii): needs 3.6 or 3.7 (i) ⇒ (ii) for `D F`, XL. 4.6 over a separably closed field `k` of characteristic 0 is 4.4 with `A = k`: missing are the facts that `k` is excellent, strictly henselian and complete, and `H^i_T = H^i` for `T = S`, S–M; over any field (of characteristic 0 by 4.2.0) one also needs the passage to the separable closure, M; the first part (`X` proper) also needs 4.0 for `g` proper (done). 4.5: from 4.3 (SGA cites 4.2, but with `c` it is 4.3) and the triangle over `S' = S - {t}`, M–L. 4.8 applies 4.4–4.6. 4.7 needs more of SGA 5 than `EtaleLocalDualityStatement` holds (I 4.3.2 for `D G`; I 1.12 as `R_!f(D G) ≅ D(Rf_* G)`); and its (ii) is for constructible `G`, while the statement only says `ℋ^q(D F)` is torsion, M once the statement is extended. 4.9 uses `D F'` again. Without the `…Statement` hypotheses all of this is XL: duality (SGA 5 I) and resolution (4.2.0, EGA IV 7.9.5) |
| 5.2 | proved (`GeometricDepth`), for any two presentations, without completions | |
| 5.3 | proved (`GeometricDepthFlat`), for every noetherian local ring | |
| 5.4 | proved (`GeometricDepthFlat`), with the case of equality | |
| 5.5 | proved (`GeometricDepthFlat`); the residue field extension need not be separable | |
| 5.6, 5.7 | open | XL |
| 6 | questions | |

## Statements that need a correction

- **III.2.6**: false if the depth is infinite (no maximal sequence exists). Lean: `no_maximalRegularSequence_top`. Checked again
  (sga2-next15): the section only assumes `A` noetherian and `M` of finite type, so `I = A` is allowed.
- **IV.4.1, 4.7 b), c)**: false as printed. Over a discrete valuation ring, `K/A ⊕ K` satisfies the definition of a dualizing
  module, but is not the envelope of `k`. Lean adds "supported at `𝔪`" (`SupportedDualizingModule`). The counterexample is in
  `UnsupportedDualizingCounterexample`, for every noetherian local domain that is not a field.
- **V (12)**: a sign `(-1)^(i+1)` is missing, and `g ∘ h'` is not defined. Lean: `sourceHomologyComp_connecting`. Checked again
  (sga2-next15): with SGA's differential, `d(g' ∘ h') = g ∘ dh' + (-1)ⁱ dg' ∘ h`.
- **VI.1.7, proof**, "splits locally": false for `X = Z = ℝ`, `Z'` a point, and the constant sheaf `ℤ`. The result is true. Lean
  (`SupportSequenceNotSplit`): it is false on every integral scheme, for every closed `Z'` that is not empty and not `X`.
- **VII.1.6, remark**: one needs `Z ∩ Supp F = Y ∩ Supp F`, as in VII.1.1; with `Y = ∅` it is false. Lean:
  `exists_not_nonempty_iso_of_inter_subset` (`SupportInclusionCounterexample`); the correct form is `schemeClosedExtCongrIso`.
- **II.9, (b) ⇒ (a) in one degree.** False for `i = 2`, even for one element `f`: then (b) always holds, because
  `H²((f), M) = 0`. Take `A = ℤ ⊕ ℚ/ℤ` (`ℚ/ℤ` an ideal of square zero), `f = 2` and `M = {a : 2a = 0}`. Then
  `lim Ext²(A/(fⁿ), M) ≠ 0`. SGA's proof uses (b) in all the degrees `1, …, i`.
- **VII.1.1**: false as printed. It asks for `Y ⊇ Supp(F) ∩ Z`, but the proof needs `Y ∩ Supp(F) = Z ∩ Supp(F)`. No condition
  set earlier in the section helps. Take `X = Spec(A)` for a discrete valuation ring `A` with residue field `k`, `Y` the closed
  point, `F = k`, `G = 𝒪_X`, `n = 1` and `Z = ∅`. The hypothesis holds: there are no nonzero maps from torsion modules to `A`.
  The left side is `0`, because `Z` is empty. The right side is `Hom(k, K/A) = k`. In Lean: `EmptySupportCounterexample`. VII.1.2 uses 1.1 only
  when the two sets are equal, so it is not affected. The French text was not checked.
- **VII.1.5, 2.2, 2.3**: see `notes/log/2026-12-03-sga2-i7-supported-ext-vii.md`.
- **VIII.1.4**: uniqueness of `Cu` fails if `CY` is not bounded on the left, and the definition 1.3 does
  not ask for this. Over the dual numbers `A` the complex `⋯ → A → A → ⋯` with the maps `ε` is a
  resolution of `0` whose identity is not homotopic to `0`.
- **XI.3.14, XI.3.17 e), XII.4.1**: slips, see the logs of 2026-12-02.
- **XII.4.9 b)** is false over some bases that are not affine. (Not formalized.) Take `S = ℙ¹_k`, `P = ℙᵈ_S` with
  `d ≥ 4`, and `E = 𝒪_P(1) ⊗ N`, where `N` comes from `𝒪(-2)` on `S`. Let `X` be `P` with structure sheaf `𝒪_P ⊕ E`,
  `E² = 0`, and let `t` be a coordinate of `P`. All conditions of 4.9 b) hold with `m = 0`. But the kernel of
  `Pic(X) → Pic(X₀)` contains `H¹(S, 𝒪(-2))`, which is not zero. The proof needs `Rⁱf_{0*}(𝒪_{X₀}(-n)) = 0` for `i = 0`
  too. Over an affine base this is not needed. 4.10 asks for it.
- **XII.5.7** is false if `F` is not flat over `S`. (Not formalized.) Take `S = Spec k[ε]`, `R = k[x, y, z]`,
  `X = Spec R[ε]`, `U = X` without the origin, and `F = R ⊕ R²` with `ε(a; b, c) = (bx + cy; 0, 0)`, and `n = 1`. Every
  module over `k[ε]` is a sum of copies of `k[ε]` and `k`. So `R¹g'_*F' = 0` after every change of base, because `F` and
  `F/εF` have no `H²` at the origin. But `εF = (x, y)`, and `R¹g_*((x, y))` is not of finite type. So (ii) and (iii) fail
  for `J = (ε)`. After 5.7, SGA takes `F` flat.
- **XIV.1.4, last sentence**, is false if `U` is not retrocompact (sga2-next16; not formalized). SGA asks for "retrocompact" only in
  1.1 (iii), not here. Let `k` be algebraically closed. Let `A` be the ring of all sequences in `k`, and `X = Spec A`. As a space, `X` is
  `βℕ`. Let `U = ℕ`: the points where one term of the sequence is not zero. Every étale `W → X` is locally an isomorphism, because the
  local rings of `X` are algebraically closed fields. So each clopen subset of `W_U` extends to exactly one clopen subset of `W`. And
  `W_U` is a disjoint union of copies of `Spec k`, so it has no torsors. Hence `prof hop_Y(X) ≥ 3`. Now take `n` copies of the `n`-th
  point, for all `n`. This is an étale covering of `U`. It does not extend to `X`: the degree of a covering of `X` is bounded, because `X`
  is quasi-compact.
- **XIV.2.2.1** is false as printed (sga2-next13; not formalized). Let `C = k[[x, y, z]]/(xy, xz)`: a plane and a line. By a theorem of
  Lech, `C` is the completion of a noetherian local domain `A`. Then `dim A = 2`, so `A` is catenary, and `C` is catenary too. Take
  `S = X = Spec A`, `S' = X' = Spec C`, `T` and `T'` the closed points, and `x'` the generic point of the line. Then `δ_T(x) = 2`,
  `δ_{T'}(x') = 1`, and the fibre has dimension `0`. But `2 - 1 ≤ 0` is false. The proof uses that
  `codim(t', Y) = codim(t', \overline{s'}) + codim(\overline{s'}, Y)` for `Y = g⁻¹(\overline{s})`. This is true if `Y` is catenary and
  equidimensional at `t'`, and the statement should be read with this condition.
- **V.3.1, proof**, `Ĥⁱ(M) = Hⁱ(M̂)`: the hat on the left cannot be the completion. For a discrete valuation ring the completion
  of `H¹(A) = K/A` is zero, and `H¹(Â)` is not. Read `Hⁱ(M)` as a module over `Â`. Lean: `LocalCohomologyCompletion`.
- **XIII.1.1, 1.2**: false in general (Hartshorne). In Lean: `not_cofinitenessStatement`, for 1.1. Part (i) of 1.2 is true.
- **XIII.2.5 and Auslander's remark**: `A` must not be a field.

## Hints

- **XII.3.4 over any noetherian base.** One can glue, or avoid gluing as follows. For large `d`, the module
  `P = f^*f̂_*(F̂(d)) ⊗ L^(-d)` is coherent on `X`, and `P̂ → F̂` is surjective (3.2). Do the same for the dual of `F̂`:
  `P'̂ → F̂^∨`. The composite `P'̂ → F̂^∨ → P̂^∨` comes from one map `P' → P^∨` on `X`, because maps are unique (2.4), so they
  glue. The completion of its image is `F̂^∨`. `BaseRestriction` restricts the hypotheses to an open part of the base.
- **XII over a base: which depth.** `HasRelativeDepthGT f F n` is SGA's condition on the fibres. Proofs use `sheafFibreDepth`,
  the depth of `F_x/𝔪F_x`; `sheafDepthAt_pullback_fiberι` says that it is the depth on the fibre.
- **Graded modules in XII.** There are three models of `⨁ Hⁱ(X, F(m))` and of "finite type". `GradedCohomology` (over a field,
  1.3) uses Stacks' module `twistedCohomologyModule`. `GradedSectionsCoherent` (5.3, 5.5, degree `0`) uses Stacks' `twistModule`
  over `sectionRing`; copy the `attribute [local …]` lines of that file, or Lean does not find the ring structure.
  `GradedDirectImages` (5.2, 5.3) has no graded module: it says that finitely many sections generate all others. The third one
  is the easiest to use. The first and the third are not compared.
- **XIV.1.3 for groups, any open sets.** Take `U ⊆ V`. Only `n = 3` is hard: a torsor on the part of `W` over `V` must be trivial
  locally on `W`. Restrict it to the part over `U` and extend it to `W`. One has to move torsors between two copies of the part over
  `U`: as an open set of `W`, and as an open set of the part over `V`.
- **XII.2.6.** One needs that "depth `> n` at the closed points of the fibres" is stable under a larger residue field. The new
  closed points need not lie above closed points. Use `depth F_z + dim` of the closure of `z`, for all points `z`.
- **Étale depth and sheaves of modules.** `ExposeXIV/ModuleDepth` computes the depth of a complex of `Λ`-modules in the derived
  category of modules. So theorems of Stacks on `EtaleModules` can be used for depth.
- **Base change without torsion.** `Foundations/Etale/EtaleLimitBaseChange`: direct images commute with base change along a limit
  of étale schemes, for all complexes that are bounded below. Use it for strict localizations in place of smooth base change.
- **XIV.1.18 1°, `f` not flat.** `SectionsOverLocalBase` uses flatness only to lift generizations, and to
  apply Stacks 0A3H over the punctured base.
- **XIV.1.8, complexes, any scheme.** Let `C` be the cone of `K → Rι_* ι^* K`, in degrees `≥ m`, and let `s` be a section of `H^m(C)`
  over `W` étale over `X`. Let `O` be the largest open set where `s = 0`, and `w` a maximal point of `W - O`. The strict
  localization `X̄` at a geometric point over `w` has a map to `W`; the inverse image of `O` is `X̄` without its closed point. On `X̄`,
  the map `s : ℤ[-m] → C̄` is zero on this open set. So it factors through the cone of `K̄ → Rj_* j^* K̄`, which is in
  degrees `> m` by hypothesis (`exists_openUnit_fac_cone`). Hence `s` is zero at `w`. No comparison of strict localizations is needed.
- **XIV.2.2.1, with the missing condition.** At a point `t'` of `T'`, let `A` and `A'` be the local rings at `g(t')` and `t'`, and `p`, `q`
  the primes of `s`, `s'`. One needs `dim A'/pA' ≤ dim A'/q + dim A'_q/pA'_q` (the condition) and
  `dim_{x'} h⁻¹(x) + trdeg k(x')/k(s') = dim A'_q/pA'_q + trdeg k(x)/k(s)`. For the second one, use
  `fiberMap_ringKrullDim_stalk_add_trdeg_eq` of Stacks, and flatness of `h⁻¹(x) → g⁻¹(s)`. The two double fibres are the same
  subset of `X'`, so their dimensions agree (`ringKrullDim_stalk_eq_coheight`).
- **XIV.1.18 2°.** `GroupLocalModel` and `H1IsTrivial` (`EtaleDepthGroupsPointwise`) are the right form of
  the conclusion; what is missing is the exact sequence for `R¹(j ∘ i)_*` of sheaves of groups.
- **SGA 2 XIII and XIV may import SGA 4** (`lean/SGA/SGA1/CONVENTIONS.md`).
