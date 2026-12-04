---
updated: 2026-12-04
---

# SGA 4: what is not formalized yet

Made by sga4-3 on 2026-12-03. How it was made: a script listed every numbered statement in `translation/SGA4`
(all twenty exposés). Four reading agents went through these lists, one group of exposés each, and compared them
with `lean/SGA/SGA4/`, `docs/formalization.md`, the log entries of 2026-12-02 and 2026-12-03, and the Stacks
library. They did not run Lean. Counts and line numbers are guesses. Delete a row when the item is done.

On 2026-12-04, sga4-23 had all twenty exposés read again in the same way, by six reading agents. Each numbered statement was compared with the Lean
statements and with this file. Rows were added or corrected. The readers checked by reading only, and did not check each lemma in the long
ranges marked "missing" (I 9, I appendix, XVII 2, 5.5, 6.3, 7.1, XVIII 1.2–1.5).

One row per item, or per group of items about one subject. Items without a row are proved, up to the
differences named in their docstrings.

States: **partial: X** (only X is proved), **stated** (a `…Statement` in Lean, no proof), **missing** (nothing in
Lean), **remark** (text with no precise claim), **false as printed** (the row gives a counterexample), **slip in
wording** (a condition is left out that the text before or after makes clear), **misprint**.
"cheap:" means that mathlib or Stacks already has most of the proof, under the name or tag given.
"Lines" is a guess at the Lean still needed. "qc", "qs": quasi-compact, quasi-separated. "Site form": proved for
a site, not for a topos. Codes like 03AZ are Stacks tags.

## I (presheaves, limits, ind-objects)

162 numbered statements (131 in §§1–9, 31 in the appendix). About 95 are proved (new on 2026-12-04: 2.12, 3.3, 5.2, 5.6, 5.10–5.14, 6.5, 7.3–7.6, 7.11–7.13, 8.1.3, 8.2.3, 8.9.1, 8.9.3, 8.9.4, 8.11.6, 8.12.6) and a few in part, all in §§1–8. §9 and the appendix: nothing.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 2.9, 3.2, 5.8, 5.9 | same results for every kind of algebraic structure | missing | a general notion of "structure given by finite limits" | 600 |
| 5.4 (3) | one can choose `u_!` so that it is equal to `u` on objects of `C` | partial: an isomorphism (`yonedaCompLanIso`). The other small facts (2.3 (iii), 2.4.2, 2.5.0, 2.7.1, 4.2.1, 5.10) are proved (`LimitTests`, `SlicesOfPresheaves`) | the choice that makes them equal | 40 |
| 5.14 | if `C/X → C'/uX` is fully faithful for all `X`, then `u_!` is faithful, and more | false as printed; proved if `u` is also faithful (`SliceKanExtension`; 5.10–5.13 are proved too) | nothing. SGA says that `u` is then faithful. Counterexample, proved (`exists_ppf_not_faithful`): a group with two elements, as a category with one object, and its functor to a point | 0 |
| 6.3 | four conditions on a family of functors are the same | slip in wording, proved in the right form; the counterexample is proved too (`exists_faithful_not_conservative`) | nothing. SGA leaves out "an arrow that is mono and epi is an isomorphism". SGA asks for it in 6.2 (iii), and nothing earlier in §6 gives it. Without it: `{0 < 1}` maps to a point by a faithful exact functor that is not conservative | 0 |
| 6.5 (iii) | fibred categories with discrete fibres, as slices | (iii) ⇒ (i) is false as printed; (i) ⇔ "(iii) and `p` is faithful" and (i) ⇔ (ii) ⇔ (iv) are proved (`DiscreteFibrations`, `DiscreteFibrationSlices`) | nothing. Counterexample, proved (`exists_sliceEquivalence_not_faithful`): the same as for 5.14 | 0 |
| 7.5.3 | effective quotients of a family, for "generating for strict monomorphisms" | partial: 7.2–7.5.2, 7.7, 7.10, 7.11 are proved with the counts (`GeneratingFamilies`, `GeneratingFamiliesCounts`). 7.4 (strict), 7.5, 7.5.2, 7.10–7.12 are for "generating by epimorphisms", which is what SGA's proofs use. If `E` has kernels of pairs, 7.5.3 follows from 7.5.2 | categories without kernels | 60 |
| 7.12 | the bound on the number of cogenerators | partial: 7.12 is proved in general (`exists_small_isCoseparating`), without the number. 7.6 (`mk_hom_le`, `mk_arrows_over_le` in `Glossary`), 7.8 and 7.13 (`enoughInjectives_topos`, IV `InjectiveObjects`) are proved | the number | 30 |
| 8.2.3 | for `u : I' → I` cofinal, the ind-object over `I` is essentially small iff the one over `I'` is | "only if" is false as printed; "if" is proved, with the rest of 8.1.2–8.1.3 and 8.2.3 (`CofinalFunctors`) | nothing. Counterexample, proved (`exists_final_not_finallySmall`): `I'` = the ordinals of the universe, `I` = a point | 0 |
| 8.7.7 (iii) | it is enough that `C` has finite colimits | false as printed; the counterexample is proved (`not_isEquivalence_of_point`) | nothing: (i), (ii), (ii bis), (iii bis) are proved. Counterexample to (iii): `E` = sets, `C` = sets with one element. Then `C` is a point, so it has finite colimits. `Ind(C)` is a point too, so it is not `E` | 0 |
| 8.11.6 | a pro-representable functor to sets has a pro-adjoint if `C` is small, or has small products | false as printed; proved if `C` is small and has finite limits, or if `C` has small **sums** (`IndLimits`; 8.9.1–8.9.5 and 8.12.8.1 are proved too) | nothing. Counterexample for small `C`, proved (`exists_isProRepresentable_not_hasProAdjoint`): two objects and no other arrows. For products, checked by hand: the non-empty sets | 0 |
| 8.12.4 c)–8.12.9 | strict ind-representability; adjoint functor test | partial: 8.12.1–8.12.4 b) proved (`StrictIndObjects`). 8.12.4 c), 8.12.5, 8.12.7, 8.12.8 proved, with "generating" read in the strongest sense of 7.1, which 7.1.2 allows (`AdjointFunctorTheorem`). 8.12.6 is proved if there are no infinite chains of strict quotients (`leftExact_tfae_of_wellFounded` in `IndExtensions`) | other readings of "generating": SGA's proofs of 8.12.6 and 8.12.7 treat a strict quotient of a strict quotient as a strict quotient, which is not true in every category; 8.12.9 | 150 |
| 8.13.2–8.13.4 | pro-representable = left exact and accessible | partial: for accessible and locally presentable categories in the sense of mathlib (every topos is one) | SGA's conditions a)–e): 9.11 and 9.13 | 300 |
| 9.1–9.26 | accessible functors; small filtrations; sections of fibred categories (9.22) | missing, except: 9.9 is mathlib `isCardinalPresentable_of_isColimit`; 9.11.3 for a topos follows from `exists_isCardinalLocallyPresentable_sheaf` | everything else; mathlib `IsCardinalAccessible` helps up to 9.11 | 4900 |
| 10.3 (implications), 1.3.2, 7.1.3 | easy remarks | proved (`EasyRemarks`). In 10.3, "universally strict" is for families of arrows with all base changes. 1.1.1, 6.1.1, 7.1.1, 8.1.2.2, 8.2.4.6 and the rest of 10.3, 10.6, 10.9, 10.10 are proved too (`LimitTests`, `Glossary`, `CofinalFunctors`) | nothing | 0 |
| Exercises | 8.2.8, 8.5.5, 8.7.8, 8.7.9, 8.8.6 a), c), 8.8.7, 8.8.8, 8.9.9–8.9.12 | remark (8.8.6 b) is proved, 8.9.9 c) for small `C`) | not planned | — |
| §0, Appendix | universes = sets `V_κ`, `κ` strongly inaccessible | missing | define universes in `ZFSet`; §0; then Theorems 1 and 2 | 1200 |

## II (topologies and sheaves)

46 numbered statements: about 40 proved (new on 2026-12-04: 1.3, 1.4, 2.4, 3.0.4, 3.1, 3.6, 4.3, 4.10–4.12), the others in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 3.4 | `i a = L L` | partial: 3.0.1–3.0.4, 3.4 (the functor `a`, left exact) and 3.6 are proved for every `𝒰`-site (`UniverseSites`, `UniverseChange`); `i a = L L` for small sites, or in a larger universe | `L` on a large `𝒰`-site | 200 |
| 4.6.1–4.7 | disjoint sums and quotients for the canonical topology | proved for small `C` (`DisjointSums`) | large sites | 60 |
| 3.3 | `LF` from few covers | missing. Proved: 1.3, 1.3.1, 1.4, 2.4, 2.7 (2), 3.1, 5.3.1, 6.2 (2) (`Pretopologies`); 4.3 (1) for large index categories (IV `PullbackRightAdjoint`), 4.3 (2), 4.3.1 (2), 4.4.0, 4.9 (IV `GeneratorsOfTopoi`); 4.10–4.12 for every `𝒰`-site (`UniverseSites`) | a cofinal set of covers | 60 |
| 5.1 | three descriptions of the covering morphisms of `Ĉ` | proved for every `𝒰`-site (`coveringMorphism_tfae_of_isUSite` in `LargeSiteMorphisms`); 5.4, 5.4.1, 5.4.2 are proved for every site (`CoveringMorphisms`) | nothing | 0 |
| 6.3.1, 6.4, 6.6–6.9 | sheaves of structures; free objects generate; modules over a sheaf of rings; products are not exact in general | partial: groups in 6.3.1; 6.7 for a constant ring | cheap: 6.4 is mathlib `HasSheafify`, 6.7 is Stacks `SheafOfModules.instIsGrothendieckAbelian`; rings, modules, 6.6 by hand; the generators `A_X` in 6.8; the counterexample in 6.9 | 500 |

## III (functors between sites)

22 numbered statements: 13 proved (1.1, 1.6, 1.9.1–1.9.3, 2.1, 2.2, 2.6, 2.7, 3.2, 3.3, 3.6.1, 3.7, 4.1), the others in part. Nothing looks hard.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.2, 1.3 5), 1.4 | tests for "continuous"; `u^s` and limits; `u^s` agrees with `u` on objects | proved for small sites (`ContinuousFunctors`) | `C'` a large `𝒰`-site; in 1.4, the choice for which `u^s(ε(X))` and `ε(u(X))` are equal | 100 |
| 2.4, 5.1 | structures; `j_{X!}` and fibre products | partial: 5.1, the sentence on sieves (`sieveEquiv` in `LargeSites`). Proved: 2.5 in full, for small sites (`LargeSites`; `u^s` then keeps finite limits); 1.9.1, 1.9.2, 2.3 (2), 2.7, and 3.3 for families with all base changes (`PairwiseFibreProducts`) | 2.4; in 5.1, that `j_{X!}` keeps fibre products (from I 5.11) | 60 |
| 1.5, 2.3 (4) | `u^s` and `u_*` do not depend on the universe | partial: "continuous" for a big universe gives it for a small one (`isSheaf_comp_of_isContinuous`) | the converse if `C'` is large; compare the functors in two universes | 300 |
| 1.7 | `u^s` for sheaves of groups, rings, … | partial: 1)–5) proved, both sites small; 4) for flat `u` (`AlgebraicStructures`) | in 1), the limits that `u_{γ!}` keeps; in 4), that `u^s_γ` is exact; large `C'`; change of universe | 200 |
| 3.4 | full subcategories with the induced topology | proved, with the size condition b) (`isUSite_and_isCocontinuous_iff` in `LargeSites`) | nothing | 0 |
| 3.5 | topology of `C` is induced from `C~` | partial: small `C` | large sites | 80 |
| 3.6 | coarsest topology for which many functors are continuous | partial: it exists, small categories in one universe | that it does not depend on the universe | 60 |
| 5.2, 5.4 | sheaves on `C/X` = `C~/aX`, `X` a presheaf | 5.2 (1), (2), (4) are proved for every site (`LargeSites`); 5.2 (3) and 5.4 for small `C` (`PresheafLocalization`) | 5.4 for large sites (pass to a small site); 5.2 (3) for them is short | 100 |
| 5.5 | these equivalences are compatible | partial: (1) and (3) for small `C` (`PresheafLocalization`) | (2); the first square of (1) (representable presheaves) | 150 |

## IV (topoi)

68 numbered statements. All 10 definitions exist. Of the other 58: 27 proved (1.2, 1.2.1, 1.4–1.7, 5.11, 5.12, 6.5.1, 6.7.3, 9.1.3–9.1.5, 9.2.4, 9.3.3, 9.3.4, 9.4.1–9.4.6, 9.5.4, 10.1, 10.3, 10.7, 10.8), about 10 proved in part. Many results are in plain paragraphs; about 12 of those are proved (for example 3.2, 5.1, 5.2).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 2.1, 2.6, 4.1.1 | `Top(X)` = étalé spaces; `Ĉ` has connected projective generators and best coverings; `f^*` on étalé spaces, composition | partial: these are topoi (`Topoi`); `topMorphism` | étalé spaces; the three claims of 2.6; composition in 4.1.1 | 500 |
| 2.3, 2.5, 2.7, 2.8 | spaces with a group; big topos; pro-groups; a false topos | missing | prove each is a topos; the opens of `B_G` (2.3); 2.7.3, 2.7.4 (pro-groups, `B_{π₁}`); counterexample 2.8 | 1000 |
| 2.4, 4.5 | `B_G`, `G` a group in any topos | partial: ordinary groups | groups inside a topos; maps `B_G → B_H` | 400 |
| 3.3 | 2-category of topoi | partial: `Homtop` is a category. 3.4 and 4.3.5 are proved (`ConnectedTopoi`), 4.3 too (`MorphismsToSets`) | cheap: Stacks `TwoMorphismOfTopoi.hcomp_vcomp` | 150 |
| 4.1.2, 4.1.3, 4.10 | big topos against small topos | missing | 2.3 and 2.5 first | 500 |
| 4.2.1–4.2.4, 7.1.6, 7.1.7 | a sober space is recovered from `Top(X)` | missing | Stacks `sheafEquivOfOpensOrderIso` for sets; points = irreducible closed sets | 1200 |
| 4.4, 4.6, 4.8, 4.9.2 | empty topos; `Ĉ` for variable `C`; left exact functors | missing | cheap: mathlib `lanAdjunction`; Stacks `isMorphismOfSites_of_preservesFiniteLimits` | 150 |
| 4.7.4 | which morphisms have a functor `F_!` | missing (1.2.1 is proved) | the proof | 150 |
| 4.7.5 | which morphisms come from cocontinuous functors | false as printed: a note in the new edition gives the associated sheaf functor as a counterexample | the counterexample in Lean | 150 |
| 4.9.4, 6.3, 6.8.5–6.8.7 | morphisms to `C~` = morphisms of sites; points as pro-objects | partial: on objects | the equivalences of categories | 700 |
| 5.7, 5.8 | slices of `Top(X)` and of `B_G` | missing | étalé spaces; `B_G/(G/H) = B_H` | 300 |
| 5.11 | the square of 5.10 is a fibre product of topoi | proved, in two parts (objects and arrows), on the inverse images (`LocalizationSquare`). 5.2, 5.5.2 and 5.10 are proved in `InducedMorphisms`, 5.12 in `MorphismsToSlices` | the words "equivalence of categories" | 60 |
| 9.7.4, second part | a closed subtopos is determined by its points | partial: for opens (`IsConservativeSet.nonempty_hom_iff` in `ConservativePointsOfSlices`). 6.7.2 (with 5.12), 6.7.3 and 6.7.4 are proved for topoi; 6.5, 6.5.1 for small sites | needs 9.7.2 a) | 60 |
| 7.2, 7.3, 7.4 | points of `B_G` and `Ĉ`; a topos without points | missing | mathlib `pointBotFunctor` starts 7.3; the rest by hand | 600 |
| 8.4.1, 8.4.3, 8.5.4, 8.5.5 | opens of `Top(X)` and `B_G`; properties of arrows | partial: 8.2 (for a site: `LocalRelations`), 8.3, 8.4.2, 8.4.4, 8.5.1, 8.5.2 proved | étalé spaces for 8.4.1; 8.4.3 (opens of `B_G`); 8.4.5 (`TOP(X)` has more opens than `X`); 8.5.4, 8.5.5 (properties upstairs and downstairs) | 350 |
| 9.2.5, 9.2.6 | open subtopos: base change | partial: 9.2.1, 9.2.4 and the second part of 9.2.5 (`g` factors through the open part iff `g^*(U)` is final), small sites (`OpenSubtopoi`). The first part of 9.2.5 is proved for all topoi (`LocalizationSquare`). 9.2.6 and the exercise 9.2.7 are proved for small sites (`SheafHomsLocalization`) | 9.2.1, 9.2.4 and 9.2.6 for all topoi | 60 |
| 9.3.3 c), 9.4.1 a) | `i_*` keeps epimorphic families | slip in wording, proved in the right form. 9.3.3, 9.4.1–9.4.5 are proved for small sites (`ClosedSubtopoi`, `Gluing`, `OpenSubtopoi`) | nothing. The covering family must be non-empty, because `i_*` sends the empty object to `U` | 0 |
| 9.4.6 | finite union of closed subtopoi: complement `⋂ U_i` | misprint, proved in the right form for two opens (`isLUB_closedSubtopos`). SGA prints `⋃ U_i`, which is the answer for intersections (9.4.5) | nothing | 0 |
| 9.6 | a gluing functor is a sheaf with values in pro-objects | partial: proved, with the sheaf condition written for each `X` | the words "sheaf with values in `Pro(U)°`" (II 6.1) | 60 |
| 9.7.2, 9.7.3 | points of a glued topos | missing (9.4.2 and the second half of 9.2.5 are proved) | the proofs; 9.7.2 c) needs 6.8.5 | 350 |
| 10.4–10.7 | inner `Hom` against direct and inverse images | partial: 10.3, 10.6 (1), 10.6 (2) (i) ⇔ (iii) when `v_!` exists, 10.7 (1), 10.8 proved for categories with products and inner `Hom` (`SheafHoms`); in the same setting 10.4 (one universe) and 10.7 (2), (3) (`SheafHomsLocalization`) | 10.6 (2): that (i) gives `v_!` (1.8 is proved); the map `Ξ`; several universes in 10.4 | 150 |
| 11.1.6, 11.3, 12.1–12.14 | modules: extension by zero, inner `Hom`, tensor | partial: 11.3.1 (adjoint, exact), 11.3.3 (free module), 12.2 (limits), 12.3 b), 12.14 (commutative rings from 12.2 on) | 10.2 (cheap); 11.1.6; 11.2.2 for any site and ring (`restrictionPushforwardAdjunction` is for commutative rings and sites with products); 11.3.1 "faithful" and scalars; 11.3.3, that the `A_{X_i}` generate the modules; 12.2 in the variable `M`; 12.1, 12.3 a) for any ring; 12.3 c), d); 12.4–12.13: cheap with `extensionTensorIso`, 0E8H, 0E8I | 700 |
| 13.3–13.8 | `f^*`, `f_*` on modules; stalks of tensor products | partial: commutative rings: 13.4.1, 13.4.2, 13.4.4, 13.6 | 13.4.3; 13.4.5; 13.5: cheap, Stacks `stalkTensorIso`; 13.7 (with V 1.7.2); 13.8 | 250 |
| 14.5–14.10 | modules on a glued topos | partial: the two exact sequences 14.6, with the right sides of 14.10 in place of `i_* i^*` and `i_* i^!` (`ModulesWithSupport`); abelian sheaves: 14.5, 14.8 (`SupportSheaves`). Misprints noted in the translation (14.6.2, 14.8, 14.10) | 14.10: that `A_Z ⊗ M` is `i_* i^* M`; modules on the closed subtopos; 14.3 (modules are triples) | 500 |
| Exercises | 2.7.5 to 13.9 (43 exercises, 2 problems) | remark | not planned | — |

## V (cohomology in topoi, hypercoverings)

80 numbered statements (5 theorems, 44 propositions, 11 lemmas, 9 corollaries, 11 definitions). About 9 are proved fully
(0.2 (`InjectivesAndAdjoints`), 0.3, 0.4, 0.5, 3.1, 3.5, 5.2, 5.3, 5.4; small sites), about 14 more for abelian sheaves or commutative rings. 7.2.1: only the homology is proved, not that each `v_p` is an epimorphism.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 0.1 | AB5 equals "filtered colimits are exact"; then enough injectives | proved, with "filtered" for "pseudo-filtered", and without a generator (`unionsMeet_iff`, `isUniversalColimit_of_isFiltered` in `FilteredColimitsAxiom`) | the word "pseudo-filtered": sums of filtered categories | 40 |
| 0.3 | spectral sequence of a composite exists iff injectives go to acyclics | proved in full, with the functorial spectral sequence (`nonempty_spectralFunctor_iff` in `FunctorialComposite`; for single objects: `CompositeSpectralSequence`) | nothing | 0 |
| 0.5, 1.9, 2.5 | a bigger universe does not change injectives or cohomology | 0.5 and 0.5.1 are proved (`EnlargingUniverse`). For modules over a sheaf of rings on a small site: 1.9 1), 3) and 2.5.1.1 (`ModulesUniverse`) | 1.9 2) for any object, 4), 5); large sites; 2.5.1.2 for any object, 2.5.2 | 250 |
| 1.1–1.3 | flat modules; extension by zero and closed direct image keep flatness | partial: 1.3.1; in 1.3.3, that `A_Z` is flat (`LocalExtSupport`); commutative rings | 1.3.2, the rest of 1.3.3: cheap, `isIso_pushforwardTensorMap_of_isClosedImmersion`; 1.2 is open | 200 |
| 1.5, 1.7, 1.8 | flatness at points; flat morphisms | partial: 1.6, 1.7.1, 8.2.9 recorded (commutative rings) | 1.5, 1.7; 1.6.1 (cheap: Stacks `isFlat_restriction`); 1.7.2 | 120 |
| 1.10–1.11 | Čech complex of a covering resolves `A_X` | partial: `A = ℤ`, presheaves, positive degrees | degree 0; sheaves; `A` | 60 |
| 2.1–2.4 | `Ext`, `H^q`, Čech groups; 2.3.4, 2.3.5 | partial: 2.2, `H^q(K, F) = H^q(E/K, j^*F)`, abelian sheaves; for a sheaf of rings on a small site, 2.2.1 (for an object of the site), 2.3.1, 2.4.2 (`SheavesOfRings`) | cheap: 03P0 `cechCohomologyOfObject`; sieve form and refinements open; 2.2.1 for any object of the topos; 2.3.2 | 350 |
| 3.1 | injective sheaves are injective presheaves | proved, also for sheaves of rings on a small site (`preservesInjectiveObjects_forget` in `SheavesOfRings`) | nothing | 0 |
| 3.2, 3.3 | Čech spectral sequence, functorial; any presheaf `R` in 3.2 | partial: they exist (3.2 for any presheaf of sets); 3.3 functorial in `M` for coverings | functorial in `R` | 120 |
| 3.4 | spectral sequence `Ȟ^p(X, ℋ^q) ⇒ H^{p+q}(X)` | partial: it exists, for one `X` and one `F` | functorial form; the maps `Φ^q` and what is said for `q ≤ 2` | 200 |
| 4.4 | `S`-acyclic depends only on the underlying group | proved for commutative rings on a small site | non-commutative rings | 100 |
| 4.5 | flasque = the Čech groups of all epimorphic families vanish | proved for one epimorphism, which is the same as a family through its sum; abelian sheaves, and modules over commutative rings | the form with families | 60 |
| 4.3, 4.9 | acyclic sheaves; direct images of flasque, acyclic, injective modules | partial: abelian sheaves (`isCAcyclic_tfae`); 4.9 (3) for commutative rings (`injective_pushforward_of_isFlat`) | modules; any rings | 150 |
| 4.6, 4.8, 4.12 | flasque is not injective; "flasque" is not a local property | missing (they go through the exercises 4.13–4.16) | the examples | 250 |
| Exercises | 0.5.2, 2.3.6, 3.6, 4.13, 4.15–4.17, problem 4.14; remark 7.4.2 2) | remark | not planned | — |
| 4.10 | `ℋom` into an injective is exact and flasque | proved for commutative rings on a small site (`SheafHomInjective`); 4.11 is proved for abelian sheaves | non-commutative rings | 100 |
| 5.1 (2)(3) | `R^q u_*` and localization | partial: 5.1 (1); 5.1 (2) down to abelian sheaves (Stacks `rightDerivedPushforwardToSheafIso`, to be recorded); 5.2 is proved for abelian sheaves | any change of rings; localization | 150 |
| 6.1, 6.2 | sheaf `ℰxt`, long exact sequences, local-to-global spectral sequence | partial: proved for commutative rings on a small site (`LocalExt`, `LocalExtRestriction`); 6.1 (1) for objects of the site; in 6.1 (2) the presheaf is known at each object; the spectral sequence "exists" | functorial spectral sequence; maps between objects in 6.1 (2) | 200 |
| 6.4–6.10 | cohomology and `Ext` with support in a closed subtopos | partial, for abelian sheaves: 6.3.1, 6.3.7, 6.4 (2), 6.5.1, 6.5.2, 6.5.4, 6.6 (1), and 6.4.3 as "a spectral sequence exists". `ℋ⁰_Z = i_* i^!` is built (`SupportSheaves`, `SupportExactSequence`, `SupportAssociatedSheaf`). For modules over a commutative ring: 6.4 (2), 6.4.3, 6.5.1, 4.11.1, 6.7–6.10, with `ℋ⁰_Z = ℋom(A_Z, -)`; the spectral sequences "exist" (`LocalExtSupport`, `ModulesWithSupport`) | 6.4 (1); 6.5.2 and 6.6 (1) for modules; 6.6 (2); functorial spectral sequences in 6.9; in 6.10, the groups `Ext_Z` (only the sheaves are done); change of the closed part in 6.7–6.10 | 350 |
| 6.11 | closed subtopoi of `E/X` form a representable sheaf | missing | cheap start: `sheaf_hasSubobjectClassifier` | 150 |
| 6.12–6.15 | families of supports; two spectral sequences | missing | nothing new is needed for 6.12–6.14; 6.12.3 5) and 6.15 use VI 2 and VI 5.3, which are proved | 600 |
| 7.1.2 | skeleton and coskeleton: compositions, pullback | partial: in 7.1.2 (1), the isomorphisms for two skeletons or two coskeletons in a row (`SkeletonCoskeleton`). Misprint: for coskeletons SGA prints `n ≥ m`; with the map it writes, it must be `n ≤ m` | `sk_n → id` is a monomorphism; 7.1.2 (2) (inverse images) | 120 |
| 7.3.1–7.3.6 | type-`p` hypercoverings, special morphisms, filtered `HR_p` | partial: no bound `p`; 7.3.2 proved without it | `HR_p`, special morphisms 7.3.3, 7.3.4, 7.3.6 | 900 |
| 7.4.1 | Verdier: (1) bound, (2) δ-functors, (3), (4) presheaves | partial: (2), each degree, hypercoverings of `X` | (1), (3), (4); boundary maps; index by `HC` | 700 |
| 8.1, 8.2 | Deligne: local colimits; Lazard's theorem 8.2.12 | missing (8.2.9 is proved for commutative rings, `isFlat_pullback`) | cheap 8.1.9: mathlib `IsFiltered.exists_directed`; 08FC helps 8.2.11; rest open | 3000 |

## Vbis (cohomological descent)

95 numbered statements (3 theorems, 33 propositions, 25 lemmas, 13 corollaries, 21 definitions). About 20 are
proved (new: 2.2.2–2.2.7, 2.4.8–2.4.12, 2.4.15, 2.4.16, 3.1.4, 3.1.6, 3.2.1, 3.3.1 a)–e), 3.3.2, 3.3.3) and about 8 in
special cases (4.1.6, 4.1.8, 4.1.9, 4.3.2, 4.3.5 among them). "Proved" in §3 means: coefficients are presheaves of
complexes of abelian groups on `C/S`, and only `1`-descent (see the docstring of `ExposeVbis/UniversalDescent`).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.2.1–1.2.8 | `D`-topos: one topos per object of `D` | partial: `D = Δ`, simplicial sites | any `D` | 600 |
| 1.2.9–1.2.17 | restriction functors have adjoints; `Γ(E)` is a topos; morphisms | missing | general proofs; Stacks: total site for `D = Δ` | 1200 |
| 1.3 | ringed `D`-topoi; computing `RΓ(φ_*)` with flasque products | missing | only `D = pt` or `Δ` in Stacks; 1.3.10–1.3.12 | 800 |
| 2.1.1 | the constant functor has a right adjoint; it is fully faithful iff `D` is connected | partial: mathlib `constLimAdj`, and "if" | "only if" | 40 |
| 2.1.2 | augmentation of a ringed `D`-topos | missing (2.2.2–2.2.6 are proved for any exact `θ^*` with a right adjoint) | 1.2, 1.3 first | 100 |
| 2.2.7, 2.4.12 | image of `θ^*` = complexes with cocartesian cohomology | partial: proved for any exact `θ^*` with a right adjoint, and for a class of objects `P` in place of "cocartesian" | apply it to the section topos `Γ(E)`: needs 1.2 | 100 |
| 2.3 | `Rε_*` by a resolution `Z^•` | missing | 2.3.1.3, 2.3.2.2, 2.3.5–2.3.7, 2.3.9–2.3.11; parts of Stacks `totalComplexFunctor` | 700 |
| 2.4.0–2.4.7 | same theory for a subcategory `G` of modules | missing (2.4.8–2.4.11 are proved, as in 2.2) | the functors `R_G θ_*` | 600 |
| 2.4.13, 2.4.14 | effective descent by cartesian sections | missing (2.4.15, 2.4.16 are defined) | whole block | 300 |
| 2.5.1–2.5.7 | filtered derived category; descent spectral sequence | partial: `h = Γ`, simplicial sites | 2.5.1, 2.5.2; any `h`; `E₂` term cheap: `hypercoveringPageTwoIso` | 600 |
| 3.0.1.2, 3.0.2.3, 3.0.2.4 | the coskeleton as a limit; homotopic maps give homotopic complexes | partial: the first limit in 3.0.1.2 (Stacks `coskCone`) | cheap 3.0.2.3: mathlib `Homotopy.toChainHomotopy`; 3.0.2.4 only for simplicial sets | 200 |
| 3.1.1, 3.1.5, 3.1.7 | comparison maps; tests in two simplicial directions | partial: `η^f` and its triangle, 3.1.2, 3.1.4, 3.1.6, 3.1.7 (⇒) proved for presheaves of complexes | `η^f` depends only on the homotopy class; 3.1.5, 3.1.5.1; 3.1.7 (⇐) | 300 |
| 3.2.1 | descent may be tested after the base changes `Y_n → S` | slip in wording, proved in the right form | nothing. SGA says that `Y → S` is of descent. The proof needs universal descent, since it uses base change by `X_m → S` | 0 |
| 3.2.2–3.2.4 | tests after base change; conservative families | missing | 3.2.4 is what SGA uses for 4.1–4.3 | 600 |
| 3.3.1 b) | `f` is of universal descent iff its base change along `g` is | slip in wording, proved in the right form (a), c), d), e) and 3.3.2 are proved) | nothing. SGA says that `g` is of descent. With `f = g` this would say that descent is always universal: the base change of `g` along `g` has a section | 0 |
| 3.3.1 a)–e), 3.3.2, case of `2`-descent | the same statements for `2`-descent | missing (proved for `1`-descent) | `2`-descent; "coarser than the topology of `G°`-descent" | 300 |
| 3.3.2 | a family covers if its sum is of universal descent | partial: for one map (a covering sieve of `descentTopology` contains one map of universal descent) | families: needs 3.3.1 f) | 80 |
| 3.3.3.1–3.3.3.3 | lemmas for 3.3.3 | missing; not needed, since 3.3.3 is proved in another way | all | 200 |
| 3.3.1 f) | sums of morphisms of descent | missing | coefficients that turn sums into products | 120 |
| 3.3.5 | hypercoverings for this topology are of `2`-descent | partial: `1`-descent (3.3.3 is proved) | effective descent, 3.3.4 | 300 |
| 3.3.4 | effective descent from degrees 0, 1, 2 | missing | 3.3.4.1, 3.3.4.2 too | 500 |
| 4.1.2 | the fibres of `R^i f_*`, `f` proper | missing (4.1.1 is recorded) | 4.1.1 over a point | 40 |
| 4.1.6–4.1.10 | proper surjective maps, closed or open coverings are of descent | partial: 4.1.6 with `2`-descent for locally compact Hausdorff spaces; 4.1.8, 4.1.9 for any small category with a topology and sheaves on it (`universalDescent_siteCoefficients`) | the step from sheaves on one space to sheaves on the big site in 4.1.8, 4.1.9; general spaces (needs 3.2.4); 4.1.7 | 300 |
| 4.2.1 | faithfully flat qc maps: quasi-coherent descent | partial: `1`-descent for flat surjective maps that are locally of finite presentation; algebraic spaces, étale topology (`QuasicoherentDescent`, from 0DHG) | `2`-descent; maps that are not finitely presented; Zariski topology | 700 |
| 4.3.2 | proper surjective: torsion étale descent | partial: algebraic spaces, Stacks' site; `2`-descent in `D⁺`, torsion cohomology, abelian sheaves | schemes on mathlib's site; `ℤ/n`-modules | 300 |
| 4.3.3 a), b) | integral, or universally open, surjective maps | missing | reduce to proper and étale cases; a) limits of finite maps | 800 |
| 4.3.3 c), 4.3.5 | flat, finitely presented surjective maps; étale coverings | partial: 4.3.3 c) for algebraic spaces on Stacks' étale site, `2`-descent, coefficients `ℤ` (`FlatDescent`), which contains 4.3.5 for one étale surjective map; 4.3.5 for any site (`1`-descent) | infinite families; schemes on mathlib's site; coefficients `ℤ/n` | 200 |
| 4.3.4 | for integral `f` descent needs no boundedness | remark | `R^q f_* = 0` is proved (in VIII 5.5–5.6) | 0 |
| 5.1 | building split simplicial objects; functor extension | missing | mathlib has only `Splitting`; 5.1.3, 5.1.7, 5.1.8 | 900 |
| 5.2, 5.3 | singular cohomology by de Rham; Hodge compactifications | missing | resolution of singularities; analytic de Rham | 5000 |

## VI (finiteness conditions, limits of topoi, Deligne's theorem)

126 numbered statements (7 theorems, 36 propositions, 17 lemmas, 49 corollaries, 17 definitions). About 62 are proved
(1.1–1.5, 1.7–1.19, 1.23–1.26, 1.30–1.32, 2.1–2.8, 2.9.3, 2.9.4, 2.10–2.15, 3.1–3.8, 5.2, 6.2–6.5, 6.7, 6.9, 9.0, and the lemmas 9.1–9.4 inside Stacks), about 18 in part (1.6, 2.9, 5.1, 7.4.1, 7.4.2, 7.4.4, 7.4.7, 8.2.2, 8.2.3, 8.2.9, 8.3.3, 8.3.4, 8.3.6, 8.3.13, 8.3.14, 8.5.7, 8.7.7, 9.5).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.6.1 | a sheaf `F` on a space is quasi-compact iff its étalé space is | partial: the first sentence, on open subsets (`isQuasiCompactObject_opens_iff`). 1.3 for sites, 1.5.1, 1.5.3 and 1.6.2 are proved (`QuasiCompactExamples`) | étalé spaces | 100 |
| 1.22, 1.22.1, 1.27, 2.9.2 | the same notions for schemes: big sites, Zariski and étale topoi; which are perfect | missing (the noetherian case of 1.27 is proved) | scheme cases | 300 |
| 1.15 | a sum is coherent iff its terms are | slip in wording, proved in the right form | nothing. SGA leaves out "all but finitely many terms are empty", which 1.4 asks for. Without it: an infinite set is a sum of points, and it is not quasi-compact | 0 |
| 1.24 | `Ind(C) → E` is fully faithful, `C` made of coherent objects | the first sentence is false as printed; proved in the right form (1.24–1.26). The counterexample is checked by hand, not in Lean | nothing is needed later. `E` needs a generating class of quasi-compact objects. Counterexample: the space `X = {p, ∞} ∪ ℕ×ℕ` in the log entry of sga4-13. The final object of `Top(X)` is coherent, but `Γ(X, -)` does not commute with filtered colimits | 500 |
| 2.9 | a topos with a class `C` stable under finite colimits | partial: the coherent case; (ii) ⇒ (i) in the locally coherent case | (i) ⇒ (ii) in the locally coherent case. Are coherent objects stable under fibre products there? Known if `E` is algebraic | 150 |
| 1.33 | quasi-compact and quasi-separated objects of `B_G` | missing (1.30–1.32, 2.10–2.14, 2.9.3, 2.9.4 and 2.4.5 are proved; 2.4.7 and 2.15 too, in `TopologicalSpaces`) | `B_G` | 150 |
| 3.9–3.12, 1.28, 2.16–2.18, 4.8, 4.15, 6.6, 6.8, 8.3.15 | examples and exercises | remark | nothing precise needed later | 0 |
| 4.2–4.7 | finiteness of open and closed parts | missing | needs subtopos basics of IV 9 | 800 |
| 4.9–4.14 | when a glued topos is coherent | missing | the glued topos exists now (IV 9.5.4 b)) | 1200 |
| 5.1 | `R^q f_*` commutes with filtered colimits, coherent `f` | proved for a continuous functor `u : D → C` of small sites such that all `ε(u(V))` are algebraic and coherent (5.2, 5.3 and 5.4 are proved too) | the passage from a coherent morphism of topoi to such a functor | 150 |
| 5.5 | the same with supports | partial: the groups `H^q_Z(X, -)` for one closed part | the colimit over a family of supports (V 6.12); the sheaves `ℋ^q` | 200 |
| 5.6–5.10 | `ℰxt` from finitely presented modules commutes with filtered colimits | missing | degree 0 cheap: `coyoneda_preservesColimitsOfShape_of_isFinitePresentation`; rest open | 800 |
| 6.7 | the colimit does not change under cofinal base change (6.2–6.5 and 6.9 are proved, `FibredCategoryColimits`, `CartesianSections`; in 6.5 e) `F` is small) | slip in wording, proved in the right form (`FibredCategoryColimitsBaseChange`) | nothing. In 2), SGA does not say that `E'` is cofiltered. Without it: take `F = E` = one arrow, and for `E'` a group `G ≠ 1`, seen as a category with one object. The colimit of `F' = E'` is `G` | 0 |
| 6.4.0, 6.11 | limits and colimits in the sense of pseudo-functors | missing | all | 400 |
| 7.1, 7.2, 7.3.1–7.3.3 | fibred topoi and sites, morphisms; the fibred topos and site of arrows | missing | general base category `I` | 1000 |
| 7.4 | total topology; sheaves on the total site; 7.4.13.1 | partial: 7.4.1, 7.4.2, 7.4.4 (`TotalSite`) and 7.4.5–7.4.7 (`SectionsOfFibredTopos`) proved for a fibred site whose inverse image functors are continuous. For abelian sheaves: the adjoints of the restriction to a fibre (7.4.3, 4)), and `α_i^* α_{i!} M = M` if `i` is final (part of 7.4.12; `LimitInverseImages`); cohomology over `X` is that of the fibre (`bijective_restrictExt`) | 7.4.2.2; 7.4.3, 2) and 3); 7.4.3, 4) for sets; 7.4.8–7.4.15, mainly "exact and fully faithful" in 7.4.12, and 7.4.13.1 | 450 |
| 8.1–8.2 | limit of topoi; exists for cofiltered `I` | partial, for fibred sites: 8.1.4 (existence), 8.2.2 (i) ⇔ (ii) ⇔ (iv), 8.2.3 1), 8.2.4 2), 8.2.3 2) with a site in place of the topos `D` (`LimitSite`); 8.2.9 (`LimitSheaves`) | 8.1.5, 8.2.1; 8.2.3 2) for topoi (needs the equivalence IV 4.9.4); 8.1.6, 8.1.7 for topoi (close to `isEquivalence_limitSiteRestriction`) | 450 |
| 8.4.1–8.4.6 | localized topoi at a point; local topoi | missing | all | 400 |
| 8.6.2–8.6.4, 8.5.11, 8.7.8 | ringed limits; the formulas of 8.5 for modules; flatness; coherent topoi satisfy the hypotheses | missing | 5.1 for topoi; modules | 400 |
| 8.3.3, 8.3.6, 8.3.13, 8.3.14 | limit site; coherence of the limit | partial, for fibred sites (`LimitSiteCoherent`): 8.3.4 if the fibres have finite limits; 8.3.6 for coverings by sieves; the first part of 8.3.13 and 8.3.14, if the fibres have finite limits and finite coverings | 8.3.3 for the families `Cov`; 8.3.13 for topoi: pass to the sites of coherent objects; the coherent objects of the limit; 8.3.11 (short) | 380 |
| 8.5, 8.7 | sheaves, `R^n` and `H^n` on a limit topos, as colimits | partial: 8.5.7.2 for an object of the site, finite coverings (`LimitGlobalSections`); 8.7.7, abelian sheaves, for fibred sites whose fibres have fibre products and finite coverings: `H^q(Q(X), Q^* G)` is the colimit of the `H^q(f^* X, G)`, for every sheaf `G` on the total site, and these groups are the cohomology of the fibres (`LimitCohomology`, `FibreCohomology`); for `G` the inverse image of a sheaf on one fibre, if that fibre lies over a final object of `I` (`LimitInverseImages`); the second sentence of 8.7.7 (same file); in 8.7.2, "acyclic for all objects of the limit site" and "`M_i` acyclic"; étale in VII 5.7 | the rest of 8.5; in 8.7.7: any `i` (base change 8.2.1), modules, coherent objects of a topos; 8.7.3–8.7.6 (`R^n` of a morphism of fibred topoi); 8.7.9 | 900 |
| 9.5 | Deligne: size bounds | partial: 9.0 proved (`hasEnoughPoints_of_isLocallyAlgebraicTopos`); `DeligneStatement` is about the older, weaker hypothesis, so it says more than SGA | size bounds; `DeligneStatement` should be restated | 100 |

## VII (étale site, limits)

14 numbered statements. 10 proved: 3.1–3.3, 4.1, 4.3, 4.4, 5.8, 5.10, 5.11, 5.13, and remark 2.1 (`RepresentedSheaves`). In part: 5.7.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| VII.4.2, 4.5 | finer topologies (fpqc and others) | partial: 4.5 for the Zariski, étale, smooth, syntomic and fppf topologies, in every degree (Stacks 03DW, `bigOverQuasiCoherentGlobalCohomologyIso`) | fpqc; 4.2 | 300 |
| VII.5.2–5.4 | EGA IV 8 recalled; 5.3: fibred categories | partial: objects and arrows (Stacks 01ZM) | 5.3 as an equivalence of fibred categories | 200 |
| VII.5.5–5.6 | étale sites of `X_i` have colimit the étale site of `X` | missing | cheap: Stacks 0EYL `affineEtaleSiteColimit_isColimitPrecoverage` (affine objects) | 150 |
| VII.5.7 | `lim H^n(X_i, F_i) = H^n(X, F)` | partial: form proved for Stacks' systems 0EZL | dictionary with sheaves on SGA's fibred site | 250 |
| VII.5.9, 5.12 | the same for commutative group schemes `G_i` | missing | sheaf form of EGA IV 8.8.2 | 800 |
| VII, after 5.10 | the same for `Ext` of modules | missing | needs VI 8.7.9 | 300 |
| VII.5.14 | limits for `H⁰` of sets, `H¹` of groups; any filtered index category | partial: surjectivity on `H⁰`, if all `X_i` are étale over one `X` and the sheaf comes from `X` (`exists_toLimitSections_eq`) | general systems; injectivity; `f_*`; `H¹` of groups; index categories that are not ordered sets | 1000 |

## VIII (stalks, finite morphisms, descent)

41 numbered statements. About 36 proved (new: 2.1, 3.11–3.13, 4.6, 4.8, 7.1–7.7, 9.1–9.3; in part: 5.2, 7.9); 3.3 and 3.5–3.9 are in mathlib and Stacks.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| VIII.1.3, 1.4 | examples of 1.1; a node curve, where 1.2 fails in degree 1 | partial: 1.3 c), the normalization of an integral scheme (Stacks `universalHomeomorphism_normalization`) | 1.3 a), b); the counterexample 1.4 | 250 |
| VIII.3.13 c) | on a locally noetherian scheme, the points with finite closure are enough for the stalks | false as printed if `X` is not quasi-compact (checked by hand): glue infinitely many spectra of discrete valuation rings of one field along the generic point. Proved in the right form (`PointsWithFiniteClosure`): for `X` noetherian; and for `X` locally noetherian with the points `x` such that `{x}` is locally closed | nothing | 0 |
| VIII.2.3 | `H^*(Spec k, F) = H^*(π, M)` | partial: each degree | connecting maps agree | 200 |
| VIII.5.2 | stalks of `R^q f_* F` through strict localizations | partial: with the repo's strict localization, for abelian sheaves: an isomorphism exists (`nonempty_stalkHigherDirectImageIso`). 4.6 and 4.8 are proved on mathlib's site (`StrictlyLocalStalk`) | that the canonical map of 5.2 is an isomorphism | 60 |
| VIII.5.3 | 5.2 for sets and for `R¹` of groups | partial: sets; groups in terms of torsors (SGA 1 XIII, file `TorsorSpread`: `exists_torsor_of_strictLocalization`, `exists_iso_of_strictLocalization`). The sheaf `R¹f_* F` exists (`etaleR1Pushforward`, `directImageR1`) | that its stalk is `H¹(X ×_Y Spec 𝒪^sh, F)` | 100 |
| VIII.6.2 | sheaves on an open `U` = sheaves over the sheaf of `U` | partial: an equivalence on the bounded site (Stacks `openLocalizedToposEquivalence`) | mathlib's site; that the equivalence comes from `j^*` | 150 |
| VIII.6.5 | sheaves on `X` are triples (sheaf on `U`, sheaf on `Z`, arrow); two exact sequences | partial: the gluing for small sites (IV 9.5.4); the first sequence (Stacks) | the form for schemes; the second sequence | 200 |
| VIII.7.1 | separable points and strict localizations form the same category (isomorphisms only) | proved (`IsomorphicStrictLocalizations`), as two statements: each isomorphism on one side comes from exactly one on the other side | nothing | 0 |
| VIII.7.9 | points of the topos are geometric points | partial: fully faithful, into the points of mathlib's étale site (`GeometricPoints.toPointsFullyFaithful`); every point of Stacks' bounded site comes from a geometric point (Stacks `exists_geometricPoint_fiber_iso`) | move the last fact to mathlib's site; the points of the topos are those of the site | 150 |
| VIII.8.1–8.3 | descent spectral sequence, `f` integral surjective | partial: `f` finite (8.1 from page one, 8.2) | integral `f`; maps on the first page; functorial in `F`; 8.3 | 400 |
| VIII.8.4–8.5 | Hochschild–Serre spectral sequence | missing | not in Stacks, Weil or mathlib | 1500 |
| VIII.8.6 | `H^n(Y, F) = H^n(Y₀, F₀)`, `Y` henselian local | partial: torsion `F` | any `F` needs 8.5 | 150 |
| VIII.9.1–9.3 | `f^*` fully faithful into descent data, `f` universally submersive | proved for sheaves of sets: 9.1 and 9.2 (`UniversallySubmersiveDescent`), 9.3 (`SubsheafDescent`). They are stated with maps of sections; every sheaf has such maps (`InverseImageDataExists`) | the words of 9.1 with a category of descent data | 100 |
| VIII.9.4 | effective descent of étale sheaves | partial: a)–c), on Stacks' site | d) (discrete base) | 250 |

## IX (constructible sheaves, curves)

39 numbered statements. About 20 proved (all of §1), most of §2 only for sheaves of sets and of modules over a noetherian ring.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| IX.1.1–1.6 | torsion sheaves; sheaves of ind-`p`-groups | proved, for any set of primes: 1.1, 1.2 (i), (ii), (iii) first part, (iv) on any site, 1.2 (iii) second part and (v) on the étale site (`TorsionSheavesOnSites`); 1.3, 1.4, 1.6 (i), (iii) (`IndLGroupSheaves`); 1.5, 1.6 (ii) (XVI `FieldExtensionGroups`). **false as printed**: 1.2 (iii) second part and (v), for `q ≥ 1`, need "quasi-separated"; we assume it. Counterexample, by hand: in the header of `TorsionSheavesOnSites` | nothing; 1.2 (iii), (v) on sites other than the étale site | 100 |
| IX.2.1–2.2 | locally constant sheaves; they are representable by étale schemes | partial: 2.1 (i); 2.1 (ii) first part (the map is locally constant), any ring; 2.1 (ii) second part and (iii) for a noetherian ring and sheaves of finite type (`LocallyConstantMorphisms`); 2.2 for finite fibres (SGA 1 XIII) | 2.1 (ii), (iii) in general, (iii) for groups; 2.2 for infinite fibres | 350 |
| IX.2.3–2.8 for sets, groups | 2.3, 2.4 (i)–(iii), 2.6, 2.7.2, 2.7.4, 2.8 | partial: modules; sets except 2.7.4 and the general case of 2.8 (2.3 and 2.4 (i), (ii) also for the repository's `IsConstructibleSheaf`, in `Type u`: `isConstructibleSheaf_iff_forall_affineOpens`, `isConstructibleSheaf_of_iSup_eq_top`, IX `ConstructibleLocal`, sga4-35) | groups; 2.7.4 for sets (Stacks 09YU) | 800 |
| IX.2.3.1 | a sheaf of abelian groups: constructible as a group, or as a module over `ℤ` with finite stalks | partial: one direction in Stacks | the converse | 100 |
| IX.2.4 (iv)–(v), 2.5 | support is constructible; noetherian criterion; filtration by `i_!G` | partial: (v) for sets and for modules over a noetherian commutative ring (`LocallyNoetherianCriterion`); (iv) for modules over a noetherian ring (Stacks `isConstructible_support_moduleSheaf`) and for sets (`isConstructible_setOf_nonempty_stalk`), `X` quasi-compact and quasi-separated, bounded site | (iv) on any `X`; (iv) and (v) for groups; 2.5 is new | 450 |
| IX.2.7.1 | an étale scheme gives a constructible sheaf iff it is of finite presentation | partial: "if", for quasi-compact, quasi-separated `X` (2.7 is proved) | "only if"; any `X` | 150 |
| IX.2.7.3 | `Hom(F, -)` and `Ext` commute with filtered colimits | partial: `Hom`, for sheaves of sets and of modules | `Ext`; sheaves of groups | 200 |
| IX.2.8.1 | stratify a surjective morphism into finite pieces | missing | EGA IV style argument | 300 |
| IX.2.9–2.10 | `X` noetherian: constructible = noetherian object | partial: 2.9 (i), (ii) first sentence, (iii), for sets and for modules over a commutative noetherian ring (`NoetherianSets`, `NoetherianSheaves`); 2.10 | groups; 2.9 (ii), second sentence, "if" (a quotient of a finite sum of sheaves `A_{U/X}` is constructible) on mathlib's site | 200 |
| IX.2.11–2.13 | local constancy through specialization maps | partial: 2.11 for sets, on the whole scheme (`isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations`, SGA 1 XIII); 2.13 (i) for `X` locally noetherian, sets and modules | 2.11 at one point, and for modules; 2.12; 2.13 (i) for `X` locally arcwise connected, (ii)–(iii); groups | 400 |
| IX.2.14, 2.14.1 | finite direct images; embedding into constant ones | partial: (i) for modules and sets; (ii) for abelian sheaves, for sets (`X` noetherian), and for groups with an integral morphism; 2.14.1 for `X` integral and normal, and for the generic point of an irreducible `X` with irreducible strict localizations (abelian groups, `isIso_toGenericPushforward`) | (ii) for sets with `X` quasi-compact, and for modules; (i) for groups; 2.14.1 for dense open subsets and for sets, `X` geometrically unibranch; 2.14.2 (normal `X'_i`) | 200 |
| IX.3.4 | Cartier divisors, étale and Zariski | missing | all | 600 |
| IX.3.6 | `H¹(X, ℤ) = 0`, `X` geometrically unibranch (misprint: `H^i`) | proved, for any constant group without torsion (`ConstantSheafFirstCohomology`; `subsingleton_sheafH_one_of_isIrreducible_strictLocalization`) | nothing | 0 |
| IX.3.7 | 3.6 (ii) fails for a node curve | missing | the counterexample | 200 |
| IX.4.1–4.6 | cohomology of `μ_n`, noetherian schemes of dimension 1 | partial: smooth curves, `k` algebraically closed | SGA's generality; skyscraper sheaves | 2500 |
| IX.4.7 | complete connected curve: `H^q(X, μ_n)` | partial: smooth curve, `q = 1, 2` | cheap for `H⁰`: Stacks `baseRootsToEtaleH0_bijective_of_isCurve`; singular or reducible curves | 1500 |
| IX.5.1, 5.2.1, 5.5–5.6, 5.8 | trace map; general reduction to `ℤ/ℓ` | partial: 5.1 on cohomology. 5.5 for `H = H^N(X, -)` in the top degree (`H^{N+1} = 0` on sheaves killed by `ℓ`), `X` quasi-compact and quasi-separated, with the test sheaves `u_!(ℤ/ℓ)`, `u` étale, `U` affine (`subsingleton_sheafH_of_shriekZMod`, IX `TopDegreeReduction`; sga4-31). Zariski's main theorem turns them into SGA's `f_* i_!(ℤ/ℓ)` (X `subsingleton_sheafH_shriekZMod_of_finite`). This is the case X.5.1 uses | 5.5 for any half-exact `H` (needs the filtration IX.2.5 and EGA IV 8.12.6); trace as a map of sheaves; 5.2.1; 5.6; 5.8 | 800 |

## X (cohomological dimension)

16 numbered statements. 2.2.1, 4.1, 4.2 and 5.2 are proved in full (4.1: the last step, that `𝒪_{X,y} ⧸ 𝔭` is the local ring of the reduced closure of `x`, is `exists_reducedClosure_stalk_equiv_closurePrime` in X `ReducedClosure`; sga4-31. 5.2: the first part in X `CharacteristicPDimension`, sga4-31; the second part, `cd_p X ≤ dim X` over a separably closed field, for `X` separated as in SGA's footnote, is `etaleCohomologicalDimensionAt_le_of_isSepClosed` in X `CharacteristicPDimensionSepClosed`, sga4-32). Proved in part: 2.1 (the inequality, every `ℓ`), 2.2 and 2.3 (the inequality `≤`, `ℓ` invertible), 3.2 (the inequality `≤`, over a field), 4.3, 5.1.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| X.1 | definition of `cd_ℓ` | proved for `X` quasi-compact and quasi-separated: the definition with all `ℓ`-torsion sheaves is the one with sheaves killed by a power of `ℓ`. The formula for sums is proved for finite sums (`TorsionSheavesDefinition`) | infinite sums | 60 |
| X.2.1 | `cd_ℓ k' ≤ cd_ℓ k + tr.deg` | partial: the inequality, for every prime `ℓ` and any extension. `cd_p k ≤ 1` in characteristic `p` is proved too (`CharacteristicPFields`). The equality for a finite extension, any `ℓ`, `cd_ℓ k` finite (`etaleCohomologicalDimensionAt_spec_eq_of_finiteDimensional`, `FiniteExtensionDimension`, sga2-next21; from the trace being onto and from Stacks 03SI) | the equality for positive transcendence degree: it needs the lower bound `≥` of 2.2 (SGA's case b)); the strict-inequality sentence | 1000 |
| X.2.2 | henselian discrete valuation ring: `cd_ℓ K = cd_ℓ k + 1` | partial: `≤`, for `ℓ` invertible (`HenselianUpperBound`). `≥` reduced to one nonvanishing (sga2-next22): if `cd_ℓ k = c` and some `F` on `Spec K` killed by `ℓ^m` has `H^c(Spec A, R¹j_*F) ≠ 0`, then `cd_ℓ K ≥ c + 1` (`le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one`, `HenselianLowerBoundReduction`; `A` any noetherian henselian local domain of dimension `≤ 1`). Tool: the Leray spectral sequence with two rows (`nontrivial_sheafH_succ_of_nontrivial_rightDerived_one`, `LerayTwoDegrees`). The nonvanishing can be read on the closed point: `H^c(Spec k, i^*R¹j_*F) ≠ 0` is enough (`le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one`, `HenselianLowerBoundClosedPoint`, sga4-39; Gabber's theorem). Step 1 of that plan (sga4-40): at a point whose local ring is a discrete valuation ring, the stalk of `R¹j_*μ_ℓ` at a geometric point has `ℓ` elements (`natCard_stalk_rightDerived_one_rootsOfUnity_of_isDiscreteValuationRing`, `Foundations/Etale/KummerDiscreteValuationStalk`; Kummer theory `H¹(Spec L, μ_ℓ) ≅ ℤ/ℓ` for `L = R[1/ϖ]`, `Foundations/Etale/KummerSpecAway`) | `≥`: the class of `π` generates that stalk, so `i^*R¹j_*μ_ℓ ≅ ℤ/ℓ` on `Spec k` (plan in the log of sga4-40), then a finite étale extension of `A` (step 4 in the log of sga4-39), and the case `cd_ℓ k = ∞`; case (ii), where `ℓ` is the characteristic of `k` | 800 |
| X.2.2.1 | `K` and its completion have the same Galois group | proved: as an equivalence of finite étale algebras (`isEquivalence_baseChange_completion`) and as an isomorphism of Galois groups (`galoisGroupCompletionEquiv`), in `HenselianCompletion` | nothing | 0 |
| X.2.3 | dimension 1 henselian: `cd_ℓ R(A) ≤ cd_ℓ k + 1` | the inequality is proved (`HenselianUpperBound`) | the equality: needs `≥` in 2.2, and the equality case of 2.1 | 300 |
| X.2.4–2.5 | lower bounds by the dimension | missing | no non-vanishing results exist yet | 1500 |
| X.3.2–3.3 | `cd_ℓ R(A) = dim A` for strict localizations | partial: `≤` for schemes locally of finite type over a field (`StrictLocalizationOverField`; it does not use 3.3) | `≥` (needs 2.5); schemes over a discrete valuation ring; 3.3 | 900 |
| X.4.2 | `cd_ℓ k(y) ≤ n - 2c` gives `cd_ℓ X ≤ n` | proved as in SGA, every `ℓ`, with the last sentence and SGA's (ii) `cd_ℓ R(A) ≤ dim A` (`subsingleton_sheafH_of_codimension_of_dimension` in `BoundByRationalFunctions`; sga4-30). For `ℓ` invertible, also without (ii), with the last sentence (`subsingleton_sheafH_of_codimension_of_isUnit`; Gabber's bound from Stacks). 4.3 is proved, up to the difference in X.1 | nothing | 0 |
| X.4.4 | `cd_ℓ X ≤ cd_ℓ R(X) + dim X` | missing | needs 2.4 | 300 |
| X.4.5–4.6 | counterexamples | missing (precise claims) | all | 500 |
| X.5.1 | characteristic `p`: `cd_p X ≤ cdqc X + 1` | partial: `cd_p X ≤ dim X + 1` for `X` noetherian of finite dimension (`etaleCohomologicalDimensionAt_le_add_one` in X `CharacteristicPDimension`; sga4-31). Since `cdqc X ≤ dim X`, SGA's bound is sharper | `cdqc X` in place of `dim X`, and so the affine case `cd_p X ≤ 1`; it needs the Artin–Schreier sequence `0 → j_!(ℤ/p) → J → J → 0` for an ideal sheaf `J` (Stacks has it only for `𝒪_X`); `X` of infinite dimension | 300 |
| X.6.1–6.2 | schemes of finite type over `ℤ` | missing | `cd` of number fields (class field theory) | 5000 |

## XI (classical comparison, smooth schemes)

7 numbered statements. Proved: 3.1–3.3, 4.3 (i), 4.3 (ii) for separated targets, 4.3 (iii), 4.4 (ii), 4.4 (iii), 4.5.
4.3 (ii) is false as printed: take `X = 𝔸¹`, and as target `𝔸¹` with every positive integer doubled. SGA's proof takes
the target affine, which is not allowed.
4.4–4.5 say `R^q ε_* F = 0` as: classes vanish on étale neighbourhoods. Schemes are in universe 0.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XI.2.1 | general linear sections cut the smooth part transversally | missing | Stacks has one case (`exists_cutGood`), `k` algebraically closed | 800 |
| XI.3.1 | the embedding is unique | false as printed if `S` is not reduced (checked by hand): let `S = Spec k[ε]`, `X` the affine line over `S`, `X̄` the projective line. Compose the embedding with the automorphism `x ↦ x + ε x³` of `X`. It does not extend to `X̄`. For `S` reduced it looks true: missing | uniqueness for `S` reduced; no simple proof known: the closure of the graph in `X̄ ×_S X̄'` | 250 |
| XI.4.0–4.2 | the site `X_cl` and `ε : X_cl → X_ét` | partial: étale maps give local homeomorphisms (`isLocalHomeomorph_map_of_etale`, SGA 1 XII); `ε_*` and `ε^*` exist in Weil and are used in 4.4 | the site `X_cl`; (4.1) | 250 |
| XI.4.4 (i) | locally constant sheaves agree | partial: sheaves of sets, as finite coverings of `X(ℂ)`; `M → ε_* M` is an isomorphism (constant `M`) | finite coverings as sheaves of sections; the equivalence is `ε^*` | 350 |
| XI.4.6 | Serre's variant with homotopy groups | missing (precise claims) | `π_n` of good neighbourhoods; `π_1` is built from free groups | 800 |

## XII (proper base change)

31 numbered statements. 5.3, 5.3 bis, 5.4, 5.5, 5.7, 5.8, 5.9, 5.9 bis, 6.4, 6.6 (i), (ii) and 8.2 proved; 3.1, 3.2, 4.4, 5.1, 5.2 and 6.5 in part. (The `p`-torsion parts of 5.3 and 5.3 bis, as in SGA: `isZero_sheafFiber_etaleHigherDirectImage_of_charP`, `isZero_etaleHigherDirectImage_of_isProper_of_charP` in XII `PTorsionVanishing`, sga4-32. A `p`-torsion sheaf is `IsTorsionFor {p}`, IX.1.1.)

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XII.3.1 | exact sequence of `f_*` and `R¹f_*` for `F ⊂ G` | partial: proved on global sections, on any site, for any subgroup `F` | the form with sheaves on `Y` | 150 |
| XII.3.2–3.3 | low-degree Leray sequence; `H¹` can be killed | partial: 3.2 in terms of torsors; 3.3 for every sheaf of groups, with `H¹(X', G)` and the sheaf `R¹f_* G` (`exists_embedding_subsingleton_H1`, `subsingleton_etaleR1Pushforward` in `GodementEmbedding`) | 3.2 with the sheaf `R¹f_* F`; the last sentence of 3.3 (`G` a sheaf of ind-`L`-groups, for `F` constructible) | 200 |
| XII.2 | `R¹f_* ℤ` against `H¹` of a fibre with a node | missing (an example section without numbers) | the counterexample | 250 |
| XII.4.2–4.4 | base change maps `φ^q` and their composition; closed immersions (4.3) | partial: sets; `φ¹` for groups exists (`IsDirectImageR1.existsUnique_baseChange`, SGA 1 XIII) | cheap for derived form: Stacks 0F6X; derived map = `φ^q`; composition of the `φ¹`; 4.3 | 400 |
| XII.5.1 (ii), 5.2 (ii) | `φ¹` for sheaves of groups | partial: 5.1 (ii) for ind-finite groups, with the sheaf `R¹f_* F` (`exists_isInverseImage_baseChangeR1_of_isProper` in `ProperBaseChangeGroupSheaf`); in terms of torsors and étale neighbourhoods, injective for any group | the injectivity for any group, as a statement about the sheaf; 5.2 (ii) with stalks | 100 |
| XII.5.6 | the case of constant `F`: open and closed subsets | slip in wording, proved in the right form; the counterexample is proved too (`ConnectedComponentsCriterion`) | nothing. The set of values must be finite, or `X₀` compact (as it is in 5.5). Counterexample, for spaces: the natural numbers in their Stone–Čech compactification, with values in `ℕ` | 0 |
| XII.5.11 | variant with Giraud's `H²` | missing (a precise claim about gerbes) | gerbes | 1000 |
| XII.6.1–6.3 | reduction to strict localizations; maps of δ-functors | partial: 6.2 for functors to abelian groups; 6.3 (ii) for objects in place of complexes (`DeltaFunctorComparison`) | 6.1; 6.3 for complexes; 6.2 for functors to any abelian category | 300 |
| XII.6.5 (i) (rest), 6.7, 6.12, 6.13 | torsors and coverings: fully faithful functors; variants; henselian pairs | partial: torsors, injectivity on classes; 6.13 for affine henselian pairs, abelian sheaves and étale coverings (Stacks `etaleCohomologyRestrictionMap_bijective_of_henselianPair`, `isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianPair`) | full faithfulness; 6.7; 6.12; groups in 6.13 | 400 |
| XII.6.5–6.6, 6.8–6.11 | criteria, descent and transitivity lemmas | partial: 6.6 (i), (ii); in 6.5 (i), the injectivity on `H¹`; the algebra of 6.6 (iii) (`exists_app_eq_of_mono`) | the criteria with finite morphisms in 6.5; in 6.6 (iii), that the maps `H^i(X, F) → H^i(Y, h^* F)` are a map of δ-functors; 6.8–6.11. Not needed any more for 5.1 | 950 |
| XII.7.1, 8.1, 8.3–8.5 | Chow's lemma; last reductions | partial: 7.1 if `X` has finitely many irreducible components (in XVII, file `ChowLemma`) | 7.1 in general; 8.x not needed for (i), (iii) | 400 |
| XII.8.6 | `Pic X → Pic X₀` surjective, relative dimension ≤ 1 | missing | see XIII.3.2 | 100 |

## XIII (proper base change, end)

12 numbered statements. 1.1 and 2.1 proved (more generally, by another route).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XIII.1.2–1.4, 1.6 | étale algebras on a projective flat `X` form a scheme, sometimes smooth | missing | Quot schemes; not needed any more for 1.1 | 3000 |
| XIII.1.5 | when the scheme `Z` of 1.3 is smooth at a point | partial: étale algebras lift in one way (`etaleBaseChange_isEquivalence`, SGA 1 I `EtaleSiteInvariance`) | the test for smoothness, with an obstruction in `H¹`; needs `Z` | 300 |
| XIII.2.2 | embed `X` in a flat projective `Z` of the same dimension | missing | all; not needed any more for 2.1 | 400 |
| XIII.2.3, 2.4 | étale coverings extend from `X ⊂ Z`, `dim Z ≤ 1`; coverings of `X ∪ Y` are triples | missing. Tool: descent of étale coverings along proper surjective maps (`isEquivalence_fetComparison_of_isProper`, SGA 1 IX) | the gluing argument | 300 |
| XIII.3.1–3.2 | lift Cartier divisors and line bundles from the closed fibre | missing | all (EGA IV 21.9.12) | 2000 |

## XIV (finiteness; affine Lefschetz)

23 numbered statements. 1.2, 3.1, 3.2, 3.3 and 4.1 proved; 1.1 proved for sets over any base, with SGA's definition of constructible (`isConstructibleSheaf_etalePushforward_of_isProper_of_forall_affineOpens`, XIV `ConstructibleDirectImageAnyBase`, sga4-35), and for modules over any base (`isConstructibleEtaleModule_rightDerived_directImage_of_isProper_anyBase`, XIV `ConstructibleModulesAnyBase`, sga4-36); 2.3 in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XIV.1.1, modules | `R^q f_* F` constructible, `f` proper | partial: `A` a constant commutative noetherian ring, `F` torsion, any base (`isConstructibleEtaleModule_rightDerived_directImage_of_isProper_anyBase`; restriction to an open set of the base: `nonempty_etaleModuleRestriction_rightDerived_iso_of_isProper`) | non-commutative `A`; a sheaf of rings | 250 |
| XIV.1.1, groups | `R¹f_* F` constructible | partial: the fibres of `R¹f_* C` are finite, for `f` proper with connected geometric fibres and `C` a finite group (`finite_fibre_directImageR1_of_isProper`); constructible if `f` is proper and smooth, the base is locally noetherian, and `F` is locally constant, with finite values whose orders are invertible (`isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup`, SGA 1 XIII, with `U = X`); over any base, if `f` is proper and smooth and `F` is a constant finite group whose order is invertible on the base (`isLocallyConstantFiniteSheaf_directImageR1_of_isProper_of_smooth`, SGA 1 XIII `ProperSmoothAnyBase`) | any constructible group and any proper `f`: the rest is new | 1300 |
| XIV.1.3 | false without `f` proper (`ℤ/p` on `𝔸¹`) | partial: `π₁(𝔸¹)` has infinitely many maps to `ℤ/p` (`infinite_continuousMonoidHom_aut_fiberFunctor`, SGA 1 XIII) | the first example (the inclusion of `𝔸¹` in `ℙ¹`). The second is proved, `k` algebraically closed: `R¹f_*(ℤ/p)` is not constructible (`NotConstructible`) | 100 |
| XIV.1.11 | 1.1 for complexes, and over a sheaf of rings | partial: complexes, constant ring (XVII 5.3.6) | a sheaf of rings | 200 |
| XIV.1.4, 1.6–1.10 | steps of the proof of 1.1 | missing | only needed for groups | 1000 |
| XIV.2.1–2.4 | the dimension functions `d`, `δ` | partial: `d(x)` = transcendence degree; `δ(x)` is `pointDelta` (SGA 2 XIV `DimensionFunction`) | `δ(F)`; 2.3, 2.4 | 300 |
| XIV.3.4 | 3.1 over a strict localization | missing | Stacks has `F'` coming from `X`; any `F'` through limits | 700 |
| XIV.3.5, 4.3 | `cd U ≤ d` for an affine open `U` | missing | follows from 3.4 | 200 |
| XIV.4.2, 4.4–4.5 | steps of the proof of 3.1 | missing (4.1 is a special case of 3.1, which is proved) | not needed any more | 400 |
| XIV.3.6 | conjecture for excellent schemes | remark | — | — |

## XV (acyclic morphisms)

31 numbered statements. About 5 proved (1.2; 1.11 as a definition in degrees 0 and 1; 2.3; 2.4; 4.1 for finite presentation); 1.3, 1.6, 1.9, 1.10, 1.14, 1.15, 1.16, 2.1 and 2.2 (all of both for sets and groups), 2.5, 2.6, 3.1, 3.2, 3.3 and 4.2 in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XV.1.1, 1.3–1.5 | `(-1)`- and `0`-acyclic morphisms | partial: `0`-acyclic schemes; `0`-acyclic morphisms (`IsZeroAcyclic`); flat quasi-compact morphisms with connected geometric fibres are `0`-acyclic (`isZeroAcyclic_of_connected_fibres`); 1.5, first sentence (`etaleUnitApp_injective`, SGA 1 XIII); 1.4 on `X` and `Y` themselves (`injective_H1_etalePullback`, XII) | 1.1; 1.4 for étale and quasi-finite `Y'`; the converse in 1.5 | 350 |
| XV.1.8 a) | finitely presented `Y'` are enough to test "universally" | missing | limits | 250 |
| XV.1.6–1.9.1 | `n`-acyclic and `1`-aspherical morphisms | partial: `1`-aspherical schemes; `1`-aspherical morphisms, defined by 1.6 (ii) (`IsOneAsphericalMorphism`); 1.9 (i) for groups (`isOneAsphericalMorphism_comp_iff`) | the equivalences of 1.6; `n`-acyclic morphisms; 1.9 (ii), 1.9.1 (limits) | 1300 |
| XV.1.10–1.11 | local acyclicity, four equivalent forms | partial: degree 0, flat `g`; for groups and `q = 1`, (i) gives base change, if `g` is flat and `L` is invertible (`isInverseImage_baseChangeR1`, XVI) | the other implications; degrees ≥ 2; the text after 1.11 (constant sheaves are enough) | 1500 |
| XV.1.12–1.13 | closed points suffice; composition; limits | partial: 1.13 (i) for `g` étale (`IsLocallyAcyclicFor.comp_etale`, `Foundations/Etale/LocalAcyclicity`) | 1.12; 1.13 (i) for any `g`; 1.13 (ii) | 450 |
| XV.1.14 | flat morphisms are locally `(-1)`-acyclic | remark; proved: the example about flat morphisms (`FlatMorphisms`); universally open morphisms are universally locally `(-1)`-acyclic, over any base (`UniversallyOpenMorphisms`). The converse, over any base, for `f` locally of finite presentation and *universally* locally `(-1)`-acyclic: `f` is universally open (`universallyOpen_of_isUniversallyLocallyAcyclicFor_nonempty` in `UniversallyOpenConverse`, sga4-32; Milnor fibres not empty give lifts of generizations, then Stacks 01U1) | SGA's stronger converse: `f` only locally `(-1)`-acyclic, `S` locally noetherian (EGA IV 14.4.9) | 150 |
| XV.1.15–1.18 | acyclic = locally acyclic and fibres acyclic | partial: 1.15 for sheaves of sets and flat `f` (`isInverseImage_pushMap_of_isLocallyZeroAcyclic`, SGA 1 XIII); 1.15 for groups: a class comes from `Y` if it is trivial on the fibres, for flat `g` and a quasi-compact, quasi-separated base (`exists_torsor_of_trivial_fibres`, SGA 1 XIII); 1.16 for sheaves of groups and flat `f`, from the geometric fibres to the morphism (`isOneAsphericalMorphism_of_isOneAspherical_fibres`) | 1.16 for groups: the other direction; algebraic geometric points are enough if the primes of `L` are invertible (`exists_algebraicPoint_factor` and XVI.1.6). Degrees ≥ 2: Leray and limit arguments | 1600 |
| XV.2.1, abelian | smooth morphisms are locally acyclic | partial: Stacks' derived form | translation to Milnor fibres | 600 |
| XV.2.1, groups | smooth morphisms are locally `1`-aspherical | proved, for every base change (`isUniversallyLocallyOneAspherical_of_smooth`; `localAsphericitySmoothStatement` in SGA 1 XIII), with another proof than SGA's. Sets: `isUniversallyLocallyZeroAcyclic_of_smooth`. The fibres at all geometric points, algebraic or not: `isOneAspherical_milnorFibre_of_isLocallyOneAspherical` | nothing | 0 |
| XV.2.2 | `𝔸^m_Y → Y` is acyclic and `1`-aspherical | partial: proved for sheaves of sets and of groups, over any `Y` (`isOneAsphericalMorphism_affineSpace`) | abelian sheaves in all degrees | 200 |
| XV.2.3–2.4 | the ring `A{t}`; `A'{t} = A' ⊗ A{t}` for `A'` finite | proved for a local ring `A'`, integral over any local ring `A` (`HenselizedPolynomial.bijective_tensorMap`, `baseChangeEquiv`); universal property of `A{t}`; the last sentence of 2.4 | nothing. (In SGA `A'` is a finite product of such rings) | 0 |
| XV.2.5–2.6, 3.1–3.3 | fibres of `Spec A{t}` have no prime-to-`p` coverings | partial: 2.5 and 2.6 proved for a strictly henselian `A`, without "excellent", and for any smooth morphism instead of `𝔸¹` (`isOneAspherical_milnorFibre`, `isOneAspherical_geometricFibre`); a form of 3.1 without Abhyankar's lemma (`exists_normalization_etale_away`); 3.2 and a form of 3.3, without "excellent", but with the hypothesis "étale in codimension one" (`SplitAlongHypersurface`) | `A` henselian, not strictly; `A{t}` as a ring; "étale in codimension one" for excellent `B` (a count of dimensions), which 3.2 needs; 3.4 | 300 |
| XV.4.1 | flat with separable fibres: locally `0`-acyclic | partial: finite presentation | locally noetherian case (EGA IV 18.9.8) | 800 |
| XV.4.2 | any `X → Y`, `Y` discrete | partial: locally; universally for `X` of finite type over a field (`isUniversallyLocallyZeroAcyclic_of_field`, SGA 1 XIII) | any `X` (limits); any discrete `Y` | 200 |
| XV.4.3 | such `g` give effective descent of étale sheaves | missing | 4.1 and VIII.9.4 | 250 |
| XV.4.4 a), c) | a) VIII 9.4 d); c) 4.2 in higher degrees, in characteristic 0 | partial: c) for groups in degree 1, `X` of finite type over a field, if desingularization exists (`isUniversallyLocallyOneAspherical_of_field`, SGA 1 XIII) | a) is not checked; c) in general | 300 |

## XVI (smooth base change, purity, comparison)

34 numbered statements. 1.2 and 1.6 proved (1.6 for abelian sheaves on any `X`, sga4-29); 1.7, the counterexample, is proved for `π₁(𝔸¹)` (`not_bijective_etaleFundamentalGroup_map_affineLine`, SGA 1 XIII); 3.2 proved (for a quasi-compact open set; any open set is open); 1.1, 1.4, 1.5, 2.2–2.5, 3.2.1, 3.2.2, 3.3, 3.4, 3.5 and 3.7 in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XVI.1.1, 1.4 | base change along a locally acyclic `g` | partial: degree 0, flat `g`; groups, `q = 1`, for flat `g` and primes which are invertible on `Y` (`isInverseImage_baseChangeR1`, with the sheaf `R¹f_* F`; `exists_torsor_near`, near a geometric point), and the injectivity 1.4 a) for any group (`injective_baseChangeR1`, `exists_iso_near`) | degrees ≥ 2; `g` not flat; 1.4 a), first half (`φ⁰` is injective if `g` is only `(-1)`-acyclic) | 2100 |
| XVI.1.2, 1.6, groups | `q = 1` for ind-`L`-groups | proved. 1.6: any scheme over `k` (`bijective_H1_of_isSepClosed`; `q = 0`: `restrictsBijectively_of_isSepClosed`). 1.2: with the sheaf `R¹f_* F` (`isInverseImage_baseChangeR1_of_smooth`), on the stalks (`bijective_H1_strictLocalization_of_smooth`) and with étale neighbourhoods (`exists_torsor_near_of_smooth`, `exists_iso_near`) | nothing | 0 |
| XVI.1.6, abelian | same cohomology over a larger separably closed field | proved for sheaves, any scheme `X` over `k`, with `Sheaf.H` (`bijective_sheafH_of_isSepClosed` in `FieldInvarianceSheaves`; sga4-29). Also `F = p_* p^* F` and `R^q p_* p^* F = 0` for `q ≥ 1`. For complexes: `FieldInvarianceAnyScheme` | nothing | 0 |
| XVI.1.5 | `Spec K → Spec k` is locally acyclic | partial: for sets and groups. Second half (`k`, `K` separably closed): `isOneAsphericalMorphism_fieldExtension`. First half, after any base change, for perfect `k`: `isUniversallyLocallyOneAspherical_of_perfectField` | first half for `k` not perfect; abelian sheaves in degrees ≥ 2 | 300 |
| XVI.2.1, 2.3 | `f` proper, locally acyclic: `R^q f_* F` locally constant | partial: 2.3 for complexes, or `f` smooth; 2.3 for sets and for groups (`q = 0`, `1`), and 2.1 for them if `R^q f_* F` is constructible (`ProperLocallyAcyclicGroups`, from SGA 1 XIII 1.14) | 2.1 by degrees `≤ n`; that `R^q f_* F` is constructible (XIV.1.1) for groups (misprint in 2.3: `1` for `n`) | 350 |
| XVI.2.2 | proper smooth: `R^q f_* F` locally constant | partial: modules; for sets, the specialization maps of `f_* F` are bijective. For groups and `q = 1`: the specialization maps of `R¹f_* F` are bijective, for every locally constant `F` (`isConstantAlongSpecializations_directImageR1_of_smooth`); `R¹f_* F` is locally constant if it is constructible; for a locally constant sheaf of finite groups of invertible orders and a locally noetherian base, `R¹f_* F` is locally constant with finite values (`isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup`, SGA 1 XIII, with `U = X`). Slip in wording: SGA forgets "`F` locally constant", which 2.1 says | constructibility of `f_* F` in the universe of 2.3; `R¹f_* F` constructible for other groups and bases (XIV.1.1) | 500 |
| XVI.2.4–2.5 | normal base; all fibres have the same cohomology | partial: 2.4 for sets (`restrictsBijectively_generic`, SGA 1 XIII), and for finite `L`-groups over an affine base (`exists_torsor_generic`, SGA 1 XIII; this is the surjectivity for `q = 1`); 2.5 for `f` smooth | 2.4 in degrees ≥ 2, for ind-`L`-groups, and over any base; 2.5 for locally acyclic `f` | 350 |
| XVI.3.2.1–3.2.2 | étale coverings of `X` and of `U`, `U` dense in fibres | partial: 3.2.1 proved for `j` quasi-compact, with the sentence on `H¹` for locally constant finite groups (`full_faithful_fEtPullback_of_dense_fibres`, `nonempty_iso_of_etaleRestrictTorsor_iso`); in 3.2.2, that (ii) gives (i), the form "fully faithful" | any `j`; the other parts of 3.2.2 | 200 |
| XVI.3.3–3.4 | étale coverings extend across codimension 2 | partial: 3.3 (an equivalence) for a noetherian base which has a finite surjective normal covering, for example an excellent base; `X` connected and quasi-compact (`isEquivalence_fEtPullback_of_codim_two`); 3.4 for a locally constant sheaf of finite groups on `U`, over such a base (`exists_section_of_torsor_of_codim_two`) | any base: pass to a limit of bases of finite type over `ℤ`, with the codimension condition; 3.4 for other sheaves | 500 |
| XVI.3.5, 3.5.1 | relative Abhyankar lemma | partial: on strict localizations, over every base (`relativeAbhyankarStatement`), with uniqueness (`existsUnique_iso_kummer`), SGA 1 XIII. Global form, for `n > 0` invertible on `X` (SGA: prime to the residue characteristics of `Y`): uniqueness, as restriction `FEt X' ⥤ FEt U'` fully faithful (`full_faithful_fEtPullback_rootCoverOpen`); `X' = X[z]/(zⁿ - t)` smooth over `S` (`smooth_rootCoverMap_comp`); `U'` dense in the fibres of `X'` (`dense_fiberι_rootCoverOpen`), all in XVI `AbhyankarCover*` (sga4-38) | global existence: (a) `V'` trivial over the part over `U'` of the strict localizations of `X'` at points of `Y'`, at level exactly `n` (SGA 1 XIII 5.6.1 gives some level, `KummerLevel` the lcm of the `d ≤ n` prime to `p`; level `n` needs the torsor structure of `V`: the Kummer group acts on sections commuting with `G`, so orbits have size dividing `n`); (b) descent: `exists_fEt_of_hasSections` wants `V'` Galois and `U'` connected, so a version for any covering is needed; `n` only prime to the residue characteristics of `Y` (glue with `V'` over `U'`); 3.5.1 | 400 |
| XVI.3.6 | `R¹j_* j^*F` in codimension 1, groups | partial: the tame sheaf `R¹_tame j_* F` is constructible, over every base (`isEtaleLocallyConstructible_tameR1Sheaf`, SGA 1 XIII) | that it is `R¹j_* F`, and its description as `F_Y` up to inner automorphisms | 600 |
| XVI.3.1, 3.7–3.8.1, 3.10 | smooth pairs; cohomological purity over any base | partial: 3.7 over algebraically closed `k`, `ℤ/ℓ`; the vanishing in degrees `q < 2c` over any base (`hasEtaleDepthComplex_of_smooth_pair`, SGA 2 XIV) | degrees `≥ 2c` over a general base; base change; twist by `μ_n` | 3000 |
| XVI.3.9 | absolute purity over a perfect field | partial: `k` algebraically closed; the vanishing in degrees `q < 2c` over any field (`hasSchemeEtaleDepth_of_codim`, SGA 2 XIV) | degrees `≥ 2c`, from 3.7 by base change to the algebraic closure | 350 |
| XVI.4.1–4.6 | Artin comparison | missing | cheap for `X` projective over `ℂ`: Weil `pc_of_isProjective`; general case needs resolution | 5000 |
| XVI.5.1–5.3 | finiteness in characteristic 0; smooth `X`, locally constant `F` | partial: 5.2 for groups and `q = 1`, `F` tame on the complement of a normal crossings divisor in a proper smooth scheme over an algebraically closed field (`finite_H1_of_isNormalCrossingsSupport`, SGA 1 XIII) | 5.1 and 5.3 need resolution; 5.2 needs XI.3.3 and 3.7; curves: Stacks 03SD | 5000 |

## XVII (cohomology with proper supports)

133 numbered statements (11 theorems, 57 propositions, 38 lemmas, 7 corollaries, 20 definitions): about 16 proved
(3.2.1, 3.2.2, 5.2.3, 5.2.4, 5.2.6, 5.2.8, 5.2.8.1, 5.2.9, 5.2.10, 5.3.6, 5.3.8, 5.4.3, 5.5.23, 6.2.3, 6.2.5; 5.1.17 is defined), 12 in part. Everything proved is for a constant ring `Λ`; SGA has a sheaf of rings. In 5.1.17, 5.2.4, 5.2.7 (iii), 5.2.8.1, 5.2.9, 5.2.10, 5.3.6 and 5.4 the ring is also commutative. In 5.2.8.1 the sheaves are killed by one integer. 5.2.3, 5.2.4 and 5.2.6 are without the bimodule complex `L`, see the row 4.3.1.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.1.1–1.1.16 | exact functors, signs, multiple complexes, truncations | partial: 1.1.1 (mathlib `trianglehOfDegreewiseSplit_distinguished`); 1.1.13, 1.1.14 (mathlib `quasiIsoAt_ιTruncLE`, `quasiIsoAt_πTruncGE`) | many-variable sign rules 1.1.6–1.1.9; the rest of 1.1.3–1.1.12 | 350 |
| 1.2.1–1.2.10 | derived functors object by object; finite dimension | partial, all in Stacks: 1.2.2.1, 1.2.7 (`hasDerivedFunctors_of_enough_acyclic_objects`), 1.2.4 (`definedAtR_big_iff_plus`), part of 1.2.2, 1.2.6, 1.2.10 | several variables; 1.2.6 without "the derived functor exists"; 1.2.10 without enough injectives | 250 |
| 2.1.1–2.4.3 | triangulated categories over a base; trivial duality 2.3.7 | missing | everything over a base; one map: Stacks `derivedAdjunction` | 2000 |
| 3.2.3, 3.2.6, 3.2.7 | the category `(S)`; pairs and triples compactify | partial: 3.2.3 (iii) and 3.2.6 (i) for one map (`hasCompactification_of_isSeparated`), 3.2.6 (ii) (3.2.2 is proved, target as base) | the category `(S)`; pairs and triples; 3.2.7 | 150 |
| 3.3.2, 3.3.4 | gluing functors for open immersions and proper maps | missing | the abstract lemma (Stacks proves 5.1.8 without it) | 900 |
| 4.1.1–4.1.10 | flat sheaves, derived tensor product, Tor-dimension | partial, commutative rings, in Stacks: 03EY, 03EX, `derivedTensorProduct`, `HasTorAmplitude` | any rings; 4.1.1 (ii) for `f ≠ id`; 4.1.10 | 250 |
| 4.2.1–4.2.13 | conservative families of points; Godement resolutions from points | partial: 4.2.8 (iii) for `f = id`, commutative rings (Stacks `hasTorAmplitude_of_forall_derivedModuleFiber_family`) | the link of 4.2.1 with mathlib's definition; étale sites (Stacks has topological spaces) | 800 |
| 4.3.1, 4.3.2 | proper base change, tensored with a bimodule complex `L` | partial: without `L`, constant commutative ring | add `L` | 200 |
| 5.1.1–5.1.3, 5.1.6 | `j_!`: first properties, base change, adjunction; `j_! Rg_* = Rf_* j_!` | partial: modules on sites (Stacks `extensionByZero_exact`, `derivedAdjunction`); 5.1.2 the isomorphism, étale sheaves, `j` étale; 5.1.6 on `D⁺` | pointed sets, groups, any topos; in 5.1.2 the square with `j_*` and uniqueness; unbounded complexes in 5.1.6 | 200 |
| 5.1.16 | the triangle of an open and a closed part | partial: a triangle exists (`exists_distTriang_derivedLowerShriekUnbounded_openClosed`) | its maps; the long exact sequence | 100 |
| 5.1.8, 5.1.13, 5.1.14 | `Rf_!` exists, is unique, respects composition | partial: on `D(X)` for a torsion ring: independence, composition; associativity on `D⁺_tors` | uniqueness; associativity on `D(X)`; one packaged pseudofunctor | 350 |
| 5.1.8.1 | spectral sequence of a composite | partial: `RΓ_c(U, K) = RΓ_c(S, Rf_! K)` over a field (5.1.17 is proved) | the spectral sequence, any base | 120 |
| 5.1.7, 5.1.15 | sheaf of torsion rings on the base | missing | all of 5.1–5.3 again, for sheaves of rings | 3000 |
| 5.1.11, 5.1.12, 5.2.7 (i), 5.3.7 | `f_!` for pointed sets, `R¹f_!` for groups | missing | the whole non-abelian version | 1200 |
| 5.2.5 | base change map: two base changes in a row | missing (5.2.3, 5.2.4 are proved on `D⁺_tors`) | by hand | 100 |
| 5.2.11, 5.2.12 | `Rf_*` on a site keeps Tor-dimension `≤ d`; without "noetherian"; a counterexample | missing (5.2.10 is proved, `Λ` constant) | new | 500 |
| 5.3.1–5.3.5 | over `ℂ`, étale and classical `Rf_!` agree | missing | proper maps stay proper over `ℂ` (5.3.1); classical direct images; XVI 4.1 | 3000 |
| 5.3.6 | constructibility, `A` left noetherian | partial: `A` commutative | noncommutative `A` | 300 |
| 5.4.2–5.4.4 | Künneth formula for `Rf_!` | partial: 5.4.2 and 5.4.3, `Λ` constant and commutative. The arrow is defined by adjunction, and is an isomorphism. 5.4.4: an isomorphism exists, for a family with a chosen order (`KunnethFamily`) | 5.4.2.1 as part of the arrow; 5.4.1.5; 5.4.2: the arrow does not depend on the compactification; 5.4.3.2 (base change), 5.4.3.5; in 5.4.4, that the isomorphism does not depend on the order | 500 |
| 5.5.24 | isomorphisms in `D⁻(A)` seen at residue fields | partial: 5.5.23 and 5.5.24 are proved for complexes given by flat modules, `A` noetherian | the link with `D⁻(A)` | 60 |
| 5.5.1–5.5.35 (rest) | symmetric Künneth 5.5.21 | missing | derived `Γⁿ`, symmetric powers of schemes, the whole proof | 6000 |
| 5.5.36 | `p`-linear maps and divided powers | false as printed (`k = 𝔽₃`, `K = 0`, `L = k`, `F = 2`, `n = 2`); true for `k` algebraically closed, the only case SGA uses. 5.5.37 has the same slip; its correction is proved | derived `Γⁿ` | 400 |
| 6.1.1–6.1.4 | `f_!` as sections with proper support; exactness, composition | partial: 6.1.2, 6.1.3 (existence, with the square), 6.1.4 (ii), abelian sheaves, on the bounded site; 6.1.1 (i), and 6.1.4 (iii) for quasi-finite maps (Stacks `isClosed_image_of_isProperOver`, `fShriekBaseChangeNatIso`) | the rest of 6.1.1; uniqueness in 6.1.3; 6.1.4 (i), and (iii) in general; 6.1.6 (`Rf_!` does not derive `f_!`); pointed sets | 300 |
| 6.2.2–6.2.11 | trace for flat quasi-finite or weighted maps; étale case | partial, on the bounded site: 6.2.3 and 6.2.5, with existence and uniqueness; 6.2.11. On mathlib's site: 6.2.9 (i) (`ExtraordinaryCech`; its arrows are given by a formula, not compared with the traces of 6.2.7.2) | 6.2.2; 6.2.3.1 (disjoint unions); 6.2.7 (the trace `Rf_! u^* K → Rg_! K`; Stacks has it over a field); 6.2.9 (ii), 6.2.10; 6.2.6: the Stacks weight `exists_weighting_weightedTrace_of_isGeometricallyUnibranch` is another one. It counts geometric points over the generic point, SGA takes the rank. They differ for Frobenius | 400 |
| 6.3.1–6.3.31 | traces for `𝔾_m`-like coefficients; trace of a torsor | missing | symmetric powers and norms of schemes; all of it | 4000 |
| 7.0.3–7.3.7 | `Rf_!` without a compactification; Chow's lemma 7.0.6 | partial: 7.0.6 (i), (iii); 7.0.6 (ii) if `X` has finitely many irreducible components. 7.2.1, 7.2.2, 7.2.4 (without `L`), 7.3.7 follow by Nagata from 5.2.6–5.2.10, for a constant commutative torsion ring | 7.0.6 (ii) in general; a sheaf of rings; the rest is not needed after Nagata | 1500 |

## XVIII (global duality)

67 numbered statements (7 theorems, 13 propositions, 35 lemmas, 7 corollaries, 5 definitions): 14 proved
(1.6.8, 2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, where 2.1, 2.2 and 2.7 are for sheaves killed by one integer; 3.1.4, 3.1.6, 3.1.7, 3.1.10, 3.1.12.1, 3.1.12.3), 4 in part (new: 3.2.5 over a field); also parts of the unnumbered paragraphs 3.1.13, 3.1.14 and 3.2.6, and of Example 3.1.20 (3.1.20.2, 3.1.20.3). Constant ring `Λ` throughout.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.1.1 | the Tate twist `F(i)` | partial: only `μ_n` and one twist, in Stacks | the twist of a sheaf; it is exact, and commutes with `f^*` and `f_*` | 200 |
| 1.1.2–1.1.5 | trace for curves over an algebraically closed field | partial: 1.1.3 for a smooth connected curve with a given smooth completion (`H²_c(U, μ_n) ≅ ℤ/n`) | independence of the completion; change of `n` (1.1.3.6); multiplicities, several components, non-reduced curves; 1.1.4, 1.1.5. Stacks' `exists_linearEquiv_compactSupportSheafCohomology_two_coverCompactification` is only for curves over finite fields | 400 |
| 1.1.6–1.1.9 | trace for flat curves over any base | missing | gluing, base change; Stacks `topLowerShriekTrace` covers elementary fibrations over `k̄` | 2500 |
| 1.2.2–1.2.15 | torsors on a projective bundle | missing | all; Stacks has only torsors and line bundles | 3000 |
| 1.3.1–1.3.18 | integrating torsors along a curve | missing | all | 3000 |
| 1.4.2–1.4.24 | Picard stacks are two-term complexes | missing (of 1.4.24, only `Hom(ℤ^(F), G) = G(F)`, in Stacks) | all | 2500 |
| 1.5.1–1.5.15 (rest) | universal coefficient formula for curves | missing, except 1.5.7 (torsors on an affine space come from the base), proved as two bijections, on sections and on classes of torsors (`TorsorsOnAffineSpace`) | all; needs 1.3 and 1.4 | 2500 |
| 1.5.9 | sections on a fibre lift, `S` affine | false as printed: `S = Spec ℤ`, generic point, `X̄ = ℙ¹`, `Y = ∅`. A note in the new edition corrects it: `S` is local with closed point `s` | the corrected form; Serre vanishing | 300 |
| 1.6.1–1.6.5 | sections of `𝔾_m` equal to 1 on `Y`; generalized Picard group | missing | cheap for 1.6.1 with `Y` empty: Stacks `kummerSequence_shortExact_bigEtale`; Picard group is new | 800 |
| 1.6.6, 1.6.7, 1.6.9 | covers that kill `H¹_c` of a curve | missing | duality on open curves (Stacks `CurveOpenDuality`); spreading out over `S` | 1000 |
| 2.2 | `R^{2d}f_!` from a family of étale maps | proved in SGA's form, constant torsion ring, `S` quasi-compact and quasi-separated (`exact_topLowerShriek_etale_family` in `EtaleLowerShriek`). Slip in wording: the family must cover `X` (its proof uses XVII 6.2.9, which says "surjective") | any torsion sheaf `F`, not killed by one integer; that the arrows are those of XVII 6.2.7.2 | 80 |
| 2.8–2.13 | the trace `R^{2d}f_! f^*F(d) → F` (2.9) | missing, except two inputs: 2.13.1 without the twist is XVII 5.2.9 (`TraceOfTensor`, constant ring); 2.9 (Var 4) (I) is XVII 6.2.3 (normalization), proved. Stacks' `isIso_projectionFormulaMap_of_isSepClosed` (tagged 2.13) is the projection formula for `Rf_*`, not the trace | the trace itself; 2.8 (needs 1.1.6); Tate twists of sheaves; 2.10–2.12 | 4000 |
| 2.14, 2.14.2, 2.14.4 | locally, low degrees of `Rf_!` can be killed | missing | needs 1.6.9, 2.9; `lowerShriekLowDegreeInput` covers fibrations over `k̄` | 1500 |
| 3.1.1 | torsion sheaves are limits of constructible ones | partial: abelian sheaves and sets, in two parts (limit of constructibles; `Hom` commutes) | groups; the category of ind-objects | 200 |
| 3.1.2, 3.1.3, 3.1.4.8, 3.1.5 | explicit complexes for `Rf_!` and `Rf^!` | missing, but 3.1.4 is proved another way, and the adjoint of 3.1.5 exists (`isLeftAdjoint_derivedLowerShriekUnbounded`) | cheap for 3.1.3: 0F5Y; the resolutions; that `Rf^!` derives `f^!_•` | 600 |
| 3.1.9–3.1.11 (rest) | arrows between `RHom`; `Rf^!` and étale localization | partial: 3.1.9 for a constant commutative ring (Stacks `etaleLowerShriekHomNatTrans`, `sheafyTrace_eq`); 3.1.11 for `M = Λ` (3.1.12.3) | a sheaf of rings; 3.1.10.1 (from `etaleUpperShriekIso` and `etaleDerivedUpperShriekCompIso`); 3.1.10.3; 3.1.11.4 with `M` | 250 |
| 3.1.8 | quasi-finite `f`: `Rf^!` derives `f^!`; closed, étale cases | partial: (i) and (iii) on the bounded site, constant ring (abelian sheaves in (iii)). For `f` étale: `Rf_! = f_!` for every compactification, and `Rf^! = f^*` on all complexes, constant torsion ring, `S` quasi-compact and quasi-separated (`etaleLowerShriekIso`, `etaleUpperShriekIso` in `EtaleLowerShriek`) | (ii); in (i), the link between Stacks' `f_!` and `Rf_!` for `f` quasi-finite and not étale (Stacks 0GL8 has it for one finite compactification, on its own site); in (iii), that the adjunction arrow is the trace | 150 |
| 3.1.12, 3.1.12.2 | induction isomorphism; `RHom(f^*K, Rf^!L)` | missing (3.1.12.1 is proved, constant rings killed by an integer) | 3.1.12.2: projection map natural in `E`; 3.1.12: bimodules | 550 |
| 3.1.13, 3.1.14 | composition and base change for `Rf^!` | partial | three-fold composition on `D`; last paragraph of 3.1.14 | 350 |
| 3.1.15–3.1.20 | stalks of `Rf^!` by neighbourhoods; isomorphism test | partial: 3.1.15, the site of arrows `Γ(f)`, if `S` has finite limits and `f^*` keeps them (`ArrowSite`); 3.1.15.1, 3.1.15.4 and 3.1.20.2 (`K^! ≅ f^*`) with values in any category `A`, such as modules over a constant ring (`nonempty_arrowUpperShriekIso`, `ArrowSiteCoefficients`); 3.1.17 (i) for Example 3.1.18, in sheaf form on affine étale objects (`derivedUpperShriek_homology_affineEtale`, Stacks 0GLK), and at a geometric point `s`: the stalk of `ℋ^m(Rf^! K)` (on the affine étale site, and on `X_ét`) is the colimit of `Ext^m(K(U), K)` over the affine étale neighbourhoods of `s`, which are cofinal (`nonempty_derivedUpperShriek_homology_stalk_iso`, `…_stalkSmallEtale_iso`, `UpperShriekStalk`; the point is `Scheme.pointAffineEtale`, `Foundations/Etale/AffineEtalePoint`); 3.1.20.3 (`RK^! ≅ f^*` on `D⁺`) for modules over a constant ring (`nonempty_rightDerivedFunctorPlus_arrowUpperShriek_iso`, `ArrowUpperShriekDerived`) | 3.1.16, 3.1.19 in general (definitions); 3.1.17 (i) for a general `K`; 3.1.17 (ii): needs the spectral sequence of hyperext; 3.1.17 (iii): needs pro-objects of `Mod(S, 𝒜)` and (ii); 3.1.18.2 | 300 |
| 3.2.1–3.2.5 | Poincaré duality `Rf^! = f^*(d)[2d]`, `f` smooth | partial: 3.2.5 is proved for the base `Spec k` (`k` separably closed), for all complexes of `ℤ/n`-modules, bounded or not; `n` invertible, `X` noetherian, any compactification. `Rf^! ≅ f^*[2d]`, with a natural adjunction arrow (`PoincareDualityComplexes`) | that the arrow is SGA's trace (2.9); other rings killed by `n`; any base: needs 2.14, 3.1.17 | 1100 |
| 3.2.6 | duality over `k̄` for lisse `ℤ/n`-sheaves | partial: `k` separably closed, `n` invertible, `X` smooth noetherian (several components allowed), every sheaf `F` of `ℤ/n`-modules: `Ext^{2d - i}(F, ℤ/n)` is the dual of `H^i_c(X, F)` (`PoincareDualitySepClosed`). For `X` connected, every surjective linear form on `H^{2d}_c(X, ℤ/n)` can serve as trace (`TraceChoice`). The other direction, `H^i_c(X, F)` as the dual, is proved for `n` prime, `F` constructible, `X` irreducible (`ConstructibleDuality`) | `Ext^j(F, ℤ/n) = H^j(X, F^∨)` for lisse `F`; the twist; the link with `curveTrace` and with the class of a point | 250 |

## XIX (excellent schemes of equal characteristic)

29 numbered statements (8 theorems, 8 corollaries, 12 lemmas, 1 definition): 1.3 and 7.3 are proved; special cases of 3.2
and 6.1 are proved in XVI and XIV. SGA uses resolution of singularities. Popescu's theorem (07GC, proved in Stacks as
`Stacks.Smoothing.indSmooth_of_isRegularRingMap`) should replace it in §§1–4: regular rings become limits of smooth ones. Not checked in Lean.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.1 | cohomology of `A{x}[1/x]` | missing | purity for a smooth divisor over any base (XVI 3.7) | 800 |
| 1.2, 1.4, 1.5, 2.1–2.5 | purity for `A[1/x]`, `A` regular strictly local | missing | Popescu over `ℚ` or `𝔽_p`, limits (VII 5.7), XVI 3.7 over a field | 1500 |
| 3.1, 3.2 | purity for regular pairs of codimension `c` | partial: smooth pairs over `k̄`, `ℤ/ℓ`, Ext form (XVI 3.7) | 2.1 and induction on `c`; locally constant `F`; sheaf form | 1500 |
| 3.3, 3.4 | canonical isomorphism with the Tate twist `μ_n^{⊗c}` | missing | twists, local fundamental classes, uniqueness | 1500 |
| 4.1 | regular morphisms are locally acyclic | missing | Popescu, XV 2.1 and limits | 600 |
| 4.2, 4.3 | base change along a regular morphism | partial: smooth `g` (XVI 1.2) | cheap: Popescu 07GC, XVI 1.2 and limits VII 5.7 | 500 |
| 5.1, 5.2 | `R^q f_*` keeps constructible sheaves, `f` of finite type | partial: `f` proper (XIV 1.1) | resolution, or Gabber's method | 8000 |
| 6.1, 6.1 bis | affine `f`: `R^q f_* F = 0` in high degrees | partial: finite type over a field (XIV 3.1) | excellent base; Gabber's affine Lefschetz theorem | 6000 |
| 6.2, 6.3 | `cd_ℓ U` and `cd_ℓ R(A)` at most `cd_ℓ k + dim A` | missing | cheap weak form `2d − 1`: `isTorsionVanishingBound_opens_spec`, `fractionFieldVanishingBound`; sharp needs 6.1 | 500 |
| 6.3, 6.4 (rest) | 6.3: equality if `ℓ` is invertible; 6.4: `cd_ℓ X ≤ cd_ℓ R(X) + dim X`, so `≤ 2 cd_ℓ R(X)` | missing | 6.4 needs 6.3; lower bounds for the equality | 600 |
| 6.5–6.8, 7.1, 7.4, 7.5 | steps of the proof of 6.1 | missing | only useful with 6.1 | 2000 |
| 7.3 | power series that become `p`-th power series | proved, over a field of characteristic `p` (`PthPowerSeries`). SGA does not repeat "characteristic `p`", but 7.3.0 is about that case | nothing | 0 |
