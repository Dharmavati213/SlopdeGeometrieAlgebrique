---
updated: 2026-12-03
---

# SGA 4: what is not formalized yet

Made by sga4-3 on 2026-12-03. How it was made: a script listed every numbered statement in `translation/SGA4`
(all twenty exposés). Four reading agents went through these lists, one group of exposés each, and compared them
with `lean/SGA/SGA4/`, `docs/formalization.md`, the log entries of 2026-12-02 and 2026-12-03, and the Stacks
library. They did not run Lean. Counts and line numbers are guesses. Delete a row when the item is done.

One row per item, or per group of items about one subject. Items without a row are proved, up to the
differences named in their docstrings.

States: **partial: X** (only X is proved), **stated** (a `…Statement` in Lean, no proof), **missing** (nothing in
Lean), **remark** (text with no precise claim), **false as printed** (the row gives a counterexample), **slip in
wording** (a condition is left out that the text before or after makes clear), **misprint**.
"cheap:" means that mathlib or Stacks already has most of the proof, under the name or tag given.
"Lines" is a guess at the Lean still needed. "qc", "qs": quasi-compact, quasi-separated. "Site form": proved for
a site, not for a topos. Codes like 03AZ are Stacks tags.

## I (presheaves, limits, ind-objects)

162 numbered statements (131 in §§1–9, 31 in the appendix). About 42 are proved (new: 2.3.2–2.6, 3.3–3.6, 5.1, 5.4, 5.5, 6.2, 7.8) and 13 proved in part, all in §§1–8. §9 and the appendix: nothing.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 2.9, 3.2, 5.8, 5.9 | same results for every kind of algebraic structure | missing | a general notion of "structure given by finite limits" | 600 |
| 2.12 | limit over a large `I` is a kernel of products | partial: the limit exists | the formula with the products `i_α × i_β` | 80 |
| 5.2, 5.4 (4) | `u_!` is left exact, values in any `D` | partial: both categories small, `D` like sets or groups (5.1 is proved) | general `D`; large `C'` | 60 |
| 5.11–5.14 | slices `Ĉ/X`; functors fully faithful on slices | partial: equivalence of 5.11 | its formulas; 5.14 | 250 |
| 6.3 | four conditions on a family of functors are the same | slip in wording, proved in the right form | nothing. SGA leaves out "an arrow that is mono and epi is an isomorphism". Without it: `{0 < 1}` maps to a point by a faithful exact functor that is not conservative | 0 |
| 6.5, 6.5.2 | fibred categories with discrete fibres | missing | small proofs on `Functor.IsFibered` | 200 |
| 7.2 (iii) c), 7.3 (ii) | notions of "generating" agree, when families factor | partial: 7.2 and 7.3 (i) proved, with the first half of (iii) c) | second half of (iii) c); 7.3 (ii) | 60 |
| 7.4, 7.5, 7.5.2, 7.11 | generators see subobjects and quotients | partial: 7.4, 7.5, 7.7, 7.7.1, 7.10 without the counts; 7.4 (strict), 7.5, 7.10 for "by epimorphisms", which is what SGA's proofs use | bounds on cardinals; 7.5.2; 7.11 | 150 |
| 7.6, 7.12 | size bounds; cogenerators | partial: 7.12, abelian (7.8 is proved) | counting in 7.6; general 7.12 | 450 |
| 8.3.1, 8.3.4 | ind-representable functors are left exact | partial: `C` small with finite colimits | general `C` | 100 |
| 8.4.4, 8.5.2, 8.7.1–8.7.6 | `Ind(C)` is universal for filtered colimits | missing | cheap: Stacks `exists_extension_of_preservesFilteredColimits`; 8.7.5 by hand | 400 |
| 8.6.3–8.6.5, 8.9.7, 8.9.8 | `Ind(f)`: faithful, equivalence, exact | missing | define `Ind(f)` first; mathlib has none | 700 |
| 8.7.7, 8.8.2–8.8.5 | diagrams of ind-objects can share one index category | missing | everything; real combinatorics | 1500 |
| 8.9.1–8.9.5 | limits and colimits in `Ind(C)` | partial: `C` small for "abelian" | formulas 8.9.2, 8.9.3; larger `C` | 250 |
| 8.11.2–8.11.4 | ind-adjoint functors | missing | `Ind(f)` first | 350 |
| 8.12.2–8.12.8 | strict ind-representability; adjoint functor test | partial: 8.12.8 with extra `WellPowered`; 8.12.6 dually | 8.12.2, 8.12.4, 8.12.5; drop `WellPowered` | 500 |
| 8.13.2–8.13.4 | pro-representable = left exact and accessible | missing | 9.11 and 9.13 first | 400 |
| 9.1–9.26 | accessible functors; small filtrations; sections of fibred categories (9.22) | missing | everything; mathlib `IsCardinalAccessible` helps up to 9.11 | 4900 |
| Appendix | universes = sets `V_κ`, `κ` strongly inaccessible | missing | define universes in `ZFSet`; then Theorems 1 and 2 | 1200 |

## II (topologies and sheaves)

46 numbered statements: about 26 proved (new: 2.2, 2.3, 2.6, 4.3, 4.4, 4.4.4, 4.6, 5.5), 9 proved in part, 11 missing.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.3, 1.4 | a pretopology gives a topology | partial: all fibre products exist | cheap: mathlib `Precoverage` needs fewer fibre products | 60 |
| 3.0.2–3.0.4, 3.4 | sheafification on every `𝒰`-site | partial: small sites, or larger universe | a class for `𝒰`-sites; few covers suffice (3.0.4) | 600 |
| 3.1 | how `F → LF` and `R → X` fit together | missing | cheap: mathlib `Plus.toPlus_mk`, `Plus.exists_rep` (3.2 is proved) | 40 |
| 3.6 | sheafification commutes with change of universe | missing | redo Stacks `preservesSheafification_uliftFunctor` (abelian) for sets | 200 |
| 4.3 (2) | epimorphic families are universal effective | partial: for one epimorphism, so for a family through its sum (4.3 (1), (3), 4.5.1 and 4.8 are proved) | the form with families | 60 |
| 4.6.1, 4.6.2 | special cases of 4.6 | missing (4.6 is proved) | small proofs from `isSum_iff` | 80 |
| 4.6.3–4.7 | disjoint sums and quotients for the canonical topology | missing | 4.3 (3) and 4.6 first | 300 |
| 4.10–4.12 | few generators, subobjects, quotients | partial: 4.10 for all `X ∈ C` | cheap: Stacks `Sheaf.locallySmall_of_small`, `SheafWellPowered.wellPowered` | 120 |
| 5.1, 5.4 | covering morphisms; a topology on `Ĉ` | missing | 5.1 as an equivalence; build 5.4 | 350 |
| 6.3.1, 6.4, 6.6 | sheaves of structures; free objects generate | partial: groups in 6.3.1 | cheap: 6.4 is mathlib `HasSheafify`; rings, modules, 6.6 by hand | 400 |

## III (functors between sites)

22 numbered statements: 8 proved (1.1, 1.3, 2.1, 2.2, 2.5, 2.6, 3.2, 3.7), 7 proved in part, 7 missing. Nothing looks hard.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.2 | four tests for "continuous" | partial: (i) ⇒ (iii), (iv) | cheap: (i) ⇔ (ii) from mathlib `mem_inducedTopology_iff` | 100 |
| 1.4 | `u^s` agrees with `u` on objects | missing | cheap: from the construction `a ∘ u_! ∘ i` | 40 |
| 1.5, 2.3 (4) | `u^s` and `u_*` do not depend on the universe | partial: "continuous" does not | compare the functors in two universes | 300 |
| 1.6 | continuous ⇔ covers go to covers | partial: `u` flat | cheap: mathlib `isContinuous_toGrothendieck_of_pullbacksPreservedBy` | 40 |
| 1.7 | `u^s` for sheaves of groups, rings, … | missing | cheap: mathlib `sheafPullback`; Stacks `isIso_mateEquiv_sheafAdjunctionContinuous` | 80 |
| 1.9.2, 1.9.3, 2.7 | open subsets; a functor that is not continuous | partial: half of 2.7 | cheap: mathlib `IsOpenEmbedding`; counterexample 1.9.3 by hand | 150 |
| 3.3 | a family covers ⇔ its image covers | missing | short proof from 3.2 | 150 |
| 3.4 | full subcategories with the induced topology | missing | from 3.3; Stacks `isCocontinuous_ιOfLE_inheritedTopology` is one case | 80 |
| 3.5 | topology of `C` is induced from `C~` | missing | 3.2 and II 4.4 | 200 |
| 3.6, 3.6.1 | coarsest topology for which many functors are continuous | missing (3.7 is proved) | 3.6.1 | 120 |
| 4.1 (ii) ⇒ (i) | same sheaves forces `C` to cover `C'` | missing | II 4.4 and II 4.10 | 250 |
| 5.2, 5.4 | sheaves on `C/X` = `C~/aX`, `X` a presheaf | partial: equivalence only | restriction = product with `aX`; clauses 5.2 (1), (3) | 250 |
| 5.5 | these equivalences are compatible | missing | several commuting squares | 300 |

## IV (topoi)

68 numbered statements. 9 of the 10 definitions exist. Of the other 58: 8 proved (1.2 without (iii), 1.5, 9.1.3, 9.1.4, 9.3.4, 9.5.4, 10.1), about 8 proved in part. Many results are in plain paragraphs; about 14 of those are proved (for example 2.1, 2.6, 3.2, 4.1.1, 5.1, 5.2, 9.2.1).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.2 (iii), 1.2.1 | sheaves for the canonical topology are representable; any generating subcategory | partial: 1.2 (i) ⇔ (ii) ⇔ (iv) ⇔ (i') proved; 1.2.1 "if", small `C` | (iii); 1.2.1 "only if" and large `C` | 300 |
| 1.4, 1.6 (iii), 1.7, 1.8 | sheaves on a topos; which functors are inverse images | partial: 1.5, 1.6 (i) ⇔ (ii) proved; 1.4 for sets, one direction; 1.7 with "keeps small colimits" | the parts with the canonical topology (need 1.2 (iii)); 1.8 | 400 |
| 2.3, 2.5, 2.7, 2.8 | spaces with a group; big topos; pro-groups; a false topos | missing | prove each is a topos; counterexample 2.8 | 900 |
| 2.4, 4.5 | `B_G`, `G` a group in any topos | partial: ordinary groups | groups inside a topos; maps `B_G → B_H` | 400 |
| 3.3, 3.4 | 2-category of topoi; equivalences | partial: `Homtop` is a category | cheap: Stacks `TwoMorphismOfTopoi.hcomp_vcomp`, `MorphismOfTopoi.isEquivalence_inverseImage` | 200 |
| 4.1.2, 4.1.3, 4.10 | big topos against small topos | missing | 2.3 and 2.5 first | 500 |
| 4.2.1–4.2.4, 7.1.6, 7.1.7 | a sober space is recovered from `Top(X)` | missing | Stacks `sheafEquivOfOpensOrderIso` for sets; points = irreducible closed sets | 1200 |
| 4.4, 4.6, 4.8, 4.9.2 | empty topos; `Ĉ` for variable `C`; left exact functors | missing | cheap: mathlib `lanAdjunction`; Stacks `isMorphismOfSites_of_preservesFiniteLimits` | 150 |
| 4.7.4, 4.7.5 | which morphisms come from cocontinuous functors | missing | 1.2.1 first | 300 |
| 4.9.4, 6.3, 6.8.5–6.8.7 | morphisms to `C~` = morphisms of sites; points as pro-objects | partial: on objects | the equivalences of categories | 700 |
| 5.3, 5.5, 5.6 | slices: exactness, slices of slices | missing | cheap: mathlib `Over` | 100 |
| 5.7, 5.8 | slices of `Top(X)` and of `B_G` | missing | étalé spaces; `B_G/(G/H) = B_H` | 300 |
| 5.10–5.12 | pulling back a slice; maps into `E/X` | missing | universal property; Stacks 04H1, 04IU give the square | 500 |
| 6.5, 6.5.1, 6.7.3 | points detect covers; "enough points" is local | partial: one direction of 6.5 a) | cheap: mathlib `jointly_reflect_ofArrows_mem`; Stacks `hasEnoughPoints_of_coversTop` | 60 |
| 7.2, 7.3, 7.4 | points of `B_G` and `Ĉ`; a topos without points | missing | mathlib `pointBotFunctor` starts 7.3; the rest by hand | 600 |
| 8.1–8.5 | local properties; the opens form a lattice | partial: definition of opens | sups; 8.4.1–8.4.4; 8.5.1, 8.5.2 | 300 |
| 9.1.2 c), 9.1.5 | the subtopoi form a small complete lattice | partial: 9.1.2 c) (finer topologies), 9.1.2 d), 9.1.3, 9.1.4 proved, on a small site | the lattice; 9.1.5 (a case of 9.1.4) | 80 |
| 9.2.4–9.2.6 | open subtopos: `j_!`, base change | partial: 9.2.1 | (a)–(c) short, from `Over.forget`; 9.2.5 needs 5.11 | 250 |
| 9.3.3, 9.4.1–9.4.5 | closed subtopos and its universal property | partial: part of 9.4.1 a) | rest of 9.4.1; 9.4.2; corollaries | 900 |
| 9.4.6 | finite union of closed subtopoi: complement `⋂ U_i` | missing; misprint: SGA prints `⋃ U_i`, which is the answer for intersections (9.4.5) | the corrected form | 100 |
| 9.5.5, 9.5.8, 9.6 | a glued category is a topos | missing (9.5.4 is proved) | Giraud's theorem, now proved, gives the topos | 900 |
| 9.7.2, 9.7.3 | points of a glued topos | missing | 9.4.2 first | 400 |
| 10.3–10.8 | inner `Hom` against direct and inverse images | missing | cheap: mathlib `sheafHomSectionsEquiv` for 10.8 b); rest by adjunction | 400 |
| 11.1.6, 11.3, 12.1–12.14 | modules: extension by zero, inner `Hom`, tensor | missing | cheap: Stacks `extensionByZero_exact`, `sheafTensorHomAdjunction`, 0E8H, 0E8I (12.x: commutative) | 900 |
| 13.3–13.6 | `f^*`, `f_*` on modules; stalks of tensor products | partial: commutative, 13.4.1, most of 13.6 | cheap: Stacks `stalkTensorIso` for 13.5; 13.4.2, 13.4.3 by hand | 250 |
| 14.5–14.10 | modules on a glued topos | missing; misprints noted in the translation (14.6.2, 14.8, 14.10) | 9.5.4 first | 600 |
| Exercises | 2.7.5 to 13.9 (43 exercises, 2 problems) | remark | not planned | — |

## V (cohomology in topoi, hypercoverings)

80 numbered statements (5 theorems, 44 propositions, 11 lemmas, 9 corollaries, 11 definitions). About 7 are proved in
full (0.2, 3.3, 7.2.1, parts of 7.3–7.4 and definitions), about 11 in part, about 62 are open.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 0.1 | AB5 equals "filtered colimits are exact"; then enough injectives | partial: only enough injectives, for sheaves | the equivalence | 80 |
| 0.3 | spectral sequence of a composite exists iff injectives go to acyclics | partial: (ii) ⇒ (i), not functorial | cheap: functorial form `natAbutment`; (i) ⇒ (ii) by hand | 80 |
| 0.5, 1.9, 2.5 | a bigger universe does not change injectives or cohomology | missing | mathlib `mapExt_bijective_of_preservesInjectiveObjects`; general sheaf case open | 400 |
| 1.1–1.3 | flat modules; extension by zero and closed direct image keep flatness | missing | cheap: `isFlat_extendByZero`, `isIso_pushforwardTensorMap_of_isClosedImmersion`; 1.2 is open | 300 |
| 1.5, 1.7, 1.8 | flatness at points; flat morphisms | partial: 1.6, 1.7.1, 8.2.9 recorded (commutative rings) | 1.5, 1.7 | 80 |
| 1.10–1.11 | Čech complex of a covering resolves `A_X` | missing | cheap for `A = ℤ`: `integralCechComplex_homology_isZero` | 60 |
| 2.1–2.4 | `Ext`, `H^q`, Čech groups; 2.3.4, 2.3.5 | missing | cheap: 03P0 `cechCohomologyOfObject`; sieve form and refinements open | 300 |
| 3.1 | injective sheaves are injective presheaves | partial: constant rings; only the vanishing half of the second part | sheaves of rings | 40 |
| 3.2, 3.3 | Čech spectral sequence, functorial; any presheaf `R` in 3.2 | partial: coverings, existence only | cheap: functorial `cechToCohomologySpectralSequenceFunctor`; general `R` open; docstring cites exercise 3.6 | 300 |
| 3.4 | spectral sequence `Ȟ^p(X, ℋ^q) ⇒ H^{p+q}(X)` | missing | take the colimit of 03AZ over coverings | 600 |
| 4.4 | `S`-acyclic depends only on the underlying group | missing | from 4.3 and 3.5 (3.5 is proved, over objects of a small site) | 30 |
| 4.2, 4.3, 4.5 | `S`-acyclic sheaves; tests by Čech groups | missing | cheap: 07A1 `isTotallyAcyclic_iff`, 03F9 | 150 |
| 4.7 | sections of a flasque sheaf extend from subobjects | missing | short: long exact sequence of `Ext` for a mono | 60 |
| 4.9 (1), (2) | direct image keeps flasque and `S`-acyclic modules | partial: (3) recorded; injective ⇒ flasque | (1), (2) | 100 |
| 4.10, 4.11 | `ℋom` into an injective; restriction and supports keep flasque, injective | partial: 4.11 (1) injective | cheap 4.10 (1), `A = ℤ`: 01DR; rest open | 350 |
| 5.1 (2)(3), 5.2 | `R^q u_*` and localization; acyclicity test | partial: 5.1 (1) | cheap 5.2 (flasque): 0731 (4); localization open | 200 |
| 5.3.2, 5.4 | Leray over an object; Leray for a composite | missing | cheap 5.4: 0734 `relativeLeraySpectralSequence`; 5.3.2 needs localization | 120 |
| 6.1, 6.2 | sheaf `ℰxt`, long exact sequences, local-to-global spectral sequence | missing | no sheaf `ℰxt` on sites; only ringed spaces (0BQP) | 1000 |
| 6.4–6.10 | cohomology and `Ext` with support in a closed subtopos | missing | only étale and space versions (0A45, 09XR) | 1500 |
| 6.12–6.15 | families of supports; two spectral sequences | missing | needs coherent topoi (VI 2) | 600 |
| 7.1.2 | skeleton and coskeleton: compositions, pullback | missing | cheap: `nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app`; inverse images open | 120 |
| 7.3.1–7.3.6 | type-`p` hypercoverings, special morphisms, filtered `HR_p` | partial: no bound `p`; 7.3.2 proved without it | `HR_p`, special morphisms 7.3.3, 7.3.4, 7.3.6 | 900 |
| 7.4.1 | Verdier: (1) bound, (2) δ-functors, (3), (4) presheaves | partial: (2), each degree, hypercoverings of `X` | (1), (3), (4); boundary maps; index by `HC` | 700 |
| 8.1, 8.2 | Deligne: local colimits; Lazard's theorem 8.2.12 | missing | cheap 8.1.9: mathlib `IsFiltered.exists_directed`; 08FC helps 8.2.11; rest open | 3000 |

## Vbis (cohomological descent)

95 numbered statements (3 theorems, 33 propositions, 25 lemmas, 13 corollaries, 21 definitions). None is proved in full.
About 7 are proved in special cases (simplicial sites, hypercoverings).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.2.1–1.2.8 | `D`-topos: one topos per object of `D` | partial: `D = Δ`, simplicial sites | any `D` | 600 |
| 1.2.9–1.2.17 | restriction functors have adjoints; `Γ(E)` is a topos; morphisms | missing | general proofs; Stacks: total site for `D = Δ` | 1200 |
| 1.3 | ringed `D`-topoi; computing `RΓ(φ_*)` with flasque products | missing | only `D = pt` or `Δ` in Stacks; 1.3.10–1.3.12 | 800 |
| 2.1.2, 2.2.2–2.2.6 | augmentation; effective, 1- and 2-descent (definitions) | missing | cheap: define on simplicial sites, results exist | 150 |
| 2.2.7, 2.4.12 | image of `θ^*` = complexes with cocartesian cohomology | partial: hypercoverings of a site | general augmentation; `G`-version | 400 |
| 2.3 | `Rε_*` by a resolution `Z^•` | missing | 2.3.2.2, 2.3.5–2.3.7; parts of Stacks `totalComplexFunctor` | 600 |
| 2.4.0–2.4.11 | same theory for a subcategory `G` of modules | missing | whole formalism | 1200 |
| 2.4.13–2.4.16 | effective descent by cartesian sections; universal descent | missing | whole block | 500 |
| 2.5.3–2.5.7 | descent spectral sequence | partial: `h = Γ`, simplicial sites | any `h`; `E₂` term cheap: `hypercoveringPageTwoIso` | 500 |
| 3.0.2.3, 3.0.2.4 | homotopic maps give homotopic complexes; coskeleta | missing | cheap 3.0.2.3: mathlib `Homotopy.toChainHomotopy`; 3.0.2.4 only for simplicial sets | 200 |
| 3.1 | comparison maps; tests in two simplicial directions | missing | 3.1.1–3.1.7 | 1500 |
| 3.2 | tests after base change; conservative families | missing | 3.2.1–3.2.4 | 1000 |
| 3.3.1, 3.3.2 | morphisms of universal descent form a topology | missing | needs 3.1, 3.2 | 600 |
| 3.3.3, 3.3.5 | hypercoverings for this topology are of descent | partial: hypercoverings of the site itself (0D8N, 0D8L) | the topology of descent | 1000 |
| 3.3.4 | effective descent from degrees 0, 1, 2 | missing | 3.3.4.1, 3.3.4.2 too | 500 |
| 4.1.2 | the fibres of `R^i f_*`, `f` proper | missing (4.1.1 is recorded) | 4.1.1 over a point | 40 |
| 4.1.6–4.1.10 | proper surjective maps, closed or open coverings are of descent | partial: locally compact Hausdorff, proper hypercoverings | Čech nerve case, general spaces; 4.1.8, 4.1.9 from 0D8N | 300 |
| 4.2.1 | faithfully flat qc maps: quasi-coherent descent | missing | cheap if also finitely presented: 0DHG, 0DHH (fppf); fpqc open | 800 |
| 4.3.2 | proper surjective: torsion étale descent | partial: Stacks' site, algebraic spaces, fully faithful | cheap: 0DHN equivalence, 0DHM; Čech nerve; schemes on mathlib's site | 500 |
| 4.3.3 (i), (ii) | integral, or universally open, surjective maps | missing | reduce to proper and étale cases; (i) limits of finite maps | 800 |
| 4.3.3 (iii), 4.3.5 | flat, finitely presented surjective maps; étale coverings | missing | cheap: 0DH7, 0DH8 (fppf hypercoverings); transfer to schemes | 300 |
| 4.3.4 | for integral `f` descent needs no boundedness | remark | `R^q f_* = 0` is proved (in VIII 5.5–5.6) | 0 |
| 5.1 | building split simplicial objects; functor extension | missing | mathlib has only `Splitting`; 5.1.3, 5.1.7, 5.1.8 | 900 |
| 5.2, 5.3 | singular cohomology by de Rham; Hodge compactifications | missing | resolution of singularities; analytic de Rham | 5000 |

## VI (finiteness conditions, limits of topoi, Deligne's theorem)

126 numbered statements (7 theorems, 36 propositions, 17 lemmas, 49 corollaries, 17 definitions). About 14 are proved
(1.1, 1.3, 1.7, 1.8, 1.13, 1.14, 1.18, 9.0, and the lemmas 9.1–9.4 inside Stacks), 9 in part (1.10, 1.15, 1.23, 2.1, 2.3, 5.1, 5.2, 8.3.3, 8.7.7, 9.5).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.4, 1.5 | sums of qc objects | partial: 1.4 "if", without empty summands (1.3 is proved, in a topos) | 1.4 "only if"; 1.5 | 60 |
| 1.10 (ii), 1.11, 1.12 | quasi-compact arrows: tests on coverings, sums | missing (1.7, 1.8, 1.8.1, 1.8.2, 1.9.1, 1.10 (i) proved) | formal proofs | 200 |
| 1.15–1.17.1, 1.19, 1.25.1 | quasi-separated objects: sums, coverings, quotients | partial: 1.14, first part of 1.15, 1.18 proved | formal, after 1.10 (ii) | 250 |
| 1.23 | qc iff `colim Hom → Hom colim` is injective; coherent ⇒ bijective | partial: (i) ⇒ for objects of the site | (ii) cheap from 0738 (4); converse of (i); general `X` | 200 |
| 1.24–1.26, 2.9 | every object is a filtered colimit of coherent ones; perfect topoi | missing | mathlib `Ind`; main proofs | 700 |
| 1.30–1.32, 2.10–2.14 | (pre)noetherian objects and topoi | missing | mathlib `IsNoetherianObject`; formal proofs | 400 |
| 2.1 (ii) ⇒ (i), 2.1.2, 2.1.3, 2.2 | locally coherent and algebraic topoi | partial: 2.1 (i) ⇒ (ii), and "the generators are coherent" in (i) | the rest | 300 |
| 2.3 | algebraic and coherent topos (definitions) | partial: "locally coherent" is now right (`IsLocallyAlgebraicTopos`); the older `IsLocallyCoherentTopos` asks for less than SGA | definitions of algebraic, quasi-separated, coherent topos | 60 |
| 2.4–2.8 | rules in algebraic and coherent topoi | missing | after 2.1–2.2 | 400 |
| 3.1–3.8 | qc, qs, coherent morphisms of topoi | missing | definitions and proofs | 600 |
| 3.9–3.12, 1.28, 2.16–2.18 | examples, exercises on finite topoi and pretopoi | remark | nothing precise needed later | 0 |
| 4.2–4.7 | finiteness of open and closed parts | missing | needs subtopos basics of IV 9 | 800 |
| 4.9–4.14 | when a glued topos is coherent | missing | needs 9.5.5–9.6 of IV (9.5.4 is proved) | 1500 |
| 5.1 | `R^q f_*` commutes with filtered colimits, coherent `f` | partial: étale case (VII 3.3, Stacks) | general topoi; from 5.2 over slices | 600 |
| 5.2, 5.3 | `H^q(E, -)`, `H^q(X, -)` commute with filtered colimits | partial: site form 0GN3 | take coherent objects as the covering set, after 2.1 | 300 |
| 5.4, 5.5 | filtered colimits of acyclic sheaves; with supports | missing | 5.4 from 0GN3; 5.5 needs V 6.12 | 300 |
| 5.6–5.10 | `ℰxt` from finitely presented modules commutes with filtered colimits | missing | degree 0 cheap: `coyoneda_preservesColimitsOfShape_of_isFinitePresentation`; rest open | 800 |
| 6.1–6.5, 6.9 | fibred categories; their colimits; fractions | missing | cheap: mathlib `IsFibered`, calculus of fractions | 200 |
| 6.7 | the colimit does not change under cofinal base change | missing | proof by fractions | 150 |
| 7.1, 7.2 | fibred topoi and sites, morphisms | missing | general base category `I` | 800 |
| 7.4 | total topology; sheaves on the total site; 7.4.13.1 | missing | Stacks has `I = Δ` only (09WD, 0D96) | 1200 |
| 8.1–8.2 | limit of topoi; exists for cofiltered `I` | missing | universal property; 8.2.3, 8.2.9 | 1500 |
| 8.3.3, 8.3.6, 8.3.13, 8.3.14 | limit site; coherence of the limit | partial: 8.3.3 (2), strict systems (09YL) | systems that commute only up to isomorphism; 8.3.13 | 900 |
| 8.5, 8.7 | sheaves, `R^n` and `H^n` on a limit topos, as colimits | partial: 8.7.7, strict systems (09YP); étale in VII 5.7 | 8.5.2–8.5.10, 8.7.2–8.7.6, 8.7.9 | 2000 |
| 9.5 | Deligne: size bounds | partial: 9.0 proved (`hasEnoughPoints_of_isLocallyAlgebraicTopos`); `DeligneStatement` is about the older, weaker hypothesis, so it says more than SGA | size bounds; `DeligneStatement` should be restated | 100 |

## VII (étale site, limits)

14 numbered statements. About 10 proved: 3.1–3.3, 4.1 (i), 4.1 (ii) in part, 4.3, 4.4, 5.7, 5.8, 5.11.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| VII.4.1 (ii) | small and big sites have the same cohomology | partial: for `F` on the big site | the same for `u^*G`; follows from (i) | 40 |
| VII.4.2, 4.5 | finer topologies (fpqc and others) | remark | only fpqc sheaf condition is in Stacks | 400 |
| VII.5.5–5.6 | étale sites of `X_i` have colimit the étale site of `X` | missing | cheap: Stacks 0EYL `affineEtaleSiteColimit_isColimitPrecoverage` (affine objects) | 150 |
| VII.5.7 | `lim H^n(X_i, F_i) = H^n(X, F)` | partial: form proved for Stacks' systems 0EZL | dictionary with sheaves on SGA's fibred site | 250 |
| VII.5.9, 5.12 | the same for commutative group schemes `G_i` | missing | sheaf form of EGA IV 8.8.2 | 800 |
| VII.5.10 | `lim H^n(X_i, u_{i*}F) = H^n(X, F)` | missing (5.13, the same for `R^n f_*`, is proved) | the laws on cohomology that the Stacks limit theorem asks for | 80 |
| VII.5.14 | limits for `H⁰` of sets, `H¹` of groups | partial: surjectivity on `H⁰` | injectivity on `H⁰`; `H¹` of groups | 1000 |

## VIII (stalks, finite morphisms, descent)

41 numbered statements. About 24 proved (new: 2.5, 5.7, 6.1, 6.4, part of 9.1 and 9.4); 3.3 and 3.5–3.9 are in mathlib and Stacks.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| VIII.2.1 | sheaves on a field are Galois sets | partial: on Stacks' site (03QT) | move it to mathlib's site | 100 |
| VIII.2.3 | `H^*(Spec k, F) = H^*(π, M)` | partial: each degree | connecting maps agree | 200 |
| VIII.4.6 | on a strictly local scheme `Γ` is the stalk | partial: Stacks' site | move to mathlib's site; `Γ` commutes with all colimits | 60 |
| VIII.4.8, 5.2 | stalks through strict localizations | partial: proved with Stacks' strict henselization | comparison with the repo's `strictLocalization` | 200 |
| VIII.5.3 | 5.2 for sets and for `R¹` of groups | partial: sets | `R¹` of groups | 400 |
| VIII.6.2 | sheaves on an open `U` = sheaves over the sheaf of `U` | missing | cheap: Stacks `openLocalizedToposEquivalence` (bounded site) | 60 |
| VIII.7.2–7.6 | specialization arrows | missing | Stacks has `GeometricSpecialization`; maps of strict localizations are in part in the repo | 400 |
| VIII.7.9 | points of the topos are geometric points | missing | every point comes from one: Stacks 04K6; full faithfulness is new | 500 |
| VIII.8.1–8.3 | descent spectral sequence, `f` integral surjective | partial: `f` finite (8.1 from page one, 8.2) | integral `f`; maps on the first page; functorial in `F`; 8.3 | 400 |
| VIII.8.4–8.5 | Hochschild–Serre spectral sequence | missing | not in Stacks, Weil or mathlib | 1500 |
| VIII.8.6 | `H^n(Y, F) = H^n(Y₀, F₀)`, `Y` henselian local | partial: torsion `F` | any `F` needs 8.5 | 150 |
| VIII.9.1–9.3 | `f^*` fully faithful into descent data, `f` universally submersive | partial: `f` surjective, `f^*` faithful and conservative | 9.3 and the second part of 9.1 | 300 |
| VIII.9.4 | effective descent of étale sheaves | partial: a)–c), on Stacks' site | d) (discrete base) | 250 |

## IX (constructible sheaves, curves)

39 numbered statements. About 15 proved, most of §2 only for sheaves of sets and of modules over a noetherian ring.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| IX.1.1–1.6 | torsion sheaves; sheaves of ind-`p`-groups | partial: 1.1; 1.2 (ii), (iii) first part; (iv), (v) for all primes; on the étale site | 1.2 (i), rest of (iii); sets of primes in (iv), (v); 1.3–1.6 | 400 |
| IX.2.1–2.2 | locally constant sheaves; they are representable by étale schemes | partial: 2.2 for finite fibres (SGA 1 XIII) | cheap for 2.1: Stacks; 2.2 for infinite fibres | 350 |
| IX.2.3–2.8 for sets, groups | 2.3, 2.4 (i)–(iii), 2.6, 2.7.2, 2.7.4, 2.8 | partial: modules; sets except 2.7.4 and the general case of 2.8 | groups; 2.7.4 for sets (Stacks 09YU) | 800 |
| IX.2.4 (iv)–(v), 2.5 | support is constructible; noetherian criterion; filtration by `i_!G` | missing | (iv) follows from 2.4 (i); 2.5 is new | 600 |
| IX.2.7.1 | an étale scheme gives a constructible sheaf iff it is of finite presentation | partial: "if", for quasi-compact, quasi-separated `X` (2.7 is proved) | "only if"; any `X` | 150 |
| IX.2.7.3 | `Hom(F, -)` and `Ext` commute with filtered colimits | partial: `Hom`, for sheaves of sets and of modules | `Ext`; sheaves of groups | 200 |
| IX.2.8.1 | stratify a surjective morphism into finite pieces | missing | EGA IV style argument | 300 |
| IX.2.9–2.10 | `X` noetherian: constructible = noetherian object | partial: 2.9 (ii) for sets; 2.10 | 2.9 (i); 2.9 (ii) for modules, converse | 200 |
| IX.2.11–2.13 | local constancy through specialization maps | partial: 2.13 (i) for `X` locally noetherian, sets and modules | 2.11, 2.12, 2.13 (ii)–(iii); groups | 450 |
| IX.2.14, 2.14.1 | finite direct images; embedding into constant ones | partial: (i) for modules and sets; (ii) for sets, `X` noetherian | (ii) for `X` quasi-compact, and for modules (Stacks 09Z7); 2.14.1: 09Z5 | 200 |
| IX.3.4 | Cartier divisors, étale and Zariski | missing | all | 600 |
| IX.3.6 | `H¹(X, ℤ) = 0`, `X` geometrically unibranch (misprint: `H^i`) | missing | all | 400 |
| IX.4.1–4.6 | cohomology of `μ_n`, noetherian schemes of dimension 1 | partial: smooth curves, `k` algebraically closed | SGA's generality; skyscraper sheaves | 2500 |
| IX.4.7 | complete connected curve: `H^q(X, μ_n)` | partial: smooth curve, `q = 1, 2` | cheap for `H⁰`: Stacks `baseRootsToEtaleH0_bijective_of_isCurve`; singular or reducible curves | 1500 |
| IX.5.1, 5.5–5.6, 5.8 | trace map; general reduction to `ℤ/ℓ` | partial: 5.1 on cohomology | trace as a map of sheaves; 5.5–5.6 | 900 |

## X (cohomological dimension)

16 numbered statements. None proved in full; 2.1 (the inequality, `ℓ ≠ char`) and 4.3 proved in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| X.1 | definition of `cd_ℓ` | partial: sheaves killed by one power of `ℓ` | all `ℓ`-torsion sheaves, through VII.3.3 | 200 |
| X.2.1 | `cd_ℓ k' ≤ cd_ℓ k + tr.deg` | partial: the inequality, `ℓ ≠ char` | `ℓ = char`; the equality case | 1400 |
| X.2.2 | henselian discrete valuation ring: `cd_ℓ K = cd_ℓ k + 1` | missing | Stacks has only `≤ 1` for `k` separably closed | 2000 |
| X.2.2.1 | `K` and its completion have the same Galois group | missing | cheap in part: Stacks 09EJ (Krasner) | 250 |
| X.2.3 | dimension 1 henselian: `cd_ℓ R(A) ≤ cd_ℓ k + 1` | missing | needs 2.2 | 600 |
| X.2.4–2.5 | lower bounds by the dimension | missing | no non-vanishing results exist yet | 1500 |
| X.3.2–3.3 | `cd_ℓ R(A) = dim A` for strict localizations | missing | Stacks has the weaker bound `2 dim A - 1` | 1500 |
| X.4.1 | bound by a function `φ` on points | missing | close to Stacks' Gabber lemma 2.2 | 500 |
| X.4.2 | `cd_ℓ k(y) ≤ n - 2c` gives `cd_ℓ X ≤ n` | missing | cheap for `ℓ` invertible: Stacks `localToGlobalVanishingBound_of_puncturedSpectrumVanishingBound`, `puncturedSpectrumVanishingBound_of_fractionFieldVanishingBound`, `fractionFieldVanishingBound`. Blocked: these import `LocallyFiniteTypeSiteSmallEtale`, whose `Etale.etale_left` clashes with the one in `Foundations/Etale/LocalAcyclicityBaseChange` (rename it there) | 40 |
| X.4.3 | `cd_ℓ X ≤ 2n + cd_ℓ k` | partial: `cd k` (all torsion sheaves) in place of `cd_ℓ k`; or `k` separably closed and `X` separated | from 4.2 and 2.1; a dimension formula | 120 |
| X.4.4 | `cd_ℓ X ≤ cd_ℓ R(X) + dim X` | missing | needs 2.4 | 300 |
| X.4.5–4.6 | counterexamples | remark | — | 500 |
| X.5.1 | characteristic `p`: `cd_p X ≤ cdqc X + 1` | missing | Stacks 0A3K has constant `ℤ/p`; reduction IX.5.5 | 800 |
| X.5.2 | `cd_p X ≤ dim X + 1`, or `dim X` | partial: affine over separably closed `k` (XIV.3.2) | Stacks 0A3N has constant `ℤ/p`; reduction IX.5.5 | 400 |
| X.6.1–6.2 | schemes of finite type over `ℤ` | missing | `cd` of number fields (class field theory) | 5000 |

## XI (classical comparison, smooth schemes)

7 numbered statements. Proved: 3.1–3.3, 4.3 (i), 4.3 (ii) for separated targets, 4.3 (iii), 4.4 (ii), 4.4 (iii), 4.5.
4.3 (ii) is false as printed: take `X = 𝔸¹`, and as target `𝔸¹` with every positive integer doubled. SGA's proof takes
the target affine, which is not allowed.
4.4–4.5 say `R^q ε_* F = 0` as: classes vanish on étale neighbourhoods. Schemes are in universe 0.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XI.2.1 | general linear sections cut the smooth part transversally | missing | Stacks has one case (`exists_cutGood`), `k` algebraically closed | 800 |
| XI.4.0–4.2 | the site `X_cl` and `ε : X_cl → X_ét` | missing | cheap: Weil `analyticInverseImage`, `isLocalHomeomorph_map_of_etale`; `SchemePoints` dictionary | 300 |
| XI.4.4 (i) | locally constant sheaves agree | partial: sheaves of sets, as finite coverings of `X(ℂ)`; `M → ε_* M` is an isomorphism (constant `M`) | finite coverings as sheaves of sections; the equivalence is `ε^*` | 350 |
| XI.4.6 | Serre's variant with homotopy groups | remark | `π_n` of good neighbourhoods | 800 |

## XII (proper base change)

31 numbered statements. 5.8, 5.9 bis, 6.4 and 8.2 proved; 4.4, 5.1–5.4, 5.3 bis and 5.7 in part (sets, or torsion abelian sheaves).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XII.3.1 | exact sequence of `f_*` and `R¹f_*` for `F ⊂ G` | partial: global sections, `F` normal | quotient `G/F`; sheaf form | 300 |
| XII.3.2–3.3 | low-degree Leray sequence; `H¹` can be killed | missing | all, for sheaves of groups | 600 |
| XII.4.2, 4.4 | base change maps `φ^q` and their composition | partial: sets | cheap for derived form: Stacks 0F6X; derived map = `φ^q` | 350 |
| XII.5.2 (ii), 5.5 (ii), injectivity | `φ¹` injective for sheaves of groups | partial: 5.1 (ii) in torsor form (SGA 1 XIII) | read it on stalks and over henselian rings | 150 |
| XII.5.1 (ii), 5.2 (ii), 5.4 (ii), 5.5 (ii), bijectivity | `φ¹` bijective for ind-finite groups | missing | reduction 6.5–6.10 to étale coverings | 2500 |
| XII.5.5 (i) | degree 0 over henselian rings | partial: `A` noetherian | from 5.1 (i) and Gabber's theorem in degree 0 for sets; Stacks 0DFZ has it on the étale site of algebraic spaces | 120 |
| XII.5.3, 5.3 bis | `R^q f_* F = 0` for `q > 2n`; `p`-torsion: `q > n` | partial: 5.3 bis, first part | 5.3 at one point is short; `p`-torsion needs X.5.2 | 300 |
| XII.5.4 (iii) | same cohomology over a larger separably closed field | partial: `dim X ≤ 1` | cheap: Stacks 0DDF (or 0DG5) | 80 |
| XII.5.5 (iii) | `H^q(X, F) = H^q(X₀, F₀)`, torsion `F` | missing | cheap for strictly local base: 095T, 0DDF; henselian needs VIII.8.5 | 300 |
| XII.5.7, 5.9 | `π₀`, `π₁` of `X` and of the closed fibre agree | partial: 5.7, `A` noetherian; 5.9 for coverings | cheap: 5.7, Stacks 0A0B; 5.9 for `π₁` | 100 |
| XII.5.11 | variant with Giraud's `H²` | remark | — | — |
| XII.6.1–6.3 | reduction to strict localizations; maps of δ-functors | missing | Stacks has one implication of 6.2 | 400 |
| XII.6.5–6.6, 6.8–6.11 | criteria, descent and transitivity lemmas | missing | abelian analogues in Stacks (0A4C, 0A4D); needed for 5.1 (ii) | 1500 |
| XII.7.1, 8.1, 8.3–8.5 | Chow's lemma; last reductions | missing | cheap for 7.1: Stacks 0202; 8.x not needed for (i), (iii) | 400 |
| XII.8.6 | `Pic X → Pic X₀` surjective, relative dimension ≤ 1 | missing | see XIII.3.2 | 100 |

## XIII (proper base change, end)

10 numbered statements. 1.1 and 2.1 proved (more generally, by another route).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XIII.1.2–1.4, 1.6 | étale algebras on a projective flat `X` form a scheme, sometimes smooth | missing | Quot schemes; not needed any more for 1.1 | 3000 |
| XIII.1.5 | infinitesimal lifting of étale algebras | missing | cheap: Stacks `existsUnique_lift_of_isThickening` | 100 |
| XIII.2.2 | embed `X` in a flat projective `Z` of the same dimension | missing | all; not needed any more for 2.1 | 400 |
| XIII.2.3 | étale coverings extend from `X ⊂ Z`, `dim Z ≤ 1` | missing | gluing of coverings along closed subschemes | 400 |
| XIII.3.1–3.2 | lift Cartier divisors and line bundles from the closed fibre | missing | all (EGA IV 21.9.12) | 2000 |

## XIV (finiteness; affine Lefschetz)

22 numbered statements. 1.2, 3.1 and 3.2 proved; 1.1 proved for modules; 2.3 in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XIV.1.1, modules | `R^q f_* F` constructible, `f` proper | partial: `A` commutative, base quasi-compact and quasi-separated | cheap for any base: IX.2.4 (ii); non-commutative `A` | 300 |
| XIV.1.1 (1.5), sets | `f_* F` constructible | missing | inputs exist: 5.1 (i), Stacks 095R, 055I | 700 |
| XIV.1.1, groups | `R¹f_* F` constructible | missing | needs XII.5.1 (ii) | 2000 |
| XIV.1.3 | false without `f` proper (`ℤ/p` on `𝔸¹`) | remark | the example | 150 |
| XIV.1.4, 1.6–1.10 | steps of the proof of 1.1 | missing | only needed for groups | 1000 |
| XIV.2.1–2.4 | the dimension functions `d`, `δ` | partial: `d(x)` = transcendence degree | define `δ`; 2.3, 2.4 | 350 |
| XIV.3.3 | hyperplane sections: `H^q_Y → H^q` bijective, `q > n + 1` | missing | cheap: 3.2 and Stacks `exists_longExact_supportedSections` | 200 |
| XIV.3.4 | 3.1 over a strict localization | missing | Stacks has `F'` coming from `X`; any `F'` through limits | 700 |
| XIV.3.5, 4.3 | `cd U ≤ d` for an affine open `U` | missing | follows from 3.4 | 200 |
| XIV.4.1–4.2, 4.4–4.5 | steps of the proof of 3.1 | missing | not needed any more | 400 |
| XIV.3.6 | conjecture for excellent schemes | remark | — | — |

## XV (acyclic morphisms)

28 numbered statements. About 2 proved (1.11 as a definition in degrees 0 and 1; 4.1 for finite presentation); 1.3, 1.10, 2.1 and 4.2 in part.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XV.1.1, 1.3–1.5 | `(-1)`- and `0`-acyclic morphisms | partial: `0`-acyclic schemes | the notion for morphisms; 1.1, 1.4, 1.5 | 500 |
| XV.1.2 | quasi-finite is étale locally finite | missing | cheap: Stacks 02LK (EGA IV 18.12.1) | 80 |
| XV.1.6–1.9.1 | `n`-acyclic and `1`-aspherical morphisms | partial: `1`-aspherical schemes | definitions and four-way equivalence | 1500 |
| XV.1.10–1.11 | local acyclicity, four equivalent forms | partial: degree 0, flat `g` | degrees ≥ 1; sheaves of groups | 1500 |
| XV.1.12–1.13 | closed points suffice; composition; limits | missing | all | 500 |
| XV.1.14 | flat morphisms are locally `(-1)`-acyclic | remark | cheap: flat local maps are surjective | 50 |
| XV.1.15–1.18 | acyclic = locally acyclic and fibres acyclic | missing | Leray and limit arguments | 2000 |
| XV.2.1, abelian | smooth morphisms are locally acyclic | partial: Stacks' derived form | translation to Milnor fibres | 600 |
| XV.2.1, groups | smooth morphisms are locally `1`-aspherical | stated (`LocalAsphericitySmoothStatement`) | `π₁` of the Milnor fibres (2.5–2.6) | 3000 |
| XV.2.2 | `𝔸^m_Y → Y` is acyclic and `1`-aspherical | missing | needs 2.1 and 1.16 | 300 |
| XV.2.4 | `A'{t} = A' ⊗ A{t}` for `A'` finite | missing | cheap: Stacks henselization of pairs | 100 |
| XV.2.5–2.6, 3.1–3.3 | fibres of `Spec A{t}` have no prime-to-`p` coverings | missing | Abhyankar's lemma and lemmas on normal rings; part of 2.1 | 2000 |
| XV.4.1 | flat with separable fibres: locally `0`-acyclic | partial: finite presentation | locally noetherian case (EGA IV 18.9.8) | 800 |
| XV.4.2 | any `X → Y`, `Y` discrete | partial: locally, not universally | base changes of `Spec k` | 250 |
| XV.4.3 | such `g` give effective descent of étale sheaves | missing | 4.1 and VIII.9.4 | 250 |

## XVI (smooth base change, purity, comparison)

30 numbered statements. None proved in full; 1.1, 1.2, 1.6, 2.2, 2.3, 3.3, 3.5 and 3.7 in part (1.2 for sets and abelian sheaves).

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| XVI.1.1 | base change along a locally acyclic `g` | partial: degree 0, flat `g` | degrees ≥ 1; groups | 2500 |
| XVI.1.2, 1.6, groups | `q = 1` for ind-`L`-groups | missing | needs XV.2.1 for groups | 1500 |
| XVI.1.6, abelian | same cohomology over a larger separably closed field | partial: complexes, `X` quasi-compact and quasi-separated | cheap: pass to `Sheaf.H`; any `X` | 150 |
| XVI.1.5 | `Spec K → Spec k` is locally acyclic | partial: over `k` itself, degrees 0 and 1 | after any base change | 400 |
| XVI.2.1, 2.3 | `f` proper, locally acyclic: `R^q f_* F` locally constant | partial: 2.3 for complexes, or `f` smooth | 2.1 by degrees `≤ n`; sets and groups (misprint in 2.3: `1` for `n`) | 450 |
| XVI.2.2 | proper smooth: `R^q f_* F` locally constant | partial: modules. Slip in wording: SGA forgets "`F` locally constant", which 2.1 says | sets and groups | 800 |
| XVI.2.4–2.5 | normal base; all fibres have the same cohomology | partial: 2.5 for `f` smooth | 2.4; 2.5 for locally acyclic `f` | 400 |
| XVI.3.2–3.2.2 | `f^*F = j_* j^* f^*F`, `U` dense in fibres | missing; normal crossings case in SGA 1 XIII | cheap: redo `restrictsBijectively_fst_complement` for any fibrewise dense open | 350 |
| XVI.3.3–3.4 | étale coverings extend across codimension 2 | partial: normal noetherian base (SGA 2 XIV.1.20) | any base; 3.4 | 1000 |
| XVI.3.5 | relative Abhyankar lemma | partial: SGA 1 XIII.5.5, normal base or characteristic 0 maximal points | any base; in progress | 400 |
| XVI.3.6 | `R¹j_* j^*F` in codimension 1, groups | missing | Stacks has an abelian case | 800 |
| XVI.3.1, 3.7–3.8.1, 3.10 | smooth pairs; cohomological purity over any base | partial: 3.7 over algebraically closed `k`, `ℤ/ℓ` | general base; base change; twist by `μ_n` | 3500 |
| XVI.3.9 | absolute purity over a perfect field | partial: `k` algebraically closed | from 3.7 by base change to the algebraic closure | 400 |
| XVI.4.1–4.6 | Artin comparison | missing | cheap for `X` projective over `ℂ`: Weil `pc_of_isProjective`; general case needs resolution | 5000 |
| XVI.5.1–5.2 | finiteness in characteristic 0; smooth `X`, locally constant `F` | missing | 5.1 needs resolution; 5.2 needs XI.3.3 and 3.7; curves: Stacks 03SD | 5000 |

## XVII (cohomology with proper supports)

133 numbered statements (11 theorems, 57 propositions, 38 lemmas, 7 corollaries, 20 definitions): about 12 proved
(3.2.1, 3.2.2, 5.2.3, 5.2.4, 5.2.6, 5.2.8, 5.2.8.1, 5.2.9, 5.2.10, 5.3.6, 5.3.8; 5.1.17 is defined), 8 in part. Everything proved is for a constant ring `Λ`; SGA has a sheaf of rings.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.1.3–1.1.16 | exact functors, signs, multiple complexes, truncations | missing | cheap: mathlib `HomologicalComplex.truncLE`, `mapBifunctor`; many-variable sign rules 1.1.6–1.1.9 are not there | 400 |
| 1.2.1–1.2.10 | derived functors object by object; finite dimension | missing | cheap: `Functor.IsRightDerivedValueAt`, `hasDerivedFunctors_of_enough_acyclic_objects` | 400 |
| 2.1.1–2.4.3 | triangulated categories over a base; trivial duality 2.3.7 | missing | everything over a base; one map: Stacks `derivedAdjunction` | 2000 |
| 3.2.3, 3.2.6 | the category `(S)`; pairs and triples compactify | partial: 3.2.6 (ii) (3.2.2 is proved, target as base) | the category `(S)`; pairs and triples | 120 |
| 3.3.2, 3.3.4 | gluing functors for open immersions and proper maps | missing | the abstract lemma (Stacks proves 5.1.8 without it) | 900 |
| 4.1.1–4.1.9 | flat sheaves, derived tensor product, Tor-dimension | missing | cheap: 03EY, 03EX, `derivedTensorProduct`, `HasTorAmplitude` | 250 |
| 4.2.2–4.2.13 | Godement resolutions from points | missing | étale sites; Stacks has topological spaces | 800 |
| 4.3.1, 4.3.2 | proper base change, tensored with a bimodule complex `L` | partial: without `L`, constant commutative ring | add `L` | 200 |
| 5.1.2 | base change for `j_!` | missing (5.1.6 is proved, for a constant ring) | cheap: Stacks `ExtensionByZeroBaseChange` | 40 |
| 5.1.8, 5.1.13, 5.1.14 | `Rf_!` exists, is unique, respects composition | partial: on `D(X)` for a torsion ring: independence, composition; associativity on `D⁺_tors` | uniqueness; associativity on `D(X)`; one packaged pseudofunctor | 350 |
| 5.1.8.1 | spectral sequence of a composite | partial: `RΓ_c(U, K) = RΓ_c(S, Rf_! K)` over a field (5.1.17 is proved) | the spectral sequence, any base | 120 |
| 5.1.7, 5.1.15 | sheaf of torsion rings on the base | missing | all of 5.1–5.3 again, for sheaves of rings | 3000 |
| 5.1.11, 5.1.12, 5.2.7 (i), 5.3.7 | `f_!` for pointed sets, `R¹f_!` for groups | missing | the whole non-abelian version | 1200 |
| 5.2.5 | base change map: two base changes in a row | missing (5.2.3, 5.2.4 are proved on `D⁺_tors`) | by hand | 100 |
| 5.2.11 | `Rf_*` on a site keeps Tor-dimension `≤ d` | missing (5.2.10 is proved, `Λ` constant) | new | 400 |
| 5.3.3–5.3.5 | over `ℂ`, étale and classical `Rf_!` agree | missing | classical direct images; XVI 4.1 | 3000 |
| 5.3.6 | constructibility, `A` left noetherian | partial: `A` commutative | noncommutative `A` | 300 |
| 5.4.2–5.4.4 | Künneth formula for `Rf_!` | partial: 5.4.3 as an isomorphism, `Λ` constant and commutative, schemes quasi-compact and quasi-separated | the Künneth arrow; finite families | 800 |
| 5.5.23, 5.5.24 | Tor-dimension and isomorphisms seen at residue fields | missing | algebra; noetherian induction | 200 |
| 5.5.1–5.5.35 (rest) | symmetric Künneth 5.5.21 | missing | derived `Γⁿ`, symmetric powers of schemes, the whole proof | 6000 |
| 5.5.36 | `p`-linear maps and divided powers | false as printed (`k = 𝔽₃`, `K = 0`, `L = k`, `F = 2`, `n = 2`); true for `k` algebraically closed, the only case SGA uses. 5.5.37 has the same slip; its correction is proved | derived `Γⁿ` | 400 |
| 6.1.1–6.1.4 | `f_!` as sections with proper support; exactness, composition | missing | cheap: `fShriekSubsheaf`, `properSupportFunctor_exact`, `properSupportFunctor_compIso` (bounded site, abelian); pointed sets are new | 300 |
| 6.2.2–6.2.11 | trace for flat quasi-finite or weighted maps; étale case | missing | cheap: 0GKI, `weightedTrace`, 0F3E, `etaleFShriekAbPullbackAdjunction` (bounded site); uniqueness and 6.2.9 are new | 500 |
| 6.3.2–6.3.31 | traces for `𝔾_m`-like coefficients; trace of a torsor | missing | symmetric powers and norms of schemes; all of it | 4000 |
| 7.0.3–7.3.6 | `Rf_!` without a compactification; Chow's lemma 7.0.6 | missing | cheap for 7.0.6: 0202; rest not needed after Nagata | 1500 |

## XVIII (global duality)

67 numbered statements (7 theorems, 13 propositions, 35 lemmas, 7 corollaries, 5 definitions): 7 proved
(2.1, 2.7, 3.1.4, 3.1.6, 3.1.7, 3.1.10, 3.1.12.3), 3 in part; also parts of the unnumbered paragraphs 3.1.13, 3.1.14 and 3.2.6. Constant ring `Λ` throughout.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.1.2–1.1.5 | trace for curves over an algebraically closed field | missing | cheap for smooth curves: `exists_linearEquiv_compactSupportSheafCohomology_two_coverCompactification`; then multiplicities, non-reduced curves | 500 |
| 1.1.6–1.1.9 | trace for flat curves over any base | missing | gluing, base change; Stacks `topLowerShriekTrace` covers elementary fibrations over `k̄` | 2500 |
| 1.2.2–1.2.15 | torsors on a projective bundle | missing | all; Stacks has only torsors and line bundles | 3000 |
| 1.3.4–1.3.18 | integrating torsors along a curve | missing | all | 3000 |
| 1.4.2–1.4.23 | Picard stacks are two-term complexes | missing | all | 2500 |
| 1.5.2–1.5.15 (rest) | universal coefficient formula for curves | missing | all; needs 1.3 and 1.4 | 2500 |
| 1.5.9 | sections on a fibre lift, `S` affine | false as printed: `S = Spec ℤ`, generic point, `X̄ = ℙ¹`, `Y = ∅`. A note in the new edition corrects it: `S` is local with closed point `s` | the corrected form; Serre vanishing | 300 |
| 1.6.1–1.6.5 | sections of `𝔾_m` equal to 1 on `Y`; generalized Picard group | missing | cheap for 1.6.1 with `Y` empty: Stacks `kummerSequence_shortExact_bigEtale`; Picard group is new | 800 |
| 1.6.8 | connected neighbourhood of a section | partial: `f` quasi-compact and quasi-separated | any smooth `f` | 80 |
| 1.6.6, 1.6.7, 1.6.9 | covers that kill `H¹_c` of a curve | missing | duality on open curves (Stacks `CurveOpenDuality`); spreading out over `S` | 1000 |
| 2.2 | `R^{2d}f_!` from a family of étale maps | missing. Slip in wording: the family must cover `X` (its proof uses XVII 6.2.9, which says "surjective") | XVII 6.2.9 | 150 |
| 2.3 | Cohen–Macaulay locus | partial: open and fibrewise dense; 2.4 is proved | relatively of finite presentation | 80 |
| 2.5, 2.6 | linking two systems of parameters one step at a time | missing | algebra; prime avoidance | 250 |
| 2.8–2.13 | the trace `R^{2d}f_! f^*F(d) → F` (2.9) | missing | all; needs 1.1.6, Tate twists, XVII 6.2 | 4000 |
| 2.14, 2.14.2, 2.14.4 | locally, low degrees of `Rf_!` can be killed | missing | needs 1.6.9, 2.9; `lowerShriekLowDegreeInput` covers fibrations over `k̄` | 1500 |
| 3.1.1 | torsion sheaves are limits of constructible ones | partial: abelian sheaves and sets, in two parts (limit of constructibles; `Hom` commutes) | groups; the category of ind-objects | 200 |
| 3.1.2, 3.1.3, 3.1.4.8, 3.1.5 | explicit complexes for `Rf_!` and `Rf^!` | remark: 3.1.4 is proved another way | cheap for 3.1.3: 0F5Y | 600 |
| 3.1.8 | quasi-finite `f`: `Rf^!` derives `f^!`; closed, étale cases | partial: open immersions | cheap: 0F5N (bounded site), `etaleFShriekAbPullbackAdjunction`; link `Rf_! = f_!` | 400 |
| 3.1.12, 3.1.12.1, 3.1.12.2 | induction isomorphism; change of rings; `RHom(f^*K, Rf^!L)` | missing | cheap for 3.1.12.1: 0GL6; 3.1.12.2: projection map natural in `E`; 3.1.12: bimodules | 600 |
| 3.1.13, 3.1.14 | composition and base change for `Rf^!` | partial | three-fold composition on `D`; last paragraph of 3.1.14 | 350 |
| 3.1.15–3.1.20 | stalks of `Rf^!` by neighbourhoods; isomorphism test | missing | 3.1.17 (ii), (iii); 0GLK (proved) is close to (i) | 600 |
| 3.2.1–3.2.5 | Poincaré duality `Rf^! = f^*(d)[2d]`, `f` smooth | missing | needs 2.9, 2.14, 3.1.17 | 1500 |
| 3.2.6 | duality over `k̄` for lisse `ℤ/n`-sheaves | partial: `X` proper connected, `n` prime | open `X`, any `n`, the twist; `poincareDualityCore_of_isAlgClosed` is a start | 800 |

## XIX (excellent schemes of equal characteristic)

29 numbered statements (8 theorems, 8 corollaries, 12 lemmas, 1 definition): none has its own Lean file; special cases of 3.2
and 6.1 are proved in XVI and XIV. SGA uses resolution of singularities. Popescu's theorem (07GC, proved in Stacks as
`Stacks.Smoothing.indSmooth_of_isRegularRingMap`) should replace it in §§1–4: regular rings become limits of smooth ones. Not checked in Lean.

| Item | SGA says | State | What is missing | Lines |
| --- | --- | --- | --- | --- |
| 1.1 | cohomology of `A{x}[1/x]` | missing | purity for a smooth divisor over any base (XVI 3.7) | 800 |
| 1.3 | regular strictly local `A`: `H¹(U, μ_n) = ℤ/n` | missing | cheap: Kummer IX 3.2, IX 3.3; `IsRegularLocalRing.uniqueFactorizationMonoid` gives `Pic U = 0` | 200 |
| 1.2, 1.4, 1.5, 2.1–2.5 | purity for `A[1/x]`, `A` regular strictly local | missing | Popescu over `ℚ` or `𝔽_p`, limits (VII 5.7), XVI 3.7 over a field | 1500 |
| 3.1, 3.2 | purity for regular pairs of codimension `c` | partial: smooth pairs over `k̄`, `ℤ/ℓ`, Ext form (XVI 3.7) | 2.1 and induction on `c`; locally constant `F`; sheaf form | 1500 |
| 3.3, 3.4 | canonical isomorphism with the Tate twist `μ_n^{⊗c}` | missing | twists, local fundamental classes, uniqueness | 1500 |
| 4.1 | regular morphisms are locally acyclic | missing | Popescu, XV 2.1 and limits | 600 |
| 4.2, 4.3 | base change along a regular morphism | partial: smooth `g` (XVI 1.2) | cheap: Popescu 07GC, XVI 1.2 and limits VII 5.7 | 500 |
| 5.1, 5.2 | `R^q f_*` keeps constructible sheaves, `f` of finite type | partial: `f` proper (XIV 1.1) | resolution, or Gabber's method | 8000 |
| 6.1, 6.1 bis | affine `f`: `R^q f_* F = 0` in high degrees | partial: finite type over a field (XIV 3.1) | excellent base; Gabber's affine Lefschetz theorem | 6000 |
| 6.2, 6.3 | `cd_ℓ U` and `cd_ℓ R(A)` at most `cd_ℓ k + dim A` | missing | cheap weak form `2d − 1`: `isTorsionVanishingBound_opens_spec`, `fractionFieldVanishingBound`; sharp needs 6.1 | 500 |
| 6.4 | `cd_ℓ X ≤ cd_ℓ R(X) + dim X` | missing | needs 6.3 | 300 |
| 6.5–6.8, 7.1, 7.4, 7.5 | steps of the proof of 6.1 | missing | only useful with 6.1 | 2000 |
| 7.3 | power series that become `p`-th power series | missing | self-contained algebra in characteristic `p` | 300 |
