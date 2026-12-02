---
updated: 2026-12-02
---

# SGA 3: plan against mathlib and the Axiom Math libraries

Status (sga3-0, 2026-12-02): 0a, 0c (a), (b), (d), (e) and the groupoid half of (c) are done; of
phase 1, parts of I §§1, 2, 4, IV §§1–5.1 and 6.1–6.3, V 4.1 and VI_A. Details and what is left:
`notes/log/2026-12-02-sga3-0-group-scheme-layer.md`. Quotients use `IsFppfCoequalizer`.

Condensed from a read-only scoping run (axiom-1202's agents, 2026-12-02) that mapped SGA 3
Exposés I–XXVI to mathlib, the Stacks Project in Lean at 012108f61 and Weil at 27cdb20.
Re-check matches against the code before relying on them; the per-exposé tables with signatures
were in a scratchpad file and are not kept. Edit this file in place.

## 1.1 Summary table

"Tagged" counts main statements with at least one SGA-3 tag (`coverage3.txt`). "By content" is the reader's judgement,
and it is the figure to trust. From VI_B on, almost every tag sits on a background lemma.

| Exposé | Topic | Tagged | By content | Where it is | Main gaps | Transfer | New math (below XL) | XL / not advised |
|---|---|---|---|---|---|---|---|---|
| **I** Structures algébriques; cohomologie des groupes | group functors, representability, Hopf algebras, W(F)/V(F), G-𝒪-modules, Hochschild cohomology | 41/61 | ~35%: 19 exact, 12 partial, 30 missing | mathlib Yoneda, `GrpObj`, `yonedaGrp` (fully faithful, essential image = representables), `PresheafOfModules`, `hopfSpec` (affine base); Stacks W(F) (06VN), V(F) = Spec Sym, `EquivariantModule` (03LF–03LL, 077S), coinduction 07TR; G_m-actions ↔ ℤ-gradings 0EKJ–0EKL (untagged, = 4.7.3 for G_m) | invariant/normalizer/centralizer functors; Hopf algebras over a non-affine S; comodules (nowhere); D_S(M) beyond affine S; all of §5 (Hochschild H^n, 5.3.3) | M (~1.5–2k) | L–XL (~7–12k) | — |
| **II** Fibrés tangents; algèbres de Lie | I_S(M), T_{X/S}, Lie(G/S), Ad, bracket | 10/84 | ~10%, all partial | Stacks tangent spaces at points 0B2A–0B2F, 0BF5 (d(mult) = addition), `zpow_tangentMap_apply_at_identity`, 047I (Ω_{G/S} ≅ f^*ω), 0CKF (groupoids in spaces, bounded site); repo `MulNCotangent`, SGA 1 III 5.1/6.1 | **No Lie algebra functor Lie(G/S) with bracket exists in any library.** Also missing: Ad, II 4.7–4.11, Lie(D(M)) | M (~1–1.5k) | XL (~8–15k) | — |
| **III** Extensions infinitésimales | lifting homomorphisms, group structures and subgroups over thickenings; H²/H³ obstructions | 25/85 | ~15%: 8 exact, 12 partial, 65 missing; all in §0 (= SGA 1 III) | repo `SGA1/ExposeIII` (`ExtensionPseudoTorsor`, `exists_extension_of_isNilpotent`, `exists_smooth_lift_of_isAffine`); Stacks 04FJ, 0D14, 07M8 | Hochschild cohomology of group functors; §1 extension calculus (even mathlib's group-theoretic H¹/H² ↔ extensions is a TODO); 2.1, 2.4–2.5, 3.x, 4.x | M (~0.7–1.2k) | XL (≳ 9k) | — |
| **IV** Topologies et faisceaux | effective epimorphisms, sieves, topologies, sheafification, quotient sheaves, torsors, fpqc/fppf | 96/145 | ~42%: 61 exact, 38 partial, 4 prerequisite, 42 missing | mathlib `Sites/*` (4.1–4.3 almost verbatim), `EffectiveEpi`, `EquivalenceRelation`, `Scheme.fpqcTopology`/`fppfTopology` (subcanonical); Stacks `IsUniversalEffectiveEpiFamily`, 02W5, 03O1, 0245/0247, `IsFpqcTorsor`; repo `IsTorsorObj`, `H1`, `Torsor*` (IV 5.1) | (M)-effectivity 3.4–3.5; 4.4.9–4.4.11 for sheaf categories; quotient sheaf of a relation of type (M), 4.6–4.7 (only special cases on Stacks' bounded site); 5.2–5.3 quotients of sheaves of groups and Noether; 6.2, finite étale topologies, homogeneous spaces 6.7 | M (~2–3k, with the shared quotient layer) | L (~8–9k) | — |
| **V** Construction de préschémas quotients | quotients by finite locally free groupoids | 17/24 | ~35%: 6 exact, 10 partial, 8 missing | **Stacks 07S6 `exists_schemeQuotient` proves V 4.1(iv) unconditionally** (equivalence relations; weaker orbit hypothesis; fppf representability included); 03BJ–03BM, 0DUP (affine groupoids); 07S7 (free actions); repo SGA 1 V.1.8 (`isAdmissible_of_forall_exists_isAffineOpen`: 4.1 for finite constant groups, non-free actions, any X) and VIII.7.6/7.7 | 4.1(i)–(iii) for non-affine groupoids that are not equivalence relations; 5.1 (the repo has the norm argument); 6.1, 7.1–7.3, 8.1, 9.0, 10.3–10.4 | M (~1k) | L–XL (~7–10k) | — |
| **VI_A** Groupes algébriques | groups over a field or artinian base, G⁰, G/H | 24/44 | ~25%: 6 exact, 5 special case, 17 partial, 16 missing | Stacks `GS/OverField/`: `identityComponent` (0B7R, no finiteness hypothesis), 0B7P/0B7Q/047M; 047T (0.5.2, untagged); 047N/047P/047R; **VI_A 6.9 in full** (`isReduced_of_grpObj_of_charZero`, Perrin); mathlib `smooth_of_grpObj` | **G/H as a scheme (3.2)**: it exists only as an algebraic space (06PH, bounded site). Also missing: §4, 5.4–5.6, the artinian-base layer, homogeneous spaces, Perrin's §6 over arbitrary k | S–M (~0.5–0.9k) | L–XL (~9–16k) | — |
| **VI_B** Préschémas en groupes | group schemes over a base | 81/153 | ~9% exact or special case (14); 49 partial; 90 missing | Stacks 047G (5.1), 047N (1.6.1), 047I, centre 0BF8, 05A9 (11.8.2), finitely generated Hopf subalgebras (11.12); `ClosedSubgroupScheme`/`OpenSubgroupScheme` (047D); `neutralLocus` (055K) with openness 055R and constructibility 055P (untagged, never applied to groups) | G⁰ as a subgroup functor over S (§3); §§5–8 (separation, normalizers, generated and commutator subgroups, solvable/nilpotent); comodules and the GL_n embedding (§11); §§12–13 | M (~1.5–2.5k) | XL (~20–33k) | 12.4 (Chevalley's structure theorem) |
| **VII_A** Étude infinitésimale | differential operators, Dist(G), Frobenius, height 1 ↔ p-Lie algebras | 11/26 | ~15%: 2 exact, 5 partial, 19 missing | Stacks differential operators 09CI–09CT, 0G37, 0G45, 0G46 (three levels); Frobenius and its twists 0CC7/0CC9/0CCG; mathlib coalgebras/Hopf algebras; `unramified_zpow_id_left_of_isUnit` (8.4, commutative G) | Dist(G); Frobenius kernels, height, Verschiebung; **restricted Lie algebras (in no library)**; PBW; the Hopf structure on U(𝔤); §5–§8.1 | M (~1.5–2k) | XL (~17–30k) | — |
| **VII_B** Groupes formels | formal groups, Cartier duality | 13/97 | ~7%: 2 exact, 3 special case, 16 partial, 76 missing | Stacks 0AMU (completed ⊗), 0AHZ (Spf fully faithful), 05D5, 03QR, 047N; mathlib 1-dimensional `FormalGroup` | pseudocompact modules, formal varieties and groups, Cartier duality of formal groups, Dieudonné–Cartier | M (~0.5–1k) | XL (~20–30k); L if formal groups over a field are taken as cocommutative Hopf algebras | general pseudocompact base |
| **VIII** Groupes diagonalisables | D_S(M), Cartier duality, graded modules | 18/50 | ~12%: 5 exact, 14 partial, 31 missing | mathlib `Spec R[M]` is a commutative group scheme over an affine base (`MonoidAlgebra.instHopfAlgebra`, `liftMulEquiv`), Cartier duality over a domain; Stacks G_m and μ_n as `GrpObj` over any S, constant groups, 0EKJ–0EKL; repo 1.7.2 (`RepresentsOver.descend`), 4.4 (`h1GmMulEquivPic`), 4.5 (`isLocallyTrivial_Gm`); 6.4 via 05PF/07AI | D_S(M) over a general S; biduality; exactness (§3); torsors ↔ graded algebras (§4); free quotients (§5); §7 | S–M (~0.8–1.1k) | L (~9–11k) | — |
| **IX** Type multiplicatif: homomorphismes | rigidity, density, Hochschild H² | 13/60 | ~3% (4 partial) | character independence; density for a single open | the definitions themselves (multiplicative type, torus); Hochschild cohomology; rigidity; density; factorization | S (~0.7k) | L–XL (~10–11k) | — |
| **X** Type multiplicatif: isotrivialité | classification, quasi-isotriviality | 25/62 | ~10%, all background | 2.0 (topological invariance), 4.0 (henselian finite étale), 5.4 (= 02W8) | classification by π₁-modules; rigidity; quasi-isotriviality; twisted constant groups; 5.16 (isotriviality over normal bases) | S (~0.75k) | XL (~13–15k) | §6–7 (enlarged fundamental group, ~5k+) |
| **XI** Critères de représentabilité | Hom(H,G), subgroups of multiplicative type, centralizers | 19/45 | ~25% (§1, 3.2, 3.4) | mathlib/Stacks smooth/unramified/étale; `Scheme.LocalRepresentability`; lfp ⇔ limit-preserving; 6.8 via 07AI (with a purity hypothesis) | formal smoothness of Hom(H,G) (§2); the scheme of subgroups of multiplicative type (§4); centralizers and normalizers (§5) | S (~0.85k) | XL (~12–14k) | — |
| **XII** Tores maximaux, Weyl, Cartan | | 11/68 | ~3% (partial only: 4.4.2, 9.4) | — | everything; it rests on Borel's theory over k̄ ("BIBLE") | S–M | XL (~10–14k) | BIBLE proofs |
| **XIII** Éléments réguliers (corps) | | 5/38 | ~10% | mathlib Lie `engel`, `normalizer_engel`, rank, existence of Cartan subalgebras (§4, Lie-algebra level) | group level (§1–3, §5–6) | S | XL (~6–8k) | — |
| **XIV** Éléments réguliers (général) | | 14/70 | ~5% | mathlib Engel, Fitting | 1.1, 2.16 (the scheme of Cartan subalgebras; use Stacks' Grassmannian), 3.9–3.11, 3.20, 6.10 | S | XL (~10–14k) | — |
| **XV** Sous-tores, sous-groupes de Cartan | | 17/69 | ~7% | 1.4 (0AQG via Spf); Quot 0DPA (unconditional) for §5–6 | lifting and characterization of subtori; representability; Cartan subgroups | S + L (~2k of Hilbert-scheme transfer) | XL (~12–16k) | — |
| **XVI** Rang unipotent nul | | 1/29 | ~3% | 047T; algebraic-space quotients | everything | M | L–XL (~6–9k) | — |
| **XVII** Groupes unipotents | | 10/74 | ~5% | G_red results, comodule finiteness, A[n] for abelian varieties | α_p, unipotent groups, extensions, Hochschild cohomology | S | XL (~10–15k) | — |
| **XVIII** Théorème de Weil | group from a birational group law | 5/26 | ~10% (§1) | mathlib `Scheme.RationalMap`, Stacks `PseudoMorphism`, scheme-theoretic density. **The Perrin `RationalGroup*` files are not Weil's theorem** (`GS/OverField/SmoothCharacteristicZero.lean:71`) | 3.7, 3.13 | S (~0.35k) | L (~5–7k) | — |
| **XIX** Réductifs: généralités | | 2/37 | ~3% | 2.1 can be assembled from `smooth_of_grpObj` and geometric irreducibility | the definition of reductive group, roots, maximal tori | S | L (~3–5k on top of prerequisites) | — |
| **XX** Rang semi-simple 1 | | 2/47 | 0% | GL₂ | everything | S | L–XL (~5–10k) | — |
| **XXI** Données radicielles | root data, Weyl group, Dynkin diagrams | 42/182 | **~36%: 39 exact, 26 partial, 117 missing** | mathlib `RootPairing`/`RootDatum`, `Base`, `weylGroup`, `Hom` (as in SGA 6.1), root strings, `cartanMatrix_isFiniteCartan`, `equivOfCartanMatrixEq` | positive systems and chambers; W generated by simple reflections; Coxeter presentation; isogenies, weights, adjoint/simply connected; Aut = W ⋊ E; Dynkin classification | M (~1–1.3k) | L–XL (~11–21k) | — |
| **XXII** Déploiements, sous-groupes, quotients | | 7/141 | ~3% | centre over a field; H¹(G_a) = 0 on affine schemes | everything | S | XL (~12–20k) | — |
| **XXIII** Unicité des groupes épinglés | | 4/48 | 0% | — | everything | S | L–XL (~6–12k) | — |
| **XXIV** Automorphismes | | 8/82 | ~2% | the repo's torsor layer, for forms | everything | S | L–XL (~8–15k) | — |
| **XXV** Théorème d'existence | | 0/14 | 0% | Geck construction (Lie-algebra analogue only) | everything | — | — | XL (~4–12k); not before XXIII |
| **XXVI** Sous-groupes paraboliques | | 1/92 | 0% | — | everything | S | XL (~8–15k) | — |

**Rough totals.**
- **Coverage.** Of 1,953 main statements, about 195 (10%) are exact or more general, about 250 (13%) partial, and
  about 77% missing. The coverage sits in I, IV, V, VI_A and XXI. From VIII on, apart from XXI, it is ≤ 12% per
  exposé and almost all background.
- **Transfer** ≈ 19–26k lines. About 3–5k of it is the shared group-scheme layer (§1.4).
- **New mathematics** ≈ 270–415k lines. This is the sum of the readers' estimates. Where a reader noticed a shared
  prerequisite, it is counted once (tori, Lie(G), Hochschild cohomology, quotients).
- **Not in SGA 3 but assumed by it:**
  - Borel's theory of smooth affine groups over k̄ (the "BIBLE": Jordan decomposition in G(k̄), Lie–Kolchin, the
    fixed-point theorem, conjugacy of Borel subgroups and maximal tori), ≈ 25–50k;
  - Chevalley–Barsotti and Rosenlicht, ≈ 5–10k.
- **Comparison with SGA 4** (≈ 20–25k transfer, 100–150k new math): SGA 3 needs 2–3 times as much new mathematics,
  and the libraries thin out after Exposé VI.
- **The cheap high-value core** is phases 0–1 below, ≈ 15–20k lines and mostly transfer. It gives the repo:
  - a group-scheme layer shared with SGA 1 XI and SGA 4;
  - SGA 3 I–V in large part;
  - the field-level results of VI_A/VI_B;
  - the combinatorial XXI.

## 1.2 Cross-cutting findings

**SGA 3 after Exposé VI has no Lean foundation.** No library has any of the following:
- groups of multiplicative type, tori or diagonalizable groups beyond G_m, μ_n and affine `Spec R[M]`;
- a Lie algebra functor Lie(G/S) with Ad and bracket;
- Hochschild cohomology of group functors (mathlib lists even group extensions ↔ H² as TODO,
  `GroupTheory/GroupExtension/Defs.lean:43–52`);
- comodules over a Hopf algebra;
- restricted Lie algebras, PBW, or the Hopf structure on U(𝔤);
- Frobenius kernels;
- scheme-valued quotients G/H, even over a field;
- maximal tori, Cartan, Borel or parabolic subgroups, or reductive groups.

Mathlib's Lie theory and root systems are pure algebra and combinatorics. They become usable for SGA 3 only once Lie(G)
and split tori exist. All of these are absent from Weil too.

**What is strong.**
- Mathlib's site theory (IV §§1–4.3).
- Stacks' quotients by finite locally free equivalence relations (07S6, V 4.1(iv)).
- Stacks' affine groupoid quotients (03BJ–03BM).
- Stacks' group schemes over a field with no finiteness hypothesis (identity component 0B7R, 047x, Perrin's char-0
  reducedness), and its differential operators (09CI–09CT).
- Mathlib's Hopf algebras over an affine base (`hopfSpec`, `R[M]`).
- Mathlib's root pairings (XXI).
- The repo's torsor layer (`Foundations/Etale/Torsor*`, `GroupObjectTorsor`), which is SGA 3 IV §5.1 already.
- The repo's fpqc descent (SGA 1 VIII; `Foundations/QuasiCoherent/Descent*`).
- The repo's quotients by finite groups (SGA 1 V.1.8). This is SGA 3 V 4.1 for finite constant groups with non-free
  action. The V reader missed it; it is added to Part 2.

**One group-scheme framework is already shared.**
- Every matched declaration, in all three libraries and the repo, uses mathlib's internal group objects in the cartesian
  monoidal category `Over S` (`Over.cartesianMonoidalCategory`). It is spelled four ways:
  - bundled `Grp (Over S)`;
  - `[GrpObj G]` with `G : Over S`, the repo's spelling (78 occurrences);
  - `[GrpObj (Over.mk f)]`;
  - `GrpObj (X.asOver S)`.
- Stacks' functor-of-points `GroupSchemeOverPoints` (`GS/Defs.lean`, 022S) is only a bridge and occurs in no matched
  result.
- Subgroups are Stacks' `ClosedSubgroupScheme`/`OpenSubgroupScheme` over `Grp (Over S)` (`GS/Subgroups/Defs.lean:56,66`).
- Groupoids are Stacks' `GroupoidScheme S`, with `groupoidSchemeOfGrp` as the bridge from groups.

**Two fppf models, and the repo uses neither for quotients.**
- **[L]** is mathlib's large site: `Scheme.fppfTopology`/`fpqcTopology : GrothendieckTopology Scheme.{u}`
  (`AlgebraicGeometry/Sites/Fpqc.lean:53,75`), subcanonical, sliced by `.over S`.
  - `Type u` sheaves exist as a full subcategory.
  - Sheafification only lands in `Type (u+1)`.
  - Mathlib's `GrpCat` lacks the colimits needed to sheafify sheaves of groups directly.
- **[B]** is Stacks' bounded `BigFppfSite.{u}` / `BigFppfOver B S hS`.
  - It is essentially small, so `Type u` presheaves sheafify (`BigFppfOver.hasSheafify_type`).
  - Quotient sheaves (02VG), algebraic spaces (`IsAlgebraicSpace`, 025Y), group quotients 06PH, 0CQJ
    (torsors ≃ principal) and Quot/Hilbert (0DPA) live here.
  - There is only a restriction functor from [L] to [B], no equivalence.
  - 07S6's final statement quantifies over all sites (`B`, `hS`, size bound).
- **The repo** stays on [L] with `Type u` sheaves and never sheafifies. It describes quotients through functors of points
  plus descent: `RepresentsOver.descend`, `IsExactSeq`, `contractedPresheaf`. This is SGA's own strategy in IV 4.6.6 and
  5.1.7.
- **H¹(S, G) with values in a group scheme exists only in the repo** (`H1 (fpqc S) (yonedaGrpObj G)`, the fppf
  version being identical). As a sheaf of groups, G/H exists nowhere.

**Tags overstate coverage.**
- 3,316 of the 5,851 rows are index registrations, and 2,699 of those name mathlib background (e.g.
  `add_to_sga "3 X 1.1" DistribMulAction`).
- The readers found ≈ 400 rows wrong or overclaiming, plus ≈ 90 on `private` declarations or local instances (69 in
  VI_A/VI_B). Worst examples:
  - abelian-variety `torsionScheme` tagged VIII 3.5 and X 3.6 without qualifier;
  - Cartier's theorem tagged VIII 7.1;
  - VII_A 8.4/8.5.1 "more general" on the char-0 smoothness theorems;
  - VIB 5.5 on quasi-projectivity, which assumes 5.5's own conclusion;
  - ~20 groupoid-definition rows on V 1.2;
  - `charpoly` lemmas on X 7.3;
  - XIV 3.21 on `IsAzumaya`;
  - XXIV 1.13 ×4 on Ext comparisons;
  - the unconditional 06PH theorem is untagged while its conditional variant is tagged.

  Each part ends with its list. The list is worth sending upstream.

**Untagged matches worth upstream tags.**

| SGA 3 item | Lean match |
|---|---|
| I 1.4.1 | `overEquivPresheafCostructuredArrow` |
| I 4.7.3 for G_m | 0EKJ–0EKL |
| I 5.3.1.1 | 07TR |
| II (Lie(G/S, M) ≅ Hom(ω, M)) | 0CKF |
| V 3.1 | 02VH |
| V 4.1.1 | `projectiveNorm_mem_iff_exists_comap_eq` |
| VI_A 0.5.2 | 047T |
| VI_B §3 | 055K/055P/055R |
| VII_A | 0G45, 09CT |
| VII_A 8.4 (commutative case) | `unramified_zpow_id_left_of_isUnit` |
| XIII 4.1 | mathlib `engel` |

**Translation caveat (VII_A 8.4).**
- The editors' note (N.D.E.) of the Gille–Polo edition changes "étale at the origin" to "étale" for any algebraic
  group G and adds "by VI_B 1.3".
- For non-commutative G this is false: squaring on SL₂ over ℂ is not étale at diag(i, −i), because the differential
  kills the root spaces. VI_B 1.3 applies to homomorphisms, and n_G is a homomorphism only when G is commutative.
- The translator kept the text with `% typo?: … retained` (`translation/SGA3/ExposeVIIA/en-10.tex:32`). A Lean
  statement should take "étale at the origin" (the repo's `MulNCotangent`) or assume G commutative.

**Build cost (measured 2026-12-02; 21,928 Stacks oleans exist).**
- The 403 Stacks modules cited in Part 2 close over 21,845 Stacks modules, of which 4,733 have no olean.
- Most of that comes from Quot/moduli chains: `Stacks/KeelMori/KeelMoriTheorem` +1,651,
  `Quot/ModuliStableCurvesOfGenusOverField` +1,360, `Quot/ProjectiveQuot/SiteQuotProper` +1,047.
- Without `Quot/`, `Stacks/`, `Chow/`, `WeilCohomology/` and `Perfect/`: 15,992 modules, 1,345 unbuilt.
- The core is cheap:

  | modules | closure | unbuilt |
  |---|---|---|
  | `GroupScheme/` (61 cited) | 11,414 | 131 |
  | `Groupoids/` (32 cited) | 3,125 | 25 |
  | `FppfQuotient` (07S6) | 1,155 | 0 |
  | `IdentitySubgroup` (0B7R) | 99 | 0 |
  | 06PH `ArrowQuotient` | 4,724 | 8 |
  | Perrin's 6.9 | 3,996 | 46 |
  | `GroupScheme/Defs` | 3 | 1 |

**Universes.**
- Stacks' field-level group-scheme results are in `Scheme.{u}` with `k : Type u`, compatible with the repo.
- Only quotients, algebraic spaces, Quot/Hilbert, formal smoothness of functors (049S) and smoothness of G_m/μ_n as
  group spaces need [B] and `B.Contains` bookkeeping.
- Presheaves on `Over S` with values in `Type u` have no internal Hom in mathlib (it needs `Type (u+1)`). SGA's
  Hom-functors 𝐇𝐨𝐦(G, H) must therefore be defined objectwise, as SGA itself does.

## 1.3 Recommended order of attack

Each phase assumes the earlier ones, and lines are rough. Value comes first: phases 0–1 serve SGA 1 XI and SGA 4 as well.
Items in a phase are independent and can run in parallel.

| Phase | Work | Effort |
|---|---|---|
| **0a** | **Layout.** `lean/SGA/SGA3/Expose<N>/` with N ∈ {I, …, VIA, VIB, VIIA, VIIB, …, XXVI}, namespace `SGA.SGA3.Expose<N>`, barrels, `CheckSGA3Axioms.lean`. Extend `lean/SGA/SGA1/CONVENTIONS.md` with the conventions of §1.4 below. | S |
| **0b** | **Build.** Request the core Stacks modules: `GroupScheme/**`, `Groupoids/**`, `Topologies/Fppf/**`, `Spaces/Groupoids/{GroupSpaces,Stabilizer}`, `RingTheory/{HopfAlgebra,DifferentialOperator}`, about 1.3k unbuilt modules. Keep `Quot/`, KeelMori and the moduli chains out of the import graph unless XV §5–6 is started. Weil is not needed. | M (machine time) |
| **0c** | **The shared group-scheme layer** in `lean/SGA/Foundations/GroupScheme/` (it has 3 files now), mathlib-style (§1.4). It has five pieces: (a) the four-spellings bridge and base change `(Over.pullback f).mapGrp`; (b) group functors `(Over S)ᵒᵖ ⥤ GrpCat.{u}` with the `yonedaGrp` bridge, subgroup functors, and objectwise Hom, centralizer, normalizer and kernel functors; (c) the repo's `DescentDatum` ↔ Stacks `GroupoidScheme` bridge, and a [L]↔[B] bridge for representable and locally representable sheaves, so that 07S6/06PH/0CQJ reach [L]; (d) `D_S(M)` defined once by pulling back `hopfSpec ℤ[M]`, identified with Stacks' G_m, μ_n, constant groups, GL_n and the repo's μ_n; (e) the predicate `IsFppfQuotient`. | M–L (≈3–5k) |
| **1** | **Transfers, all S–M:** I §§1–4 (mathlib, Stacks W/V/equivariant modules); IV §§1–4.3, 5.1, 6.1–6.4; V 4.1(iv) (07S6), V 4.1 for finite constant groups (repo SGA 1 V.1.8), affine groupoids (03BJ–03BM), 4.1.1–4.2, 7.4; VI_A field results (0B7R, 047x, 6.1, 6.9); VI_B wrappers (5.1, 1.6.1, centre, 11.8.2, 11.12); VII_A §1 (differential operators) and Frobenius twists; VIII 1.7, 4.4, 4.5 (repo), G_m/μ_n; XI §1, 3.2, 3.4; XIII §4 and XIV §2 at the Lie-algebra level; XXI wrappers, with ℤ→ℚ base change of root pairings. | ≈10–14k |
| **2** | **New foundations with the widest reach** (algebra parts are upstreamable to mathlib): **(a)** Hochschild cohomology of group functors and Hopf algebras, I §5 with 5.3.3 (2–3.5k), feeding III, IX §3, XII §9 and XVII. **(b)** Comodules, field first and then over a base, with G-𝒪-modules ↔ comodules ↔ Stacks `EquivariantModule` (2–4k), feeding I 4.7, VI_B §11 and VIII §4. **(c)** D_S(M) theory, VIII §§1–4, including Cartier duality over any base and torsors ↔ graded algebras (5–7k), feeding IX–XXVI. **(d)** Lie(G/S) with Ad and bracket, II §§3–4 (8–15k), feeding II 5, III, VI_A, VII and XIII–XXVI. **(e)** Scheme-valued G/H over a field, VI_A 3.2, from 06PH plus a representability argument (3–6k), feeding VII_A and VIII–XI. | ≈20–35k |
| **3** | **Independent wins, in parallel with 2:** XXI combinatorics (positive systems, Coxeter presentation, isogenies, Dynkin classification; upstream to mathlib), L–XL 11–21k; XVIII Weil's theorem (needs only [L] fppf sheaves, flat equivalence relations and repo descent), L 5–7k; III §2 (M, after 2a/2d); the rest of V (L). | ≈25–40k |
| **4** | **Multiplicative type:** the rest of VIII; IX; X without §6–7; XI §2, §4–6; VI_B §§3–8 and 11. | ≈80–110k |
| **5** | **XII–XVII conditionally.** State Borel's theory over k̄ (BIBLE) and Chevalley–Barsotti as `…Statement : Prop` in `Foundations/` (the repo's pattern, about 245 such statements today), then prove XII–XVII from them. VII_A §§2–8 and VII_B over a field (formal groups = cocommutative Hopf algebras) go here too. | ≈90–140k |
| **6** | **Reductive groups XIX–XXVI**, only after phases 4–5. | ≈60–110k |
| — | **Not recommended now (XL):** proofs of BIBLE (25–50k) and Chevalley–Barsotti; VI_B 12.4; VII_B over a general pseudocompact base; X §6–7 (enlarged fundamental group); XXV before XXIII. | — |

**Recommended first phase:** 0a–0c plus phase 1, ≈ 15–20k lines, almost all transfer. Of phase 2, start (a)–(c) first:
they are algebra, upstreamable and short, and (c) is what SGA 1 XI and SGA 4 IX/X (μ_n, Kummer) will want.

## 1.4 Architecture: which group-scheme framework SGA 3 should use

### The frameworks on offer (measured 2026-12-02)

| | mathlib `GrpObj` in `Over S` | Stacks `GroupSchemeOverPoints` | Stacks groupoids / bounded fppf site [B] | repo layer |
|---|---|---|---|---|
| Object | `G : Over S` with `[GrpObj G]`; bundled `Grp (Over S)`; `Over.cartesianMonoidalCategory` (`CategoryTheory/Monoidal/Cartesian/Over.lean:33`) | structure (Over S, mul, group on T-points), 022S (`GS/Defs.lean`) | `GroupoidScheme S`; group algebraic spaces `GroupAlgebraicSpace` on `BigFppfOver B S hS` | `[GrpObj A]` with `A : Over S` (78 uses) |
| Functors of points | `yonedaGrp : Grp C ⥤ Cᵒᵖ ⥤ GrpCat` fully faithful, essential image = representables (`Cartesian/Grp.lean:118,132,150`); `GrpObj.ofRepresentableBy` | built in | presheaves `(BigFppfOver …)ᵒᵖ ⥤ Type u` | `yonedaGrpObj G` as a sheaf of groups on `fpqc S` |
| Affine ↔ Hopf | `hopfSpec` fully faithful over `Spec R` (`AlgebraicGeometry/Group/Affine.lean:178`); `R[M]` and Laurent polynomials are Hopf (`RingTheory/HopfAlgebra/MonoidAlgebra.lean`) | — | `globalSectionsHopfAlgebra` (qc groups over k) | — |
| Sheaves, quotients | [L] `Scheme.fppfTopology`, `Type u` sheaves (Prop), sheafification only to `Type (u+1)` | — | sheafification at `Type u`, `quotientSheaf`, 06PH, 07S6, 0CQJ, Quot 0DPA | torsors, `H1`, `IsTorsorObj`, descent, `RepresentsOver.descend`, `IsExactSeq` |
| Used by | everything matched (Stacks GroupScheme/, OverField/, Examples/, Subgroups/; repo SGA 1 XI) | nothing matched (bridge only) | V, VI_A 3.2 (as algebraic space), XV–XVI quotients, Quot | IV §5, VIII 4.4–4.5, SGA 1 XI |

### Recommendation

1. **Group schemes = mathlib `GrpObj` in `Over S`.**
   - Use `G : Over S` with `[GrpObj G]` (the repo's spelling) in statements and bundled `Grp (Over S)` for categories and
     subgroups.
   - Commutativity is `[IsCommMonObj G]`, homomorphisms are `IsMonHom`, base change is `(Over.pullback f).mapGrp`, and
     subgroups are Stacks' `ClosedSubgroupScheme`/`OpenSubgroupScheme` (immersions where SGA needs them).
   - One file bridges the four spellings.
   - Do not build on `GroupSchemeOverPoints`. SGA's "functor of points" view is mathlib's `yonedaGrp`.
2. **Group functors (SGA's Ĉ-groups) = presheaves of groups on `Over S`.**
   - They are `(Over S)ᵒᵖ ⥤ GrpCat.{u}`, valued in `Type u`/`GrpCat.{u}`, which is fine because hom-sets of
     `Over S` are `Type u`. Representable ones go through `yonedaGrp`.
   - 𝕆_S-modules are `PresheafOfModules` over the ring functor 𝕆_S.
   - Hom-, centralizer-, normalizer- and transporter functors are defined objectwise, not through internal Hom.
   - Representability theorems produce a `G : Over S` with `[GrpObj G]` and an iso to the functor.
   - Write a comparison with Stacks' quasi-coherent equivariant modules (`EquivariantModule`) once, through W's full
     faithfulness (06VN).
3. **fppf sheaves and quotients: [L] at `Type u`, no sheafification, quotients by universal property.**
   - State sheaf conditions as `Presheaf.IsSheaf (Scheme.fppfTopology.over S)` (or `fpqcTopology`), as the repo does.
   - Define `IsFppfQuotient q` for `q : G ⟶ Q`: q is an fppf covering and G ×_Q G ≅ G × H, so q is an H-torsor.
     Existence theorems (V 4.1, VI_A 3.2, VI_B §9) are then representability statements.
   - Where SGA needs a non-representable quotient sheaf (IV 4.6–4.7, VI_B §9, XVI §2), take it from Stacks' [B]
     (`quotientSheaf`, 06PH) through **one** bridge file [L]↔[B] for representable and locally representable
     sheaves.
   - Do not build a `Type (u+1)` sheafification layer on [L]. If one is ever needed, use `uliftYoneda`, as the SGA 4
     map does for étale sheaves.
   - This matches the repo's torsor layer: H¹ stays `H1 (fppf/fpqc S) (yonedaGrpObj G)`.
4. **Groupoids and quotients by groupoids: Stacks' `GroupoidScheme`.**
   - Bridge the repo's SGA 1 VIII `DescentDatum` to it once (`existsUnique_groupoidScheme_of_isEquivalenceRelation`),
     so that V 4.1(iv), VIII.7.6/7.7 and 07S6 become one theorem.
   - Bridge the repo's SGA 1 V finite-group quotients (`IsQuotient`) to the action groupoid
     (`actionGroupoid (Over.mk (𝟙 S)) G X`).
5. **Diagonalizable groups and tori.**
   - Define `D_S(M) := (Over.pullback (terminal.from S)).mapGrp.obj (hopfSpec ℤ[M])` (commutative, `Small.{u} M`),
     with points `Hom(M, Γ(T, 𝒪)^×)` from `MonoidAlgebra.liftMulEquiv`.
   - Define `IsOfMultiplicativeType G` as "fpqc-locally isomorphic to some D(M)", with torus and isotrivial
     variants.
   - A split reductive group is a record `(G, T, M, R)` whose root datum is mathlib's `RootDatum` / `RootPairing ι ℤ M
     (Dual ℤ M)` (XXI).
   - Note that `IsRootSystem` over ℤ means adjoint and simply connected, not semisimple, `IsIrreducible` never holds over
     ℤ, and base change ℤ→ℚ is a mathlib TODO.
6. **Lie algebras.**
   - Build `Lie(G/S)` as a functor on `Over S` from dual-number points `I_S(M)`, together with Ad and the bracket of II
     §4. This extends the repo's `MulNCotangent` and Stacks' 0B2A–0B2F, 0BF5 and 0CKF.
   - Prove representability by V(ω) under condition (E). Values land in mathlib `LieAlgebra`, so mathlib's Lie theory
     (Engel, Cartan subalgebras, rank, root spaces) applies fibrewise.
   - The restricted p-structure goes on top later (VII_A).
7. **Algebra that belongs upstream.**
   - Put these in `Foundations/` under mathlib namespaces: Hochschild cohomology of Hopf algebras and comodules,
     comodules, the Hopf structure on U(𝔤), PBW, restricted Lie algebras, Cartier duality of finite projective Hopf
     algebras, and the root-system combinatorics missing from XXI.
   - Formal groups over a field are cocommutative Hopf algebras (VII_B's shortcut).
8. **Results SGA 3 imports from elsewhere** (BIBLE, Chevalley–Barsotti) become `…Statement : Prop` in `Foundations/`,
   with docstrings giving the source. SGA 3 items proved from them say so in their docstrings.
9. **Layout and conventions.**
   - `lean/SGA/SGA3/Expose<N>/` under the SGA 1 conventions, with Stacks results recorded as one-line theorems or aliases
     whose docstrings carry the SGA number and the fit.
   - Prerequisites go in `Foundations/GroupScheme/` (group functors, D(M), quotients, Lie), `Foundations/Etale/` (torsors,
     already there) and `Foundations/QuasiCoherent/` (descent, already there).
   - Weil is never imported.
10. **Relation to SGA 1 and SGA 4.** The same layer serves three other volumes, so build it once in Foundations:
    - SGA 1 XI (abelian varieties, Kummer and Artin–Schreier torsors, μ_n, G_m-torsors and Pic);
    - SGA 4 VII 5.9/5.12 (locally finitely presented commutative group schemes under limits);
    - SGA 4 IX/X (μ_n, Kummer).

    The fppf/[L] choice here is consistent with the SGA 4 recommendation, which puts abelian étale cohomology on Stacks'
    [M] layer at `Ab.{u+1}`. Torsors and group schemes stay at `Type u` on [L], as in the repo today.

---

