---
updated: 2026-12-02
---

# SGA 4: plan against mathlib and the Axiom Math libraries

Condensed from a read-only scoping run (axiom-1202's agents, 2026-12-02) that mapped SGA 4
Exposés I–XIX and Vbis to mathlib, the Stacks Project in Lean at 012108f61 and Weil at 27cdb20.
Re-check matches against the code before relying on them; the per-exposé tables with signatures
were in a scratchpad file and are not kept. Edit this file in place.

## 1.1 Summary table

The first coverage figure counts numbered statements that carry at least one `sga` tag (`coverage.txt`).
Remarks and exercises are included. The second figure is the reader's judgement *by content*. The SGA tags
are sparse and sometimes wrong for X–XIX, so the second figure is the one to trust there.

| Exposé | Topic | Tagged | By content | Where it is | Main gaps | Transfer | New math (below XL) | XL / not advised |
|---|---|---|---|---|---|---|---|---|
| **I** Préfaisceaux | universes, presheaves, limits, Kan extensions, ind-objects, accessible functors | 96/163 | 41 exact, 37 partial, 52 missing of 130 main statements | mathlib (§§1–6 nearly complete, Ind core); pro-objects in the repo (`Foundations/Pro`) | §7 generators; `Ind(f)`, 8.8 indexed representations, ind-adjoints; most of §9; universes appendix | M (~1k) | M–L (~4–7k) | §9 accessible functors (L–XL, low value) |
| **II** Topologies et faisceaux | sieves, topologies, sheafification, sheaves with values in D | 45/56 | 26 exact, 16 partial, 4 missing of 46 | mathlib | 𝒰-site class; Giraud exactness 4.3 in full; 4.6.3–4.7; 5.5 (topologies ↔ lex localizations, L) | M (~1.2–1.5k) | M–L (~4–6.5k) | — |
| **III** Fonctorialité | continuous/cocontinuous functors, induced topology, comparison lemma | 20/28 | 22/28 | mathlib (`IsContinuous`, `sheafPullback`, dense subsites); Stacks 00XL, 00Y1 | small converses (2.2, 2.6, 4.1 ii⇒i), 3.3, 3.5–3.7 | S (~0.3k) | M (~1.2–1.5k) | — |
| **IV** Topos | Giraud, geometric morphisms, points, localization, subtopoi, gluing, ringed topoi | 68/129 (inflated) | ~45% | Stacks `MorphismOfTopoi`, `TwoMorphismOfTopoi`, points, `E/F`, subtopoi with open/closed parts (08LV–08M1), Giraud i⇒i′ (03CI) | abstract topos and Giraud (L); recollement 9.5–9.7 (L); `Top(X)` for sober X (M); subtopos lattice (M); 1.4–1.7 (M) | M (~0.8–1.2k) | L (~9–13k) | étendues, IV 9.8 exercises |
| **V** Cohomologie dans les topos | injectives, H^q, Ext, Čech, Leray, flasque, supports, hypercoverings | 56/92 | ~65% | mathlib `Sheaf.H`/`Sheaf.H'`; Stacks Čech/Cartan–Leray 03AZ, flasque 072Y/0731, Leray 0732/0734, Verdier 01H0, functorial spectral sequences | §6 at topos level (ℰxt, supports, Φ) (L); 3.4; `HR_p` 7.3–7.4.1 (M); §8 Deligne appendix (L); non-commutative rings | M (~2k) | L (~7–11k) | — |
| **Vbis** Descente cohomologique | simplicial topoi, cohomological descent | 25/104 | ~25% | Stacks: hypercovering descent 0D8L/0D8N/0D8I/0DA2, proper hypercoverings of spaces 0DAH/09XC, torsion étale proper hypercoverings 0DHL–0DHN (on algebraic spaces) | general D-topoi, relative-to-G formalism, Thm 3.3.3, 4.2.1 | M (~1.5k) | L (~9–13k) | 5.2–5.3 (Hodge/de Rham) |
| **VI** Finitude, topos fibrés, limites | coherent objects/topoi, gluing, fibred topoi, limits, Deligne's theorem | 43/163 | ~30% | Stacks qc objects 090H/0738, colimits 0GN3, limits 09YL/09YP/09YQ, Deligne in site form 00YQ/0DW0 | coherent-topos vocabulary 1.7–3.8 (M–L); gluing §4 (L); fibred topoi §7 and 2-limits §8 (L) | M (~1.5k) | L (~8–12k) | — |
| **VII** Site étale | étale site, big vs small, cohomology and limits | 7/17 | ~12/17 | mathlib `X.Etale`; Stacks VII 3.3, 4.1, 4.3, **5.7/5.8 = 09YQ (untagged)**, 5.11 = 0EYM; the repo has VII 5.7 in degree 0 for sets | 5.9/5.12 (group schemes, M); 5.14 (non-abelian H¹, M) | M (~1.4–2k, includes the shared abelian layer) | M (~1.4–2.2k) | — |
| **VIII** Foncteurs fibres, morphismes finis | topological invariance, Galois cohomology, points, stalks, finite/integral morphisms | 30/49 | ~38/49 | Stacks 03SI (1.1/1.2, untagged), 03QU (2.3), 4.6–4.8, 5.2 derived, **0EYP (5.5–5.6)**, 04CA (6.3/6.4), 9.4 a–c; the repo has the degree-0 forms for sets | §7 (points ≃ geometric points, M); 8.1–8.6 (descent and Hochschild–Serre spectral sequences, L) | M (~1–1.5k) | M–L (~3–5.5k) | — |
| **IX** Constructibles, courbes | constructible sheaves, noetherian induction, cohomology of curves | 25/42 | ~30/42 | Stacks constructible theory, complete but **only on the bounded site**: 2.7, 2.7.2 (03SA), 2.7.4 (09YU); Kummer, Hilbert 90, trace 03SH, 5.7 (03SC); 4.6/4.7 only for smooth curves over k̄ (03RQ/03RR) | 4.6/4.7 in SGA generality (L); 2.5, 2.7.3, 2.12, 3.4, 3.6, 5.5–5.6 (M each) | M–L (~1.5–2.5k, bounded↔mathlib bridges) | L (~5–7k) | — |
| **X** Dimension cohomologique | cd of fields, curves, schemes of finite type, char p | 4/17 | ~55% touched, none exact | Stacks upper bounds only, for all torsion sheaves (0F0T, 0F0S/0F0V, `cd ≤ 2 dim + cd K`); Gabber XVIII-A 1.2/2.2 (stronger X 4.2); Tsen 03RD, Br = 0 for C₁ (03RC); constant ℤ/p in char p (0A3K/0A3N). **No `cd_ℓ` anywhere** | all lower bounds and equalities (L); X 5 for all p-torsion (M); 3.2 sharp (M–L) | S–M (~0.6k + `cd_ℓ` definition) | L (~4–7k) | X 6 over Spec ℤ (class field theory) |
| **XI** Comparaison (lisse) | Kummer, elementary fibrations, comparison with classical cohomology | 1/8 | ~40% | Stacks elementary fibrations 3.1/3.3 (untagged); repo SGA 1 XII for 4.3 (i)–(ii); **Weil Artin comparison for projective X over ℂ, `Scheme.{0}`, all torsion sheaves** | 4.3 (iii) Riemann existence (the repo's open SGA 1 XII 5.1); 4.4 for smooth non-proper X | M (~0.65k; Weil + points bridge) | — | 4.3 (iii), 4.4 smooth (XL) |
| **XII** Changement de base propre | proper base change: statement, reductions | 16/36 | ~60% | **Stacks 095T/095U/0A5E unconditional, torsion abelian, all q, `AddCommGrpCat.{max (u+1) v}`**; 0A3U/0A3S for sets; the repo has 5.1 (i) for sets | 5.1 (ii) for sheaves of groups and ind-finite groups (L); 5.3 p-part, 5.5 (iii) (M); 8.6 (L) | M (~0.8–1.5k) | L (~5–7.5k) | — |
| **XIII** Fin de la démonstration | Et(X) ≃ Et(X₀), curves, Picard | 2/11 | ~20% of items, but both goals | Stacks 0A48/0GS2 prove 1.1 and 2.1 (more general, by another route); repo wrapper exists | 1.2–1.6 (redundant); 2.2–2.3 (M); 3.1–3.2 Pic surjectivity (L) | S (done) | M–L (~3k) | 1.2–1.6 via Quot schemes (skip) |
| **XIV** Finitude propre; Lefschetz affine | R^q f_* constructible for proper f; Artin vanishing | 8/25 | ~60% | **3.1/3.2 exact, unconditional (0F0V, 0F0X)**, over any field; 1.1 for abelian/Λ-module coefficients via 0GL0 (untagged) + `Rf_! ≅ Rf_*` | 1.1 for sets (M) and for groups (L); 3.3–3.5 (S–M) | M (~1.2k) | M–L (~3.3–5k) | — |
| **XV** Morphismes acycliques | local acyclicity | 4/34 | ~35% | **2.1 abelian = 0GJQ (untagged, ℤ/n with n invertible)**; 4.1 = 0EYS (finite presentation); the repo has XV 1.11, 2.1 in degree 0, 4.1 base-change form | 2.1 non-abelian 1-asphericity (the repo's open `LocalAsphericitySmoothStatement`, L); 1.6–1.9, 1.13–1.18 (L) | M (~0.9–1.6k) | L (~6–9k) | — |
| **XVI** Changement de base lisse | smooth base change, purity, Artin comparison | 12/36 | ~50% | **1.2 = 0EYU (untagged; f qcqs, torsion invertible on S, each degree)**; 1.6 (0F0B), 2.2–2.3 (0GLI, 0GJW); 3.7 over k̄ only; Weil 4.1 projective, `Scheme.{0}`; the repo has 1.1 in degree 0 for sets | 1.1 abstract, degrees ≥ 1 (L); non-abelian q = 1 cases (L); 3.7 over a general base (L) | M (~1–2k) | L (~9–14k) | 4.1 general, 5.1 (resolution of singularities) |
| **XVII** Supports propres | Rf_!, compactification, base change, projection formula, Künneth, trace | 63/172 | ~45% | **Stacks Rf_! unconditional**: Nagata 0F41 *proved*, 0F7I independence, 0F7J/0F7K composition, 0F7L base change, 0GK0 stalks, cd ≤ 2d, projection formula, constructibility 0GL0; flat quasi-finite trace on the bounded site | 5.4.3 Künneth (L); 3.3 gluing and pseudofunctor packaging (M); Tor-dimension 5.2.10 (M); 6.3, §7 (L) | M (~1–1.5k) | L (~5–8k) | 5.5 symmetric Künneth, 5.3.3 analytic comparison |
| **XVIII** Dualité globale | trace map, Rf^!, Poincaré duality | 11/80 | ~30% | Stacks Rf^! on unbounded D for torsion Λ (0G2C, Brown representability), D⁺ bound, duality isomorphisms, quasi-finite f^!; absolute Poincaré duality for smooth proper X over k̄ with lisse ℤ/ℓⁿ (the Stacks theorem still takes `hcore`/`hD1` as arguments; Weil discharges them) | 1.1.6 trace for flat curves (L); **2.9 general trace (L–XL)**; **3.2.5 relative Poincaré duality (L–XL)** | M (~1k) | L–XL (~8–12k) | 1.2–1.6 Picard stacks (avoid) |
| **XIX** Excellents d'égale caractéristique | purity, cd of excellent schemes | 5/29 | ~10% | smooth-pair purity over k̄; codimension-1 purity for smooth relative curves; field cases of 6.1/6.2; Gabber's cd_n(Frac B) ≤ 2e−1 (weaker than 6.3) | purity over a general field (M–L) | S–M (~0.5k) | M–L (~1–3k) | 1.2, 2.1, 3.2–3.4 (absolute purity), 4.1, 5.1, 6.2/6.3 sharp |

**Rough totals.**
- Transfer from Stacks/mathlib/Weil: ≈ 20–25k lines. About 2–3.5k of it is shared infrastructure (§1.4); I–VI need ≈ 8k, VII–XIX ≈ 12–15k.
- New mathematics below XL: ≈ 100–150k lines. Topos theory (I–VI) accounts for ≈ 40–55k, étale cohomology (VII–XIX) for ≈ 60–95k.
- XL items: Riemann existence and comparison for smooth non-proper X; resolution-dependent results (XVI 4.1 general, XVI 5.1, XIX); class-field-theory bounds (X 6); symmetric Künneth; Picard stacks; accessible functors.

The cheap high-value core is phases 0–2 below, ≈ 25–30k lines, almost all transfer. It yields the abelian
étale cohomology of SGA 4 VII–XIX in Stacks' unconditional form: proper and smooth base change, Artin
vanishing, finiteness, Rf_!, Rf^!, and Poincaré duality over k̄.

## 1.2 Cross-cutting findings

**The key étale theorems are in Stacks, unconditional, and mostly untagged for SGA 4.** None of the following
carries the SGA 4 tag it deserves:
- VII 5.7/5.8 (09YQ: `isCohomologyColimit_of_isLimit`, `isCohomologyColimit_pullbackPresentedSystem`);
- VIII 1.1/1.2 (03SI) and 2.3 (03QU);
- IX 2.7.2 (03SA) and 5.2 (03SH);
- XI 3.1/3.3 (elementary fibrations);
- XII 5.2 (iii) (0DDF(1));
- X 4.3 (`Scheme.etaleCohomologicalDimension_le_two_mul_add`);
- XIV 1.1 (0GL0);
- XV 2.1 abelian (0GJQ, `isUniversallyLocallyAcyclic_of_smooth_unconditional`);
- XVI 1.2 (0EYU) and 3.7 over k̄ (`exists_isPurityClass_of_smooth`).

Search Stacks by Stacks tag, not by SGA tag.

**Conditional forms.** Many Stacks results come in two versions: a `…Statement : Prop` or input-taking
version, and an `…Unconditional.lean` version that discharges the input.
- The 095T chain is unconditional (`EC/ProperBaseChange/ProperBaseChangeTheoremUnconditional.lean`).
- So are Rf_! (Nagata 0F41 is proved), 0F7I, 0G2C and `ProperCurveRelativeDualityInput`. Some docstrings
  still call these unproved; the code is ahead of them.
- Still conditional at the theorem level:
  - Stacks' Poincaré duality takes `hcore`/`hD1` as arguments, discharged only inside Weil
    (`RationalPoincareDuality.lean:243`, `AlternatingPoincarePairing.lean:451`).
  - `purityUnitIso_of_affineLine` takes `hB : AffineLineConstantUnitIso k`, which is proved separately
    (`Purity/AffineLineConstantUnit.lean:176`).
  - The Vbis 2.2.7 tag sits on a conditional declaration; the unconditional 0DA2 theorem is untagged.

**Wrong or overclaiming tags.** Each part lists its own. The notable ones:
- 03QO is tagged VIII 8.6 but is VIII 4.6/4.7.
- `4 X 5.2` sits on `cd ≤ 2 dim` results, which are X 4.3.
- 0A48 is tagged XII 5.9 but is 5.9 bis.
- The finite-morphism base change theorems are tagged XII 5.1 (iii) but are XII 6.4.
- The XII 8.6 tag is only the notation `Pic = H¹(𝔾_m)`.
- `4 VI 4.12` is on 0DW0 (points), but VI 4.12 is gluing.
- These overclaim: II 3.0.2 (`SmallCategory`), II 4.6.3 (bare definitions), I 9.11/9.12/9.25.
- The XIV 1.1 tags point at weak special cases.
- The XVI 4.1 tags are on site base-change 2-cells, not on any comparison theorem.

This list is worth sending upstream.

**Repo slips found on the way.**
- `repo:lean/SGA/Foundations/Etale/Points.lean:124` cites "SGA 4 VIII 1.1" for left exactness of f^*.
  That is VIII 3.4/3.5; VIII 1.1 is topological invariance.
- The docstring of `repo:lean/SGA/SGA1/ExposeXIII/ProperBaseChange.lean` calls essential surjectivity "open".
  It is proved in `ProperBaseChangeFiniteEtale.lean`.

**Universes.**
- Mathlib's default sheafification on a large site such as `X.Etale` (`Type (u+1)`, homs in `Type u`) lands in
  `Type (u+1)` (`ML/CategoryTheory/Sites/LeftExact.lean:313`). This is why Stacks' étale cohomology uses
  `AddCommGrpCat.{u+1}`.
- Mathlib also sheafifies the small étale site at level u, through the affine dense subsite
  (`ML/AlgebraicGeometry/Sites/AffineEtale.lean:112`). The repo's `Type u` sheaves rest on this.
- Stacks compares the two levels for cohomology groups: `AlgebraicGeometry.smallEtaleSheafHUliftAddEquiv`
  (`EC/SmallEtaleCoefficientLift.lean:176`) and `Stacks.Sheaves.UniverseLift.sheafHUliftAddEquiv`
  (`SF/CategoryTheory/Sites/UniverseLiftCohomology.lean:131`).
- Stacks also proves `CohomologyCommutesWithBaseChange.of_univ_zero`
  (`EC/ProperBaseChange/CoefficientUniverseTransfer.lean`).
- There is no `AddCommGrpCat.{u}` version of R^q f_*, base change or stalks: the stalk at a geometric point
  is taken at `Ab.{u+1}` (`EC/DerivedEtale.lean:235`).
- Inside Stacks itself, Kummer theory and 03RQ/03RR live at `Ab.{u}` on the bounded site, while everything
  else uses `Ab.{u+1}`.
- Many Rf_!/Rf^! results fix `Λ : Type` (universe 0) and have `…Univ` twins.
- Topos-level Stacks results fix their own universes: `Type (max u v)` for subtopoi and 03CI, `Type v` for
  00Y1, small sites with `Ab.{v}` for the Čech/hypercovering/Verdier results. On `X.Etale` they go through a
  dense subsite or the bounded site.
- Weil's comparison theorem is `Scheme.{0}` with `AddCommGrpCat.{1}`.

**Two étale sites inside Stacks.**
- **[M]**: mathlib's `X.smallEtaleTopology`. It carries base change, Rf_*, Rf_!, Rf^!, the derived categories
  and purity.
- **[B]**: the bounded `SmallEtale B S hS` of a `BigEtaleSite`. It carries constructible sheaves and complexes,
  ℓ-adic sheaves, the trace formula, the flat quasi-finite trace and all of Weil.
- The bridge is `AlgebraicGeometry.SmallEtale.sheafEquiv`
  (`SF/AlgebraicGeometry/Topologies/SmallEtaleDenseSubsite.lean:202`), with `derivedSheafEquiv`,
  `etaleStalkSheafEquivInverseIso` and `hypercohomologyIso` (`EC/BoundedSmallEtaleSiteComparison.lean`).
- `EC/ModelBridges/` already transports constructibility of étale modules.

## 1.3 Recommended order of attack

Each phase assumes the earlier ones. Lines are rough. Value to the repo comes first: anything that
closes an open SGA 1 or SGA 2 item is pulled forward.

| Phase | Work | Effort |
|---|---|---|
| **0a** | Layout: `lean/SGA/SGA4/Expose<N>/` with barrels, namespace `SGA.SGA4.Expose<N>`. Extend `lean/SGA/SGA1/CONVENTIONS.md` to "SGA 1, SGA 2 VIII–XIV and SGA 4", or copy it. Add `CheckSGA4Axioms.lean`. | S |
| **0b** | Build. The 450 Stacks modules cited in Part 2 close over 21,941 Stacks modules; 4,986 of them have no local `.olean` (19,074 Stacks oleans exist). The étale half (VII–XIX) closes over 21,159 (4,247 unbuilt). Most of that comes from `EC/Trace/WeilIIFinalAssemblyLeaves` (+2,641) and `EC/Duality/*` (+1,250 each). The core modules are cheap: 095T is 1 unbuilt, 0EYU 194, 0F0V 126, 0F7I 107. Weil is not built at all; its Artin comparison closes over 81 Weil + 17,663 Stacks modules (1,744 unbuilt). Keep the single-owner Stacks build of the SGA 1 wave, keep Weil imports to one file per use, and run the olean-based name-clash scan (log `2026-12-02-dedupe-names-stacks-name-clashes.md`) after each new import wave. | M (machine time) |
| **0c** | **The shared abelian étale layer**, in `lean/SGA/Foundations/Etale/`, mathlib-style (§1.4). It covers: Stacks' abelian vocabulary on [M] (`AddCommGrpCat.{u+1}`, `Sheaf.H`, `smallEtalePullbackAb`/direct image, `rightDerived` ↔ `DerivedCategory.Plus` homology, `EtaleModules Λ`); the coefficient-universe dictionary; the [B]↔[M] dictionary (constructibility of sets, abelian sheaves and modules; stalks; cohomology); geometric points (repo Ω algebraically closed vs Stacks separably closed `GeometricPoint`); repo `strictLocalization` ↔ Stacks `strictHenselization B …`; a choice-free `Rf_!`/`Rf^!` (choose a compactification, transport by 0F7I); `cd_ℓ` and its comparison with `IsTorsionVanishingBound`. | M–L (≈2.5–3.5k) |
| **1** | **Étale transfers (VII–XIX), all S–M:** VII 1–5 (with 5.7/5.8 through a fibred-site adapter); VIII 1–6, 9; IX §2–3, 5 (constructible theory to [M]); X upper bounds in `cd_ℓ` form; XI 3.1–3.3; XII 5.1 (i), (iii), 5.2, 5.3 (ℓ), 5.4, 5.5 (i), 5.7, 5.9 bis, 6.4, 6.13, 7.1; XIII 1.1/2.1 (done); XIV 1.1 (abelian/Λ), 1.2, 3.1, 3.2; XV 2.1 (abelian), 4.1; XVI 1.2, 1.6, 2.2–2.3, 3.7 over k̄; XVII §3, 5.1–5.3, 6.1–6.2; XVIII 3.1 (Rf^!) and absolute Poincaré duality over k̄ (one wrapper discharging `hcore`/`hD1`); XIX field cases. | ≈10–14k |
| **2** | **Topos-theory transfers (I–VI):** aliases and wrappers for I §§1–6 and §8 core, II, III, IV (`IsTopos` via equivalence with sheaves on a small site, `Category (MorphismOfTopoi E F)` ≈50 lines, one choice among the duplicate notions), V (Čech, Leray, hypercoverings, Verdier, with the functorial spectral sequences), Vbis (hypercovering descent), VI (qc objects, 0GN3, 09YL/09YP/09YQ, Deligne's theorem in site form). | ≈7–9k |
| **3** | **New mathematics that closes open repo items (M–L):** XV 2.1 non-abelian 1-asphericity (the repo's `LocalAsphericitySmoothStatement`, input of SGA 1 XIII 3.3–3.5; 3–5k). XII 5.1 (ii) and XIV 1.1 for sheaves of groups, R¹ of proper morphisms, which serve SGA 1 XIII §1 for groups (4–7k). XIV 1.1 for sets (0.5–0.9k). XVI 3.7 over a general base, which is also the abelian layer of SGA 2 XIV (3–5k). VII 5.9/5.12/5.14 (1.4–2.2k). VIII §7 (0.8–1.5k). X 5 for p-torsion (1k). | ≈15–25k |
| **4** | **New étale mathematics, L:** IX 4.6/4.7 in SGA generality and the other IX gaps (5–7k); X lower bounds (2–4k); VIII §8 Hochschild–Serre (2–4k); XVI 1.1 abstract (2–3k); XVII 5.4.3 Künneth and §3 packaging (3–5k); XVIII 1.1.6 and 2.9 trace and 3.2.5 relative Poincaré duality (8–12k); XIII 3 Pic surjectivity (2k); XIX purity over a general field (1–3k). | ≈25–40k |
| **5** | **Topos-theoretic completeness, L:** I §§7–8; II 4.3/5.5; III gaps; IV Giraud, sober reconstruction, subtopos lattice, recollement; V §6, `HR_p`, §8; VI coherent topoi, gluing, fibred topoi, 2-limits; Vbis general formalism. Do this only once a later exposé needs it. | ≈40–55k |
| — | **Not recommended now (XL):** XI 4.3 (iii) and 4.4 for smooth non-proper X (they wait on SGA 1 XII 5.1); XVI 4.1 general and 5.1, XIX 1–5, 6.2/6.3 sharp (resolution of singularities or absolute purity); X 6 (class field theory); XVII 5.5 and 5.3.3; XVIII 1.2–1.6 Picard stacks (prefer the Kummer-class route Stacks uses over k̄); I §9; Vbis 5.2–5.3; XIII 1.2–1.6 (redundant given 0A48). | — |

**Status (sga4-0, 2026-12-02).** Phase 0a done: conventions section in
`lean/SGA/SGA1/CONVENTIONS.md`, draft `lean/CheckSGA4Axioms.lean`. Phase 0c: dictionaries (a)
`Foundations/Etale/AbelianSheaves.lean`, (b) `CoefficientUniverse.lean` (H^q and R^q f_* commute
with the lift; inverse image at `Ab.{u}` not done), (c) `BoundedSite.lean` (cohomology, stalks;
constructibility not done), (d) only the observation that Stacks' `GeometricPoint` has an
algebraically closed residue field like the repo's (strict localization comparison not done),
(e) `CompactSupport.lean`, (f) `CohomologicalDimension.lean` (cd_ℓ for sheaves killed by `ℓ^k`).
First phase-1 transfers in `lean/SGA/SGA4/Expose{VII,VIII,X,XII,XIV}/`; see log
`2026-12-02-sga4-0-abelian-etale-layer.md`. Not yet wired into barrels at the time of writing.

**Status (sga4-topos, 2026-12-02).** Phase 2, first pass: thin wrappers for I–VI and Vbis in
`lean/SGA/SGA4/Expose{I,II,III,IV,V,Vbis,VI}/`, foundations in `lean/SGA/Foundations/Topos/`
(`IsGrothendieckTopos`, `Category (MorphismOfTopoi E F)`, subtopoi from finer topologies). Proved
beyond aliases: `E/F` is a topos and `j_F : E/F → E` exists with `j_F^* = - × F` (IV 5.1–5.2, from
Stacks 0791), hence 08LW in the form "j_U is an embedding iff U is an open" (IV 9.2.1); `B_G` is a
topos; a finer topology gives a subtopos (IV 9.1.2 c) ⇐). Recorded as statements: Giraud (IV 1.2),
IV 9.1.2 c) ⇒, gluing (IV 9.5.4), Deligne in topos form (VI 9.0). Coherent objects and topoi are
defined (VI 1.13, 2.3) without theory. Choices of duplicates are in the conventions file. See log
`2026-12-02-sga4-topos-phase-2-wrappers.md`.

**Status (sga4-1, 2026-12-02).** Phase 1 étale transfers, second pass, in
`lean/SGA/SGA4/Expose{IX,XI,XIV,XV,XVI,XVII,XVIII}/` and `Foundations/Etale/{CompactSupportFunctoriality,
EtaleModules,ConstructibleModules}.lean`. Built, with standard axioms only: IX 2.3–2.8 and 2.14 (i) in
part, for Λ-modules on mathlib's site, 3.2, 3.3, 3.5, 5.2, 5.7; XI 3.1–3.3; XIV 1.1 for Λ-modules; XV 2.1
and 4.1 (abelian, Stacks' form); XVI 1.2 (abelian), 1.6 (complexes), 2.2 (modules), 2.3 (smooth proper),
3.7 over k̄ (ℤ/ℓ, Ext form); XVII 3.2.6 (ii), 5.1.8 (a), 5.1.16, 5.2.6, 5.2.8, 5.2.8.1 (weak), 5.2.9;
XVIII 3.1.4, 3.1.7 (i) (weak), 3.1.10. Drafted, never compiled: `ExposeXVII/Constructibility.lean` (5.3.6,
5.3.8) and `ExposeXVIII/PoincareDuality.lean` (3.2.5 over k̄, ℤ/ℓ). See log
`2026-12-02-sga4-1-phase-1-etale-transfers.md`, which also has the instance traps.

**Status (sga4-42, 2026-12-07).** Phase 4, X lower bounds: about 1,300 lines in
`SGA4/ExposeX/{HenselianLowerBoundKummer,HenselianResidueLift,HenselianFractionField,HenselianDimensionOne,
RationalFunctionDimension,StrictlyLocalLowerBound,StrictLocalizationDimension,LocalLowerBound,SchemeLowerBound}`.
Proved: X 2.2 (i) and the equalities of 2.1 and 2.3 when `cd_ℓ k` is finite; 2.5 (local rings, schemes
pointwise); 3.2 over a field. All the missing cases (2.4 with `cd_ℓ k`, 4.4, the `cd_ℓ k = ∞` cases of
2.1–2.3) wait on one statement: 2.2 (i) with `cd_ℓ k = ∞`, i.e. `cd_ℓ K < ∞ ⇒ cd_ℓ k < ∞` for a
henselian DVR. Two routes are in the log `2026-12-07-sga4-42-x25-x32-strict-localizations.md`.

## 1.4 Architecture: which étale-cohomology framework SGA 4 should use

### The frameworks on offer (measured 2026-12-02)

| | Repo `Foundations/Etale` | Stacks, mathlib-site layer | Stacks, bounded-site layer (and Weil) |
| --- | --- | --- | --- |
| Site | mathlib `X.Etale`, `X.smallEtaleTopology` (`mathlib:Mathlib/AlgebraicGeometry/Sites/Etale.lean:50`) | the same site | `SmallEtale B S hS` inside a `BigEtaleSite.{u}` (`Stacks:StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean:80`, `Topologies/Etale/Sites.lean:171`), Stacks 021A/021B |
| Coefficients | `Type u` (sets, groups, torsors) | `Type (u+1)`, `AddCommGrpCat.{u+1}`, often `AddCommGrpCat.{max (u+1) v}`; Λ-modules on the étale ringed site | `AddCommGrpCat.{u+1}` (339 occurrences in Constructible/LAdicSheaves/Weil), a few `{u}` |
| Abelian theory | none | `Sheaf.H` (Ext, `HasExt` from `IsGrothendieckAbelian`), `smallEtalePullbackAb`/`smallEtalePushforwardAb` (`EtaleCohomology/BaseChangeHigher/BaseChangeCondition.lean:158`), `Rf_*` via `rightDerivedFunctorPlus` on `D^+`, unbounded `smallEtaleDerivedCategory X` (`EtaleCohomology/DerivedEtale.lean:185`), derived stalks, Rf_!, Rf^!, ⊗^L, RHom | constructible sheaves and complexes, ℓ-adic sheaves (`LAdicSheaf`, 03UM), trace formula, Weil conjectures |
| Main theorems living there | proper base change and Gabber in degree 0 for sets, XV 4.1 base-change form, smooth base change in degree 0 for sets, torsors / non-abelian H¹, local acyclicity (Milnor fibres) | proper base change 095T/095U/0A5E (unconditional), smooth base change 0EYU, Artin vanishing 0F0V/0F0X, Rf_! independence of compactification 0F7I, cohomology of limits, finite/integral pushforward, Galois cohomology, purity pieces, duality pieces | IX constructibility, finiteness (constructible complexes), SGA 4½ trace formula, Weil's Artin comparison (`Scheme.{0}`), Deligne's theorem |
| Bridge to the others | `Scheme.etaleSheafULift` + `isIso_etaleBaseChangeMap_app_iff_ulift` (`repo:lean/SGA/Foundations/Etale/UniverseLift.lean`), `smallEtaleBaseChange_eq` etc. (`repo:…/StacksComparison.lean`) | `AlgebraicGeometry.SmallEtale.sheafEquiv` (`Stacks:…/Topologies/SmallEtaleDenseSubsite.lean:202`), `derivedSheafEquiv`, `hypercohomologyIso`, `etaleStalkSheafEquivInverseIso` (`EtaleCohomology/BoundedSmallEtaleSiteComparison.lean:139,257,111`); coefficient universes: `smallEtaleSheafHUliftAddEquiv` (`EtaleCohomology/SmallEtaleCoefficientLift.lean:176`, `H^n` at `Ab.{u}` ≅ `H^n` at `Ab.{u+1}`), `CohomologyCommutesWithBaseChange.of_univ_zero` (`ProperBaseChange/CoefficientUniverseTransfer.lean`) | (same equivalence, other direction) |

### Options

1. **Build SGA 4 on `Foundations/Etale` (Type u, the repo's own functoriality).**
   - It has no abelian theory: no `Sheaf.H` on étale sites, no `R^q f_*`, no derived categories.
   - Making it abelian would re-prove the content of ~4,500 Stacks files (EtaleCohomology alone) at a
     universe where Stacks has only `H^n` comparisons, and no `R^q f_*`, base change or stalk comparisons.
   - Rejected for V–XIX. It stays the home of the **non-abelian** material, where it is the only existing
     framework: sheaves of sets in degree 0, torsors and `H¹`/`R¹f_*` of sheaves of groups, Milnor fibres
     and 1-asphericity. That is VII 5.14, XII 5.1 (ii), XIV 1.1 for groups, XV 2.1 non-abelian, and the
     q = 1 cases of XVI.
2. **Adopt the bounded `SmallEtale B S hS` / `BigEtaleSite` as the primary site (Weil's choice).**
   - It is essentially small, and Constructible/, LAdicSheaves/, Trace/ and Weil live there.
   - But every statement then carries `B` and `hS`.
   - Stacks' base change, Rf_*, Rf_!, Rf^!, purity and derived-category files are on [M] (e.g.
     ProperBaseChange: 143 of 162 files mention the [M] topology).
   - The repo and SGA 1 already speak [M].
   - Rejected as primary; used through adapters.
3. **Adopt Stacks' [M] layer (`X.smallEtaleTopology`, coefficients `AddCommGrpCat.{u+1}`).** Recommended.

### Recommendation

1. **Framework.** State the abelian and derived results of SGA 4 V–XIX on mathlib's small étale site, in
   Stacks' vocabulary:
   - `Sheaf X.smallEtaleTopology AddCommGrpCat.{u+1}`, generalised to `.{max (u+1) v}` only where Stacks does;
   - `EtaleModules.{u,r} Λ X` (`EC/SmallEtaleModuleDerivedFunctors.lean:137`) for Λ-coefficients;
   - `Sheaf.H` for cohomology;
   - `DerivedCategory.Plus` and `smallEtaleDerivedCategory` with `HasDerivedCategory.standard` (as a local
     instance, as Stacks does);
   - Stacks' `etaleAbelianDirectImage`/`rightDerived`, `derivedLowerShriek`, and the right adjoint for `Rf^!`.

   This is the vocabulary in which 095T, 0EYU, 0F0V/0F0X, 0GJQ, 0GL0, 0F7I and 0G2C are already proved
   unconditionally. Each SGA 4 item then costs a wrapper, not a proof.
2. **Universes.** State abelian results at `Ab.{u+1}`. SGA's 𝒰-small sheaves are the essential image of the
   universe lift, which preserves cohomology (`smallEtaleSheafHUliftAddEquiv`, `sheafHUliftAddEquiv`), so the
   statements are faithful.
   - Say once, in the conventions file, that `u+1` coefficients are SGA's 𝒰-sheaves up to this lift, and
     record the lift lemmas in the dictionary.
   - Do **not** build a parallel `Ab.{u}` theory: Stacks has no `Ab.{u}` versions of `R^q f_*`, base change
     or stalks, and each would have to be lifted by hand.
   - For sets, keep the repo's `Type u` and keep using `Scheme.etaleSheafULift` /
     `isIso_etaleBaseChangeMap_app_iff_ulift`.
   - Weil's `Scheme.{0}` results (XI, XVI 4.1) are stated at `u = 0`. Say so in the docstrings rather than
     generalising Weil's analytic side.
3. **Bounded site.** Use [B] only through one dictionary file per notion, in `Foundations/Etale/`:
   - constructibility of sets, abelian sheaves and modules (extending `EC/ModelBridges/`);
   - stalks (`etaleStalkSheafEquivInverseIso`);
   - hypercohomology (`hypercohomologyIso`);
   - ℓ-adic sheaves (Weil's `moduleSheafEquivEtaleModules`).

   IX, XVII constructibility, the XVIII duality over k̄ and anything taken from Weil come in through these.
4. **Dictionaries to write first (phase 0c).** Each is a short file in `Foundations/Etale/` with mathlib
   naming and a Stacks tag reference:
   - (a) `AbelianSheaves`: vocabulary re-exports, `Sheaf.H` ↔ `(Sheaf.Γ).rightDerived` ↔
     `DerivedCategory.Plus` homology, and R^q f_* in both forms (Stacks has the comparison isos, scattered);
   - (b) `CoefficientUniverse`: `Ab.{u}` ↔ `Ab.{u+1}`, sets `Type u` ↔ `Type (u+1)` (existing), sets → abelian;
   - (c) `BoundedSite`: [B] ↔ [M] for constructibility, stalks and cohomology;
   - (d) `GeometricPoints`: the repo's Ω algebraically closed points vs Stacks `GeometricPoint`
     (also algebraically closed: `AlgebraicGeometry.GeometricPoint` has `IsAlgClosed residueField`,
     checked by sga4-0 on 2026-12-02, so the two agree on the nose: `⟨Ω, s⟩`); the repo's `strictLocalization` vs Stacks' `strictHenselization B …`;
   - (e) `CompactSupport`: `Rf_!` and `Rf^!` independent of the compactification (choose by
     `Classical.choice`, transport by `derivedLowerShriekCompactificationIso`);
   - (f) `CohomologicalDimension`: `cd_ℓ` with `cd_ℓ ≤ d ↔ IsTorsionVanishingBound X ℓ d`.

   (a)–(c) are needed by every étale exposé. Together ≈ 2.5–3.5k lines.
5. **Topos theory (I–VI).** Use mathlib's `GrothendieckTopology`/`Sheaf`/`Point` and Stacks'
   `MorphismOfTopoi`:
   - Pick one of each duplicated Stacks notion and record the choice in the conventions: two
     `IsMorphismOfSites`; three point notions (`PointOfTopos`, `ToposPoint`, mathlib `Point`); three
     `RingedToposHom`.
   - Define `IsTopos E` as "equivalent to sheaves on a small site" until Giraud is proved.
   - Use mathlib's names for `u_s`/`u^s` (`sheafPushforwardContinuous`/`sheafPullback`); Stacks' docstrings
     swap SGA's letters.
   - These exposés are mostly aliases of mathlib. Put general new theory (Giraud, recollement, coherent topoi)
     in `Foundations/` under `CategoryTheory` namespaces, as if for mathlib.
6. **Layout and conventions.**
   - `lean/SGA/SGA4/Expose<N>/` under the SGA 1 conventions, importing `SGA.Foundations` and Stacks.
   - Statements in mathlib/Stacks vocabulary.
   - Stacks results recorded as one-line theorems or aliases whose docstrings carry the SGA number and the
     fit (exact, more general, special case).
   - `…Statement` props only for items whose prerequisites are being built.
   - Weil imported in at most a handful of files (XI 4.4, XVI 4.1, XVIII duality wrappers), so that the
     rest of SGA 4 does not pay Weil's build.
7. **Relation to SGA 2.** The same abelian layer is phase 5 of `notes/topics/sga2-plan.md` (SGA 2 XIV's
   abelian étale depth). Build it once, in Foundations, for both. The plan there suggested either "adopt
   Stacks' bounded étale site … or build `Γ_Y` on mathlib's site". This recommendation picks mathlib's site
   with Stacks' `[M]` theory and treats the bounded site as an adapter.

---

