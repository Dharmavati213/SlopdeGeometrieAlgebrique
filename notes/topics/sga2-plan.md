---
updated: 2026-12-02
---

# SGA 2 VIII–XIV: plan against the Stacks library

Condensed from a read-only scoping run (axiom-1202's agent, 2026-12-02) that mapped every numbered
statement of SGA 2 VIII–XIV, and the open items of I–VII, to the Stacks Project in Lean at
012108f61 and Weil at 27cdb20. Re-check matches against the code before relying on them; the
full tables (with signatures) were in a scratchpad file and are not kept. Edit this file in place.

## Summary

The SGA tags in Stacks are sparse (about 200 `sga "2 VIII…XIV"` attribute lines, many on basic
definitions, plus 49 `add_to_sga` index entries); most matches below were found by Stacks tag. Weil contributes nothing to VIII–XIII and only marginal étale results to XIV.

| Exposé | What Stacks proves (main tags) | What nobody has | Effort |
| --- | --- | --- | --- |
| **VIII** finiteness theorem | VIII.2.3 (i)⇔(iii)⇔(iv) for all degrees `< n` (0BJY, 0EFD, 0G72, 0BK0); 2.4 (066Z); 2.5; 3.1 (02O5 + Leray) | single-degree VIII.2.1–2.2 and 2.3 (ii)⇒(i) for `n ≥ 2`; the biduality spectral sequence VIII.1.1–1.2; coherence of `ℰxt_Y` (VII.2); a predicate "locally immersible in a regular scheme" | ≈3.5–4.5k; first ≈1.6k is bridging and gives 2.3–2.5, 3.1–3.2 |
| **I–VII open items** | about a third outright, in module vocabulary: II.1–II.3 (01XJ, 0G7G), II.4 (4.2)–(4.3) any ring, II.5 any ring (0A6T, 0A6R, 0913), III.3.12 (0DX7), IV.4.8 (032A), VII.1.3 (0GPF) | constructed spectral sequences (Stacks' are `∃ E`) for I.2.6/II.7 comparisons; orientation sheaf after I.2.14 (XL); IV.5.5 completed differentials and residues (L); III.3.13's curve (XL) | ≈12–14k plus two XL |
| **IX** formal geometry | local applications: IX.1.4/1.5 (0EIG, 0EIH, 0EKM), IX.2.2/2.3 (0DXW/0EKZ route, 0EJ9) | cohomology of formal schemes (`ψ_i` of IX.1.1, IX.2.1 (i)–(ii)); IX.1.1 as a statement (ingredients exist; the repo's EGA III 4.1.5 proof refactors to it) | ≈1.8k (+1.5k L optional) |
| **X** π₁ | X.2.1 local (0EKT, 0EKV, 0EKZ, 0EKY on 0BLF `LocalLefschetzSituation`); X.2.2 projective (0EL1, 0EL2, 0EL5–0EL7); Lef/Leff ⇒ FEt (0EL8, 0EJZ, 0ELA, 0EK0, 0EK1, 0ELD, 0ELE, 0BQA); purity (0BMA, 0BPD = X.3.4, 0BPC = X.3.9 (ii), 0EY7). The repo already has X.3.4 (i) and X.3.10 projective (SGA 1 X) | `π₁(Y) ≅ lim π₁(U)` (X.2.6); `Lef`/`Leff` as predicates; purity as an equivalence (`HasPurity` is essential surjectivity only) | ≈3.7k |
| **XI** Pic | 0FIX = XI.3.16 (without completeness); 0F2F (3.17); 0F2H/0F2I (3.13); 0F2G (3.7); 0C6R (1.1 steps); 0BE9 (3.7.1–3.10); 031S (3.11) | "parafactorial" (defined nowhere); `Pic(X̂)`; global Pic-Lefschetz XI.3.12/3.18; Samuel XI.3.14 (short induction once 0F2I is bridged) | ≈3.1k |
| **XII** projective | over a field / principal `J = (f)`: 1.1 (0FVZ, 0A9W), 1.4 in degrees ≤ 1 (0FD7, 0FD8), 2.2/2.4 (0EL1, 0EL2), 3.1/3.4 (0EL5–0EL7), 3.5 (0ELC, 0FD9, 0ELD, 0ELE, 0BPD), 3.7 base case (0BXJ), 4.4–4.7 for `J = (f)` (0EKZ, 0BLR, 0BLP, 0BLM, 0F2B–0F2I) | relative theory over `S` (1.5, 2.1, 3.1–3.4, 4.9); global Pic 3.6/3.7; non-principal `J`; most of §5 (universal finiteness) | core ≈10k; whole ≈35–40k |
| **XIII** problems | 2.1 (0ECR, Varbaro, more general); 1.1 for `J = 𝔪` (0DX0); parts of 2.2, 2.4 | §§3–6 (π₁ finiteness of punctured spectra, local Bertini, local Picard schemes, analytic homotopy); 1.1/1.2 are false as stated | theorem part ≈5k; rest XL or not formalizable |
| **XIV** étale depth | no notion of étale or homotopical depth anywhere. FEt layer well covered: 0BMA, 0BPD, 0EY7, 0BQF, 0BLR (= 1.12), 0EYB, 0EYC, 0BQB. Abelian pieces on Stacks' bounded étale site: 09XR, 0A45, 03Q9, Artin vanishing over a field in all dimensions (0F0V–0F0X, = 3.1 special case), SGA 4 XVI 3.7 purity over `k̄`; 3.4 = 02LF | abelian étale cohomology in the repo; dualizing complexes / local duality (SGA 5 I); SGA 4 XIX; truncated local acyclicity; non-abelian local 1-asphericity | FEt layer M (0.8–1.5k); sets/groups M–L; abelian L (2–4k); §4, 1.16, 2.3, 3.5–3.7, 5.6–5.7 XL |

**XI status (sga2-xi, 2026-12-02)**: `lean/SGA/SGA2/ExposeXI/` (Parafactorial, LocalLefschetz,
Factorial, FormalPicard). Proved: XI.3.1/3.2 definitions, XI.3.4 (ii)⇒(i), XI.3.5 except
"parafactorial ⇒ depth ≥ 2", XI.3.7 (with depth ≥ 2 assumed), XI.3.8 (integral X), XI.3.10 (i)⇒(ii),
XI.3.11, XI.3.13 (i)/(ii), XI.3.16, XI.3.17 (e) read at `y ∉ Y`), XI.2.1 first assertion; XI.3.14 and
XI.3.18 derived from statements of XI.3.10 (+ CI localization) and XI.3.12. Statements only: XI.1.1,
XI.2.1 (Leff), XI.2.2, XI.3.3, 3.4, 3.6, 3.7.1, 3.9, 3.10, 3.12, 3.14, 3.15, 3.18. Missing tools:
`Γ(U, 𝒪) = A ⇒ depth A ≥ 2`; Serre's criterion pieces (private in Stacks) for XI.3.10 "⇐".

**SGA 2 XIV 1.20 and SGA 1 XIII.5.5** (details in Part 4). XIII.5.5 uses 1.20 only through 1.4, in
FEt form: for `X` the Kummer cover of a strict localization of a smooth `S`-scheme, flat over a noetherian
local `S` with geometrically regular fibres, and `Z ⊆ X` of fibre codimension ≥ 2 over maximal points of
`S` and ≥ 1 elsewhere, every finite étale cover of `X ∖ Z` extends. By 0EY7 this reduces to purity of the
local rings at points of `Z`: 0BMA (+0BQB) over maximal points, 0EYC + 07NQ at depth ≥ 2, 0BMA at regular
points. So **normal `S` is within reach (M, ≈400–800 lines, mostly ring facts about the Kummer
algebra)**; regular `S` needs only the repo's X.3.3; non-normal `S` (points of depth ≤ 1 that are not
regular) has no result anywhere (L–XL). Caveat: SGA's proof of 1.20 goes through 1.18 2°, which uses local
1-asphericity, available only for primes invertible on `S`; whether 1.20 b) holds for wild covers over a
non-normal base was not settled. 0EYB does not apply (it needs `Z_s = ∅` over the maximal points).

**Found on the way** (worth a log entry):
- `docs/formalization.md` says II.1–II.3 need quasi-coherence of `R^i j_*`, "which mathlib does not
  have": Stacks has it (01XJ; 0G7G directly).
- Stacks' `LocallyHasDualizingComplex` is stronger than SGA's "locally immersible in a regular scheme"
  (fails for Nagata's infinite-dimensional regular ring); use 0BJY's hypotheses via 0FIX (1) and 0AWY.
- Stacks' `HasPurity` is only essential surjectivity of FEt restriction; SGA's "pure" is an equivalence
  (they agree at depth ≥ 2, by the repo's III.3.5).
- The translation of XI.3.17 e) reads "`y ∈ Y`"; the proof needs `y ∉ Y`. Checked (sga2-xi,
  2026-12-02): the French (arXiv:math/0511279, p. 107) also reads "`y ∈ Y`", so it is a slip of the
  source, recorded in `translation/SGA2/ExposeXI/README.md`; the Lean statement uses `y ∉ Y`.
- Stacks tags "XII 5.11 (6)", but the translated XII.5.11 has only remarks 1°–3°.
- The gluing step of X.3.9 (i) in Stacks is a `private` lemma; it must be reproved or exposed upstream.
- The repo's EGA III 4.1.5 proof (`Foundations/Cohomology/FormalFunctions.lean`) uses properness only
  for Rees-finiteness, which is IX.1.1's hypothesis: a refactor gives the φ side of IX.1.1.

**Progress (sga2-x, 2026-12-02).** X started in `lean/SGA/SGA2/ExposeX/` (log
`2026-12-02-sga2-x-lefschetz-conditions.md`): `Lef`/`Leff`/`IsPurePair`/`IsPure` defined; X.1.1,
X.2.3 (i), X.2.4, X.2.5, X.2.6 (first half, injectivity), X.3.4, X.3.8, X.3.10 (general, from 0EK1 +
0EY7) proved; X.2.1, X.2.2, X.3.3, X.3.5, X.3.6, X.3.9 stated with the Stacks-provable halves. The
`Lef ⇒` Stacks colimit bridge is `Lef.finiteLocallyFreeComplete`.

**Progress (sga2-x2, 2026-12-02).** X.2.1, X.2.2 and X.2.6 (second assertion) proved
(`localLefschetzStatement`, `projectiveLefschetzStatement`, `profiniteLimitStatement`; files
`ExposeX/{LocalLefschetz,PuncturedSpectrumDepth,ProjectiveLefschetz,ProfiniteLimit}.lean`, log
`2026-12-02-sga2-x2-lefschetz-examples.md`). Route: SGA's depth hypotheses ⇒ Stacks' (0FCC chain
argument, 0EFD); colimit form of `Lef` (0EK2 (3)) ⇒ per-`U` `Lef` by Hartogs (0E9I).

**Progress (sga2-viii, 2026-12-02).** VIII in `lean/SGA/SGA2/ExposeVIII/` (log
`2026-12-02-sga2-viii-finiteness-theorem.md`): VIII.2.3 (all four conditions) and VIII.2.5
proved; 2.1, 2.2, 2.4, 3.1, 3.2 stated (3.1 degree 0 proved). Dictionaries done: locally
immersible in regular ⇒ 0BJY hypotheses (`Foundations/Dimension/LocallyImmersibleRegular.lean`),
`ℋⁱ_Z` of `X.Modules` with 0A45 (`Foundations/Cohomology/LocalCohomologySheaf.lean`), `c(x)` and
scheme-level 0FCC (`Foundations/Dimension/CodimDepth.lean`), `Ideal.depth` = Stacks
`Module.depth` (`Foundations/CommAlg/DepthStacks.lean`). (ii) ⇒ (i) of VIII.2.3 needs no
regularity (0FCC + chain argument): use `lt_depth_add_codimInClosure_of_le_depth(_of_opens)` to
turn SGA's "depth ≥ n where c = 1" hypotheses (X, XI, XII) into Stacks' `depth + dim > n`.

**Progress (sga2-ix, 2026-12-02).** IX in `lean/SGA/SGA2/ExposeIX/` (log
`2026-12-02-sga2-ix-local-algebraization.md`): IX.1.5 proved from 0EIG (without `t` regular),
IX.2.3 and IX.2.2 for `T ⊆ V(t)` from 0EKZ + 0EIL (finiteness of `H^{0,1}(U, F₀)` from VIII.2.3);
IX.1.1–1.4 and IX.2.1 (principal, `t` regular) as statements, IX.1.3 derived from IX.1.1. X in
`ExposeX/PureDescent.lean` and `ExposeX/PurityHypersurface.lean`: X.3.5 (ii) ⇔ (iii) (0EY0 (3),
0E9I), full faithfulness of `Et(V) → Et(V ∩ U)` on every open under `𝒪_X ≅ i_*𝒪_U`, X.3.6
(`pureDescentStatement`) and X.3.7 in general, X.3.3 "⇐" for noetherian `X` with `depth ≥ 2` on
`Z`, X.3.9 in full (`purityHypersurfaceStatement`, on sga2-x2's X.2.1). Open: X.3.3 "⇒" and the
full faithfulness half of "⇐" without depth (both need `Et(Spec 𝒪_{X,z}) = colim Et(V)`);
IX.1.1 φ side (refactor `Foundations/Cohomology/ArtinRees.lean` to assume Rees-finiteness instead
of properness); IX.1.4 in degrees `> 0` (0EKM is in a Čech model). Since then: IX.1.1–1.3 and
X.3.3 for noetherian `X` (sga2-ix2), IX.1.4 for `φ'`, VIII.3.1 and XII.5.1 (sga2-coh), and VIII.2.1, 2.2, 2.4, 3.2 (sga2-viii2) are proved.

**Progress (sga2-xii, 2026-12-02).** XII and XIII started in `lean/SGA/SGA2/ExposeXII/`,
`ExposeXIII/` (log `2026-12-02-sga2-xii-projective-lefschetz.md`): over a field, XII.3.5 in full
(π₀ via a new "fully faithful FEt pullback ⇒ π₀ bijective" lemma), 4.9 a), 2.2 (`i < n`), 2.4
resp., 2.5, 3.4, 1.4 for `n ≤ 1`; 4.6 a) connectedness (depth `A ≥ 2` assumed); XIII.1.1 for
`J = 𝔪`; XIII.2.1 b_{k−m}) and "Y' connected" (a_k/b_k given as Stacks' `d`, `c`). Corrections to
the table: XII.5.1 is not S (no truncated Leray for `Scheme.Modules.pushforward`); 4.6 a) for `U`
needs XII.4.2; XII.1.1 needs CM/equidimensionality of `ℙʳ_k`, absent from Stacks' API.

## Recommended order of attack

Effort in lines; S/M/L as above. Phases 0–2 are prerequisites or cheap transfers; each later phase
assumes the earlier ones.

| Phase | Work | Effort |
| --- | --- | --- |
| **0a** | Cut the eight upward imports (six files) from Foundations/SGA 1 into SGA 2 III–V (move the commutative algebra to `Foundations/CommAlg/`); extend `SGA1/CONVENTIONS.md` to SGA 2 VIII–XIV | M (mostly moves) |
| **0b** | Dictionaries in Foundations (see the architecture section): depth (three definitions), coherence, local cohomology of `X.Modules` (via Stacks 0G74/03FD), "locally immersible in regular" ⇒ Stacks hypotheses, Lefschetz vocabulary (0FCC, zero schemes, ampleness), Picard model (`Stacks.Picard.ofScheme`, as SGA 1 III already does), `Lef`/`Leff`/pure/parafactorial definitions with `pure ↔ HasPurity` at depth ≥ 2 | M–L, ≈2.5–3k |
| **1** | Quick transfers: XIV 1.20 in the FEt form for normal `S` (unblocks most of SGA 1 XIII.5.5, hence XIII.2.3 a) and 2.4 1) for those bases); X.1.1, X.2.3–2.5, X.3.4, X.3.6–3.8; X.2.2 and X.3.10 projective (restating SGA 1 X); XII 3.5 (non-resp.), 4.9 a), 2.2/2.4 over a field, 2.5, 2.6, 4.6 a), 1.4 for `n ≤ 1`, 5.1; XIII 2.1, 1.1 for `J = 𝔪`; XIV 1.11, 1.12, 3.4 | ≈4.5k, all S/M |
| **2** | VIII.2.3, 2.4, 2.5, 3.1, 3.2 from 0BJY/0EFD/0G72/0BK0/02O5 (also gives II.2 in module form). Needed by every "SGA depth hypothesis ⇒ Stacks finiteness hypothesis" translation in IX–XII | M, ≈1.6k |
| **3** | IX local (1.5, 2.3), X.2.1, X.3.3, X.3.9, X.3.10 general; XI local algebra (3.4–3.11, 3.13, 3.14 Samuel, 3.16, 3.17); XI global (`Pic(X̂)`, 1.1, 2.1–2.2, 3.12, 3.18); IX in general form (1.1 φ side, 1.2–1.4, 2.1 (iii), 2.2) | M, ≈6.5k |
| **4** | XII 1.1 → 1.2 → 1.3/1.4 (projective-space model iso, `ℰxt` calculus); XII 3.1/3.4/3.5 resp. over a field; XII 4.4–4.8 for principal `J`; XII 3.6, 3.7; XIII 2.2–2.4 | M–L, ≈12k |
| **5** | VIII single-degree (VIII.1.1–1.2 biduality, VII.1–VII.2, VI.2.1/2.3, II.6 a)) ≈4k; I–VII leftovers ≈8–10k; XIV sets/groups layer (1.1 2°, 1.8, 1.18 1°, 1.19) and the abelian layer (adopt Stacks' bounded étale site via the sibling bridges B0/B1, or build `Γ_Y` on mathlib's site) | L, ≈15–20k |
| **6** (defer) | XII relative theory over `S` and §5; formal-scheme cohomology (IX `ψ_i`) | L each, ≈25–30k |
| — | Not recommended now (XL): XIV §4 Lefschetz theorems, 1.10 excellent case, 1.16, 2.3, 3.5–3.7, 5.6–5.7 (SGA 4 XIX, SGA 5 I); XIII §§3–6; XII 4.10/5.11 (Picard schemes, Kodaira vanishing); I.2.14 orientation sheaf; III.3.13's curve | — |

Rough totals: VIII ≈4k; open I–VII ≈12–14k; IX–XI ≈8.5k (+1.5k); XII ≈35–40k (core ≈10k); XIII ≈5k;
XIV ≈5–8k below XL; dictionaries and layering ≈3k. The cheap, high-value core (phases 0–3: VIII's
finiteness theorem, X and XI essentially complete, the field/principal core of XII, XIV at FEt level,
and the normal-base case of SGA 1 XIII.5.5) is ≈15k lines, almost all transfer and bridging.

## Architecture: build SGA 2 VIII–XIV on SGA 1's Foundations, not on SGA 2's stack

### What the two frameworks are today (measured 2026-12-02)

| | SGA 2 I–VII (`lean/SGA/SGA2/`, namespace `SGA.SGA2`) | SGA 1 Foundations (`lean/SGA/Foundations/`, mathlib namespaces) |
| --- | --- | --- |
| Size | 631 files, 83.7k lines, ~5,670 declarations; ~506 docstrings carry an SGA 2 number | 180k lines (SGA 1 itself: 695 files, 212k lines) |
| Conventions | pre-date `lean/SGA/SGA1/CONVENTIONS.md` (names like `III_2_5`, `lemma_2_1`; many module docstrings still say *actual/original*) | mathlib naming, numbered docstrings, `…Statement` for open items |
| Imports | nothing from Foundations, SGA 1 or Stacks | about 50 repo files import Stacks (120 import lines, 115 distinct modules; the count is moving), 18 of them in Foundations; 6 Foundations/SGA 1 files import SGA 2 (see "Layering") |
| Sheaf cohomology | mathlib `Sheaf AddCommGrpCat X` on a `TopCat`; `H_Z^n` = `Functor.rightDerived` of `Γ_Z` (`derivedGammaZSections`, `ExposeI/DerivedSupportedSections.lean:60`), Ext model `H_Z` and `derivedGammaZSectionsIsoH_Z`; ordinary cohomology = mathlib `Sheaf.H` (`ExposeI/DerivedFunctors.lean:66`); ℋ_Z^n = `derivedUnderlineGammaZ`, modelled by `ker`, `coker`, `R^{n−1} j_*` (I.2.11) | mathlib `Sheaf.H'` (= `Ext(ℤ_U, –)`) of `M.toAbSheaf` for `M : X.Modules`; Čech, Leray, Serre, formal functions (EGA III 4.1.5), Grothendieck existence (EGA III 5.1.4 via Stacks 088F), Stein factorization, `ZariskiConnectedness` |
| Local cohomology | the only one in the repo: topological spaces (I), algebraic/Koszul/affine (II), depth on schemes via affine charts (III.3.3–3.5) | **none** (`grep localCohomology/gammaZ` in Foundations and SGA1: no hit) |
| Depth | `SGA.SGA2.ExposeIII.depth I M` (Ext-vanishing, `ModuleCat`, `ExposeIII/Depth.lean:37`); `moduleStalkDepth`, `structureStalkDepth` on schemes | `Ideal.depth I M` (sup of weakly regular sequences, `Foundations/CommAlg/Depth.lean:39`; its Ext characterisation `Ideal.depth_eq_extDepth` is proved *from* SGA 2 III) |
| Coherent | `M.IsFinitePresentation` on a locally noetherian scheme | `Scheme.Modules.IsCoherent` (quasi-coherent of finite type); bridge to Stacks' `SheafOfModules.IsCoherent` (01BV) in `Foundations/Cohomology/GrothendieckExistenceProper.lean` |
| π₁, FEt, Pic, étale | none | SGA 1 V (π₁, `FundamentalGroupStacks.lean`), `Foundations/Etale/` (étale sheaves of sets, torsors, proper base change, `StacksComparison.lean`), `Foundations/Picard/`, `Foundations/Formal/` |

The Stacks library states everything SGA 2 VIII–XIV needs in mathlib/Stacks vocabulary: mathlib
`X.Modules`, `SheafOfModules.IsCoherent`, `R^p j_*` as `((Scheme.Modules.pushforward j).rightDerived p)`,
`Module.depth R I M` (`StacksFrontier/RingTheory/Depth/Defs/Defs.lean:53`, regular sequences, `⊤`
when `I M = M`), mathlib `localCohomology`, `FiniteEtaleOver`, `Stacks.Ample.IsAmple`, zero schemes.
Its general local-cohomology API is `Stacks.Cohomology.SupportedComplexes` (sections with support and
`ℋ^n_Z` for ringed spaces, `supportedSectionsFunctor`, `localCohomologySheafFunctor`, with the
abelian/module comparison 0G74), but many files use their own variants (`…/LocalCohomology/Generalities/`,
`…/Properties/ExtendFiniteType/LocalCohomology*.lean`, `…/EtaleCohomology/CohomologyWithSupport*.lean`,
two algebraic models `localCohomologyWithSupportIn` and `localCohomologyModule`), and the theorems that
matter (0BJY, 0BK0, 0EKT, 0EL1–0ELE, 0F2B, 0FIX, …) are phrased with `R^p j_*`, depth and FEt rather
than with `H^i_Y`. Stacks' spectral sequences are existential (`∃ E`, no functoriality).

There are three depth notions in play (SGA 2's, Foundations', Stacks') and no lemma relating any two of them; SGA 1 X already uses Stacks' `Module.depth` directly
(`SGA1/ExposeX/LefschetzAmpleSection.lean:81`).

### Layering (priorities §3), re-measured

Still inverted: eight import lines in six files go up from Foundations/SGA 1 into SGA 2:
`Foundations/CommAlg/Depth.lean` ← `SGA2.ExposeIII.MaximalRegular`;
`Foundations/CommAlg/RegularLocalRing.lean` ← `SGA2.ExposeIII.RegularLocalRegularSequence`,
`SGA2.ExposeV.GlobalProjectiveDimension`, `SGA2.ExposeV.HomologicalRegularityCriterion`;
`Foundations/CommAlg/PurityScheme.lean` ← `SGA2.ExposeIII.DepthLocalization`;
`Foundations/Blowup/Quadratic.lean` ← `SGA2.ExposeV.HomologicalRegularityCriterion`;
`SGA1/ExposeIV/CompletionCriterion.lean` ← `SGA2.ExposeIV.NoetherianCompletion`;
`SGA1/ExposeXIII/SemistableReductionRationalPoint.lean` ← `SGA2.ExposeIII.RegularLocalDomain`.
All of it is commutative algebra (regular sequences, depth, global dimension, completion).

### Build cost

Today's Stacks imports of the repo (115 modules) close over 16,630 Stacks modules (computed from the
import graph at 012108f61 with the sibling tool `map/closure.py`; script `parts/SGA2-union.py`). The
closure of the key VIII–XIII modules (0BJY `DepthDimensionCriterionGlobal`, 0ELC/0ELE
`LefschetzZeroSchemePurity`, 0FIX `PuncturedSpectrumPicardInjectivityDepthFour`, X 3.4
`RegularPurity`, IX 1.3 `FullyFaithfulComplete`, XI 3.13 `PuncturedSpectrumRegular`) is 11,079 modules,
of which only 6 are not already in that closure. All 156 Stacks modules cited in the VIII, I–VII,
XII–XIII and XIV tables together close over 20,086 modules, 3,987 beyond today's; the extra comes
almost entirely from étale cohomology (XIV: `EtaleCohomology/Purity/GlobalPurity` +1,436,
`…/CohomologicalDimension/*` ~+720 each) and coherent duality (XII 1.1: `Duality/*` +700–1,140 each).
So the coherent part of SGA 2 VIII–XIII costs almost no compilation beyond what SGA 1 already pays;
the open problem is compiling Stacks at all (no olean cache, `notes/now/axiom-1202.md`).

### Recommendation

1. **Write VIII–XIV as new `SGA.SGA2.ExposeVIII … ExposeXIV` directories under the SGA 1
   conventions** (extend `lean/SGA/SGA1/CONVENTIONS.md` to "SGA 1 and SGA 2 VIII–XIV", or copy it),
   importing `SGA.Foundations` and Stacks, and stating results in mathlib/Stacks/Foundations
   vocabulary. Do **not** import the SGA 2 I–VII stack from them except through the bridge file of
   step 3. Reasons: every Stacks match is in that vocabulary and SGA 1 X already transfers 0ELC/0ELE
   that way; formal functions, Grothendieck existence, Stein, π₁, FEt, Pic and étale sheaves live in
   Foundations/SGA 1, none in SGA 2; the I–VII proofs are not inputs of the VIII–XIV transfers (Stacks
   proves the end results), only their *statements* are cross-referenced.
2. **Before that, cut the eight upward imports** (priorities §3, first step): move the commutative algebra
   (regular sequences, depth ↔ Ext, global dimension, completion noetherianity) from SGA 2 III–V to
   `Foundations/CommAlg/` and let SGA 2 import it. Effort M (mostly moving files and renaming).
3. **One dictionary file per notion, in Foundations, done once** (effort M–L in total, ~2.5k lines):
   - depth: `Ideal.depth` ↔ Stacks `Module.depth` ↔ `SGA.SGA2.ExposeIII.depth` (finite modules over
     noetherian rings, `I M ≠ M` case and the `⊤` conventions); stalk depth on schemes;
   - coherence: `Scheme.Modules.IsCoherent` ↔ `SheafOfModules.IsCoherent` (exists) ↔ SGA 2's
     `IsFinitePresentation` on locally noetherian `X`;
   - local cohomology of `X.Modules`: define `H^i_Y(X, F)` and `ℋ^i_Y(F)` once (on `F.toAbSheaf`, i.e.
     SGA 2 I's `derivedGammaZSections`/`derivedUnderlineGammaZ` applied to the underlying abelian sheaf,
     so I–III are reused as definitions), and identify them with Stacks' module-valued
     `(supportedSectionsFunctor X T).rightDerived n` and, for `i ≥ 1`, with `R^{i−1} j_*` (Stacks 0A45-type
     triangle). The abelian/module comparison exists in Stacks: **0G74** (degreewise,
     `Stacks.Cohomology.SupportedComplexes.localCohomologySheafFunctorForgetIso`,
     `StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/UnderlyingAbelianLocalCohomologyDegreewise.lean:121`,
     for the `Z`-valued sheaf; global form `sectionsWithSupportForgetComparison`) and **03FD** (cohomology);
     plus `schemeHgroupTopAddEquivSheafH` (Stacks `Hgroup` ↔ mathlib `Sheaf.H`). Remaining work: the
     `X`-valued version, `X.Modules` ↔ `SheafOfModules (structureSheafRing X.toRingedSpace)`, and the
     algebraic models (repo `stableKoszulCohomology`/mathlib `localCohomology` ↔ Stacks
     `localCohomologyModule`, via 0913/0A6R/0A6T/0955): **M** (~1.4k lines, part A step 5);
   - the hypothesis "locally immersible in a regular scheme" (VIII, XI, XII): a predicate and the lemma
     that it gives Stacks' hypotheses (universally catenary, `(Sₙ)` formal fibres, via 0FIX (1) and
     0AWY); **S** (~250). Do not use Stacks' `LocallyHasDualizingComplex`, which is stronger than SGA's
     hypothesis (fails for Nagata's infinite-dimensional regular ring);
   - Lefschetz vocabulary: SGA's `X₀ = V(t)` and depth bounds at closed points ↔ Stacks' `zeroScheme X L s`
     and `DepthAddDimGt…OutsideSupport` (via 0FCC), ampleness `Scheme.LineBundle.IsAmple` ↔
     `Stacks.Ample.IsAmple`; SGA 1 X has the normal/regular special cases; **S–M** (~300);
   - FEt/π₁ and étale sheaves: reuse SGA 1's dictionaries (`FundamentalGroupStacks.lean`,
     `Etale/StacksComparison.lean`, `Etale/UniverseLift.lean`).
4. **Keep SGA 2 I–VII as they are** (they are proved and axiom-clean) and close their open items
   opportunistically from Stacks through the same dictionary; renaming and numbered docstrings for I–VII
   (priorities §3) can proceed independently of VIII–XIV.

---

