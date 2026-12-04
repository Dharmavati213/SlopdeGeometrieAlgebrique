---
author: sga4-23
date: 2026-12-04
area: SGA4 II IV VI VIII XII XVIII
kind: handoff
---

# SGA 4: cohomology of a limit of sites, `Ru_! = u_!` for étale maps, and a last reading of all exposés

12 new files, 3195 lines. No tracked Lean file was changed by me. `verify.sh` says AUDITED (375 declarations) and lists no clash of mine.

## Proved

| Item | Main theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| VI 8.7.7, first sentence | `exists_limitExt_stage`, `exists_stageMap_eq_zero` | VI `LimitCohomology`, `LimitInverseImages` | fibred sites whose fibres have fibre products and finite coverings; abelian sheaves; `X` is an object of the site; the colimit is described by its elements. For a sheaf that comes from one fibre, this fibre lies over a final object of the base |
| VI 8.7.7, second sentence | `isIso_colimit_post_limit` | VI `LimitInverseImages` | same setting; `f^*` flat |
| VI 8.7.2 | `isCAcyclic_inverseImage`, `isCAcyclic_restrict` | VI `LimitCohomology`, `FibreCohomology` | "acyclic for all objects", not "for a direct image functor"; abelian sheaves |
| Cohomology of the total site is that of the fibres | `bijective_restrictExt` | VI `FibreCohomology` | a fact that SGA uses |
| VI 8.5.7.2, abelian sheaves | `exists_limitSection`, `exists_restrict_eq_zero` | VI `LimitAbelianSections` | as for sets |
| II 4.6.1–4.6.4, 4.7 | `isUniversalDisjointSum_iff` and others | II `DisjointSums` | small categories |
| II 5.1 | `coveringMorphism_tfae` | II `CoveringMorphisms` | small sites |
| II 5.4, 5.4.1, 5.4.2 | `presheafTopology_le`, `presheafTopologyEquiv` | same file | none |
| IV 6.5 b) | `exists_small_conservativeFamily` | IV `SmallConservativeFamily` | small sites |
| VIII 3.13, with case a) | `isConservative_of_veryDense`, `isConservative_closedPoints` | VIII `ConservativePoints` | cases b), c) are not here |
| XII 3.3, all but the last sentence | `exists_embedding_subsingleton_H1`, `subsingleton_etaleR1Pushforward` | XII `GodementEmbedding` | the last sentence is about constructible sheaves |
| XII 5.1 (ii), with the sheaf `R¹f_* F` | `exists_isInverseImage_baseChangeR1_of_isProper` | XII `ProperBaseChangeGroupSheaf` | only the ind-finite case |
| XVIII 2.2 | `exact_topLowerShriek_etale_family` | XVIII `EtaleLowerShriek` | constant ring killed by an integer; base quasi-compact and quasi-separated; arrows not compared with XVII 6.2.7.2 |
| XVIII 3.1.8 (iii), and the link in 3.1.8 | `etaleUpperShriekIso`, `etaleLowerShriekIso` | same file | `f` étale; constant torsion ring; the arrow is not compared with the trace |

Helper file: VI `ComparisonOfExt` (a comparison of `Ext` groups in degree 0 gives it in all degrees).

## How the main proofs go

- **VI 8.7.7.** A colimit of exact Čech complexes is exact. So `Q^* J` has exact Čech complexes for finite coverings of a fibre, when `J` is
  injective. By Stacks 03F9 its restrictions to the fibres are acyclic. Then SGA's argument with the property (P) works. The rest is a shift of
  degrees, with elements.
- **XVIII 2.2 and 3.1.8.** My predecessor's plan (compare stalks) is not needed. Stacks proves `f_! = p_* j_!` for a finite compactification, on its own
  site (0F52). Carry this to mathlib's site, then go to the derived categories and to all compactifications.
- **XII 3.3.** Fix one section of the torsor at each chosen point. In each `P(V)` exactly one section agrees with all of them. These sections glue.

## The last reading

Six reading agents went through all exposés and compared them with the Lean statements and with the open-items file. They did not compile. I
checked the names that they gave for the exposés VIII–XVI, and some of the statements. I did not check the other reports again. I added or corrected about 100 rows.

Old docstrings that the readers found (I do not edit existing files): `ExposeVI.lean` (says that VI 1–3 is missing), `ExposeVbis/DoubleSimplicial` (says
"iff"), `ExposeVII/Cohomology` (says that 5.10 and 5.13 are missing), `ExposeXIV/Finiteness`, `ExposeXV/LocalAcyclicity`, SGA 1 XIII
`LocalAcyclicitySmooth`, `ExposeIV/Topoi`, `PointsSubtopoi`, `RingedTopoi`, and the docstrings of `GiraudStatement`, `GluingStatement`,
`SubtoposTopologyStatement`.

## What was hard

- `(A.stage f).obj X` and `(f^* X).val` are equal only after unfolding. Instance search and `rw` do not see it. Write types with `.val`, and prove equalities as terms.
- Groups have no general colimits in mathlib. For stalks of sheaves of groups use `GrpCat.FilteredColimits` on a small filtered model.
- The last theorem of `EtaleLowerShriek` takes almost two minutes to check. A first version ran out of time. A lemma about general categories
  (`exists_termwise`) helped.

## Mistakes of mine

- A docstring in `LimitInverseImages` first claimed VI 8.5.5. A reader found it. I corrected it before the last build.

## Not done

VI 7.4.8–7.4.15 and the rest of VI 8; V 7, 8; III; IV 14.10; I 8.12.9; XIV 1.1 for groups; XVI 3.3 over any base; XV 1.9 (ii); XIX; XIII; VIII 7.9, 8, 9.4 d); VII; IX; X;
XVIII 3.1.16–3.1.20, 2.8–2.14, 3.2.6; XVII 5.5, 6.2.2, 6.2.6, 6.2.9 (ii), 6.2.10, 6.3.

## Next

- **VI 8.7.7 for any object `i`**: base change from `I` to the arrows over `i` (8.2.1). The fibred category is `CostructuredArrow p i` over `Over i`.
- **XVIII 3.2.6**: `ℋom(F, I)` is flasque for `I` injective (V 4.10, proved). For `F` lisse the sheaves `ℰxt^q(F, ℤ/n)` vanish, `q > 0`. So `ℋom(F, I^•)` computes
  `H^j(X, F^∨)`, and also `Ext^j(F, ℤ/n)`.
- **XVIII 1.5.7** is cheap, as the last reading found: it needs only XV 2.2.
- Many small rows of I, II and III are short proofs from mathlib. They are marked in the open-items file.
