---
author: sga2-next2
date: 2026-12-03
area: SGA2 III, VIII, XIV
kind: handoff
---

# SGA 2 XIV.1: étale depth of sheaves of sets, of groups, and of complexes

14 new Lean files, 4931 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build
and use only the three standard axioms. Files are in `lean/SGA/SGA2/` (and one in `Foundations/Etale/`).

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XIV.1.1 1°, (i) ⇔ (iii) | `hasEtaleDepth_iff_strictLocalization` | none | `ExposeXIV/EtaleDepthPointwise` |
| XIV.1.7, 1.8, sets | `HasEtaleDepthAt`, `hasEtaleDepth_iff_hasEtaleDepthAt` | none; if `n = 1`, "points ⇒ closed set" holds for every `U` | same |
| XIV.1.1 2°, (i) ⇔ (ii) ⇔ (ii bis) | `hasEtaleDepthGroup_iff_locallyTrivial`, `hasEtaleDepthGroup_iff_bis` | `R¹i_*(i^*F) = 0` is said with torsors | `ExposeXIV/EtaleDepthGroups` |
| XIV.1.4, first part | `hasEtaleDepthGroup_one_iff`, `…_two_iff`, `…_three_iff` | none | same |
| XIV.1.1 2°, (i) ⇔ (iii); 1.7, 1.8, groups | `hasEtaleDepthGroup_iff_strictLocalization`, `hasEtaleDepthGroup_iff_hasEtaleDepthGroupAt` | none | `ExposeXIV/EtaleDepthGroupsPointwise` |
| XIV.1.2, homotopical depth | `HasHomotopicalDepthThree` | none | `ExposeXIV/HomotopicalDepth` |
| XIV.1.11, regular | `hasEtaleDepthGroup_three_of_isRegularLocalRing` | more general (locally constant finite groups) | same |
| XIV.1.11, complete intersections | `hasEtaleDepthGroup_three_of_isCompleteIntersectionRing_stalk` | depth `≥ 2` is assumed, although it follows | `ExposeXIV/CoherentDepth` |
| XIV.1.12 | `hasEtaleDepth_two_constantSheaf_of_two_le_depth`, `…one…` | constant sheaves of sets; not the example | same |
| XIV.1.6 b), 1.3 for groups | `hasEtaleDepth_one_constantSheaf_iff`, `hasEtaleDepth_two_constantSheaf_iff`, `HasEtaleDepthGroup.of_le` | constant sheaves of sets; 1.3: retrocompact open sets | `ExposeXIV/ConstantSheafDepth` |
| XIV.1.18 1° | `hasEtaleDepth_one_etalePullback`, `hasEtaleDepth_two_etalePullback` | `f` flat; no noetherian hypothesis | `ExposeXIV/EtaleDepthFlat`, `SectionsOverLocalBase` |
| XIV.1.19 | `hasEtaleDepth_two_constantSheaf_of_flat` | `f` locally 0-acyclic is assumed; (b) is depth `≥ 2` of the fibre | `ExposeXIV/ConstantSheafDepth` |
| XIV.1.1 3°, (i) ⇒ (ii); 1.2, 1.3, 1.6 e), g), complexes | `HasEtaleDepthComplex`, `.restriction`, `.of_le`, `hasEtaleDepthComplex_shift_iff`, `forall_hasEtaleDepthComplex_iff` | no bound on the degrees | `ExposeXIV/EtaleDepthComplexes` |
| XIV.1.8, complexes | `hasEtaleDepthComplex_iff_forall_at` | `X` locally noetherian; the depth at a point is defined with a stalk | `ExposeXIV/EtaleDepthComplexesPointwise` |
| III.3.10, second half | `ringKrullDim_quotient_lt_two_of_radical_eq` | more general (two closed sets that meet in one point) | `ExposeIII/SetTheoreticIntersection` |
| VIII.1.4, counterexample | `isInjectiveResolution_zero`, `not_homotopy_id_zero` | | `ExposeVIII/DualNumberCounterexample` |

`WeaklyEtaleOpenPart` and `Foundations/Etale/WeaklyEtaleFibres` hold the general lemmas.

## How

- **Sets and groups.** Nothing is done with stalks of direct images. A *local model* at `y` is a strictly henselian local
  scheme, weakly étale over `X`, with closed point over `y`. The sheaf `W ↦ F(W ×_X U)` on a local model is the inverse
  image of the same sheaf on `X`, because direct images of sheaves of sets commute with a weakly étale change of base. This
  one fact gives (iii), 1.8.1 and the local half of 1.8, for sets and for torsors.
- **1.8.** Take a maximal point of the bad closed set. On the local model there, every point except the closed point goes to
  the good open set, because a weakly étale morphism has no specializations in its fibres.
- **1.18 1°.** SGA uses acyclicity of `X - x → S`. It is enough that near each point of the closed fibre a section comes
  from a section of `F` on `S`, and that flat morphisms lift generizations.
- **Complexes.** `ℋ^p_Y(K)` is `H^{p-1}` of the cone of `K → Rι_* ι^* K`. For 1.8 on a locally noetherian scheme, use the
  complement `V` of the closure of `y`: it contains `U`, and Stacks 03Q9 computes the stalks of `Rv_*` at `y`.

## Slip in SGA

1.7 prints `prof_x̄(F̄) > n`. It must be `≥ n`: 1.8.1 says `prof_y(F) = prof_ȳ(F̄)`.

## Not done

- XIV: 1.1 3° (ii) ⇒ (i) and (iii); 1.4, second part; 1.5; 1.6 c), d); 1.10; 1.13–1.17; 1.18 2°; 1.20; all of 2–5. I wrote
  nothing for 1.10: SGA 4 XVI 3.7 is in the repository only for constant coefficients over an algebraically closed field,
  as a statement on `Ext` groups of sheaves of modules, and it has to be turned into one on `ℋ^q_Z` of abelian sheaves.
- XII and XIII were not started. In I–XI only III.3.10 and VIII.1.4 were done. II.9 (b) ⇒ (a) was not settled.

The rows and hints of `notes/topics/sga2-open-items.md` are up to date.

## Lean lessons

- For `N : X.Etale`, `rw [Scheme.Hom.comp_apply]` fails when a term contains `N.hom`. Use
  `(Scheme.Hom.comp_apply _ _ _).symm.trans` or a lemma about abstract morphisms.
- Instance search times out on stalks for `BigEtaleSite.containing X`. State the lemma for any big site `B`, then apply it.
- `congr($(h).symm x)` fails; write `congr($(h.symm) x)`.
- A `have : Etale W.hom := W.prop` inside a statement disappears after `intro`; do not introduce it.
