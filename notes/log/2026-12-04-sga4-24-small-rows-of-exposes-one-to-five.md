---
author: sga4-24
date: 2026-12-04
area: SGA4 I II III IV V XVIII
kind: handoff
---

# SGA 4: the small rows of exposés I to IV, and two more

22 new files, 4578 lines. No tracked Lean file was changed by me. `verify.sh` says AUDITED (457 declarations). It prints "204 clashes" and
lists no name after its filter.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| I 1.1.1, 2.3, 2.4.2, 2.5.0, 2.7.1, 2.12, 3.3, 5.2, 5.4 (4), 5.6, 5.7 b), 6.1.1 | I `LimitTests` | none |
| I 4.2.1, 5.10–5.12 | I `SlicesOfPresheaves` | none |
| I 5.13, 5.14 | I `SliceKanExtension` | 5.14: `u` is also faithful |
| I 6.5 (iii), (iv) | I `DiscreteFibrationSlices` | (iii) with "`p` is faithful" |
| I 7.2 (iii) c), 7.3 (ii), 7.4, 7.5, 7.5.2, 7.11, 7.12 | I `GeneratingFamiliesCounts` | "generating by epimorphisms" where SGA's proofs use it; 7.12 without the number |
| I 7.1.1, 7.6, 7.8 (end), 10.3, 10.6, 10.9, 10.10 | I `Glossary` | none |
| I 7.13 | IV `InjectiveObjects` | none; by powers of `Ω`, not by modules |
| I 8.1.2, 8.1.3, 8.2.3, 8.2.4.6 | I `CofinalFunctors` | 8.2.3: only "if" |
| I 8.2.5.1, 8.5.4.4, 8.9.1, 8.9.3, 8.9.4, 8.10.5, 8.11.6, 8.12.8.1 | I `IndLimits` | 8.11.6 in the right form |
| I 8.7.5 (end), 8.7.6, 8.12.6 | I `IndExtensions` | 8.12.6: no infinite chains of strict quotients |
| II 3.0.1–3.0.4, 3.4, 4.10–4.12, for every `𝒰`-site | II `UniverseSites` | 3.4 without `i a = L L` |
| II 3.6 | II `UniverseChange` | none |
| II 1.3.1, 1.4, 2.4, 2.7 (2), 3.1, 5.3.1, 6.2 (2) | II `Pretopologies` | 3.1: small sites, or a larger universe |
| II 4.3 (1) for any index category; IV 5.5.3 | IV `PullbackRightAdjoint` | for a topos |
| II 4.3 (2), 4.3.1 (2), 4.4.0, 4.9 | IV `GeneratorsOfTopoi` | for a topos; 4.4.0 for a site with an associated sheaf functor |
| III 1.2 (iii), (iv), 1.3 5), 1.4 | III `ContinuousFunctors` | both sites small; 1.4 is a natural isomorphism |
| III 1.6, 1.9.1, 1.9.2, 2.3 (2), 2.7, 3.3 | III `PairwiseFibreProducts` | none |
| IV 4.3, 9.2.1 | IV `MorphismsToSets` | 9.2.1: small sites |
| IV 6.7.3, first part | IV `PointsOfSlices` | none |
| IV 8.2 for a site | IV `LocalRelations` | none |
| V 0.2 | V `InjectivesAndAdjoints` | "exact" is said as "keeps monomorphisms" |
| XVIII 1.5.7 | XVIII `TorsorsOnAffineSpace` | two bijections (sections, classes of torsors) in place of the equivalence |

## SGA statements that are false as printed

I read the whole sections first. The first four counterexamples are proved in Lean.

- **I 5.14** and **I 6.5 (iii) ⇒ (i)**: a group with two elements, as a category with one object, and its functor to a point.
- **I 8.2.3**, "only if": the ordinals of the universe, and their functor to a point.
- **I 8.11.6** for a small `C`: two objects and no other arrows. (True if `C` has finite limits.)
- **I 8.11.6** for a `C` with small products: the category of non-empty sets. Checked by hand only. SGA's reason needs sums.

## What was hard

- `rw` often fails, because Lean now checks types without unfolding names. Chains of `Eq.trans` and `congrArg` work.
- Lean's category of sheaves on a large site has its arrows in a larger universe. So `IsTopos` does not apply to it. Pass to a small site,
  and carry the result back with the equivalence (`IsUSite.exists_small_dense`).

## Mistakes of mine

- Once I made an empty scratch file with a heredoc, which the brief forbids. I removed it in the same command.
- For three files (`Glossary`, `PointsOfSlices`, `LocalRelations`) I sent the check "does this file exist?" and the write together. The check came
  first and found nothing, but I had not read its answer before writing.
- Some checks ran on files that still had a `sorry`, while I worked on them. None is left.

## Not done

Everything else. In the small rows: I 5.4 (3), 7.5.3, the number in 7.12, 8.12.9; II 3.3, 4.6.1–4.7 and 5.1 on large sites; III 1.5, 1.7,
2.4, 2.5, 3.4–3.6, 5.1–5.5; most of IV; V after 0.2; VI to XVII not started.

## Next

- `IsUSite` gives the missing large-site cases in II 4.6–5.1 and III 3.5, 5.2, 5.4. Use the equivalence with the small site.
- IV 6.7.2: show that every point of `E/X` comes from `pointOfSlice`.
- IV 5.10–5.12: the right adjoint of `f^*` now exists (`isLeftAdjoint_pullback`).
