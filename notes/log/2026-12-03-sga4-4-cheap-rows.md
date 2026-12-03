---
author: sga4-4
date: 2026-12-03
area: SGA4 I II III V VII VIII IX X XI XII XVII XVIII, Foundations/Etale
kind: handoff
---

# SGA 4: the "false" rows, and many cheap rows

## The rows marked "false"

I read the whole section around each one, in the translation.

| Item | What is wrong | Done in Lean |
| --- | --- | --- |
| IV 9.4.6 | misprint: the open set is `⋂ U_i`, SGA prints `⋃ U_i` | nothing |
| XI 4.3 (ii) | false as printed; true if the target is separated | `existsUnique_hom_map_eq` (the true form) |
| XVI 2.2 | slip: SGA leaves out "`F` locally constant", which 2.1 says | the true form was there, for modules |
| XVII 5.5.37 | false as printed; true over an algebraically closed field | both: `not_exists_fixedPart_add_nilpotentPart`, `existsUnique_fixedPart_add_nilpotentPart` |
| XVII 5.5.36 | false as printed, by the same example | only the example, in a comment |
| XVIII 1.5.9 | false as printed; a note in the new edition corrects it | nothing |
| XVIII 2.2 | slip: the family must cover `X` | nothing |

SGA uses XVII 5.5.36 and 5.5.37 only over an algebraically closed field, where they hold.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| I 4.2, 5.6 | `ExposeI/SievesAndKanExtensions` | 5.6: both categories are small |
| II 3.2 | `ExposeII/PlusConstruction` | none |
| II 4.1.1 | `ExposeII/ColimitOfRepresentables` | sets in the universe of the maps of the site |
| III 2.5 (end), 2.6 | `ExposeIII/AdjointTriple` | 2.6: existence of the adjoints is assumed |
| V 3.5 | `ExposeV/ModuleCohomology` | small sites; only over objects of the site |
| VII 3.1, 3.2, 4.1 (i) | `ExposeVII/RestrictedSite` | 4.1 (i): sheaves with values in the next universe |
| VII 4.4 | `ExposeVII/AffineVanishing` | none |
| VII 5.11 | `ExposeVII/HigherDirectImageLimits` | any system of sheaves |
| VIII 2.5, 9.1 (first part), 9.4 a)–c) | `ExposeVIII/SheafDescent` | 9.4 on Stacks' étale site |
| VIII 5.7 | `ExposeVIII/Immersions` | none |
| VIII 6.1 | `ExposeVIII/OpenSubsets` | none |
| VIII 6.4 | `ExposeVIII/SupportedSheaves` | none |
| VIII 8.6 | `ExposeVIII/HenselianRestriction` | torsion sheaves only |
| IX 1.1, 1.2 (ii)–(v) in part | `ExposeIX/TorsionSheaves` | étale site; (iv), (v) for all primes |
| IX 2.4 (i)–(iii), 2.8, 2.14 for sets | `ExposeIX/ConstructibleSetsFunctoriality` | 2.8: quasi-compact, quasi-separated; 2.14 (ii): noetherian |
| IX 2.6, 2.7.2, 2.7.3 for sets | `ExposeIX/ConstructibleSets` | none |
| IX 2.9 (ii) for sets | `ExposeIX/NoetherianSets` | none |
| IX 2.7.3 (`Hom`), 2.10 for modules | `ExposeIX/ConstructibleModules` | commutative noetherian ring |
| X 2.1 | `ExposeX/FieldExtensions` | the inequality, `ℓ ≠ char k` |
| X 4.3 | `ExposeX/FiniteTypeBound` | `cd k` for all torsion sheaves, instead of `cd_ℓ k` |
| XI 4.4 (i) | `ExposeXI/LocallyConstantSheaves` | sheaves of sets, as finite coverings of `X(ℂ)`; not shown to be `ε^*` |
| XII 5.1 (ii) injective, 5.2 (i), 5.9 | `ExposeXII/SetsAndGroups` | 5.1 (ii) in torsor form; 5.9 for coverings |
| XVII 4.3.1 | `ExposeXVII/ProperBaseChangeComplexes` | without the complex `L`; constant commutative ring |
| XVII 5.1.6 | `ExposeXVII/ProperExtensionByZero` | constant ring; complexes bounded below |
| XVIII 1.6.8 | `ExposeXVIII/ConnectedNeighbourhood` | `f` quasi-compact and quasi-separated |
| XVIII 2.3, 2.4 | `ExposeXVIII/CohenMacaulayMorphisms` | 2.3: open and dense only |

`Foundations/Etale/ConstructibleSets` says that "constructible" for sheaves of sets does not depend on the chosen big
étale site. `Foundations/Etale/BigEtaleSite` says that étale schemes sit cocontinuously in all schemes.

## What was hard

- Universes. With values in `Type (u + 1)`, Lean gets stuck on `u + 1 =?= max (u + 1) ?v`. Three things help: name the
  instance (`instHasSheafifyType.{u, u + 1}`) and make it a local instance of priority 10000; prove the argument in an
  abstract category and apply it once; give a helper lemma the instance as an ordinary implicit argument.
- Instances about `@Etale` fail without `set_option backward.isDefEq.respectTransparency false`.

- A name clash. Stacks' `LocallyFiniteTypeSiteSmallEtale` declares `AlgebraicGeometry.Scheme.Etale.etale_left`, and so does
  `Foundations/Etale/LocalAcyclicityBaseChange`. Any file that imports both fails. I had to drop X 4.2 for this reason.
  Renaming the lemma in our file (three places) would unblock it.

## Tip

Stacks marks 6,137 places with SGA 4 numbers (`@[sga "4 VIII 6.1"]`). A short script that lists them with "built or
not" finds the cheap rows much faster than reading. Check every number against the translation.

## Left, and what I would do next

- IX §2 for sheaves of groups; IX 2.9 (i); X 4.2 (see the clash above), then X 4.3 from 4.2 and 2.1 (a dimension
  formula is missing).
- XII 5.5 (i) and 5.7. Stacks `ProperHenselianLocalSections` (0DFZ) is about algebraic spaces, so it does not apply directly.
- VII 5.13: one line, once the Stacks module `DirectImageSystemColimitPresentation` is built (requested). VII 5.10: the
  Stacks limit theorem asks for laws on cohomology that I did not check.
- XI 4.4 (i) as an equivalence given by `ε^*`; XI 4.0–4.2.
- XVI 2.1, 2.5, and the rows of XVII 5 marked "cheap": not started.
