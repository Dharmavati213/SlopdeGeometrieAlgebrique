---
author: sga4-21
date: 2026-12-03
area: SGA4 VI VIII IX
kind: handoff
---

# SGA 4: limits of sites and topoi, descent of étale sheaves, specialization arrows

11 new files, about 3570 lines. No tracked Lean file was changed. `verify.sh` says AUDITED (353 declarations) and lists no clash of mine.

I worked on group (1) (only VI 7.4 and VI 8) and on group (2) (VIII 5.2, 7, 9, and IX 3.6). I did not touch groups (3) and (4).

## Proved

"Fibred site" means: a fibred category with topologies on the fibres. Its base is cofiltered, except in 7.4.

| Item | File | Difference from SGA |
| --- | --- | --- |
| VI 7.4.5–7.4.7 | `ExposeVI/SectionsOfFibredTopos` | more general: the functors `f^*` only have to be continuous |
| VI 8.2.2 (i) ⇔ (ii) ⇔ (iv), 8.2.3 1), 8.2.4 2) | `ExposeVI/LimitSite` | in SGA's words for small sites; for all sites with "covering-flat" |
| VI 8.2.3 2) | same file | a site `D` in place of a topos `D` |
| VI 8.1.4 (existence) | `ExposeVI/LimitSiteCoherent` | fibred sites |
| VI 8.3.4, 8.3.6 | same file | 8.3.4: the fibres have finite limits. 8.3.6: coverings by sieves |
| VI 8.3.13, first part; 8.3.14 | same file | fibred sites with finite limits and finite coverings, in place of topoi |
| VI 8.2.9 | `ExposeVI/LimitSheaves` | fibred sites |
| VI 8.5.7.2 | `ExposeVI/LimitGlobalSections` | `X` is an object of the site; the colimit is described by its elements |
| VI 8.7.2, the main step | `ExposeVI/LimitAcyclic` | abelian sheaves; the hypothesis is about the total site, not the fibres |
| VIII 9.1 (second part), 9.2 | `ExposeVIII/UniversallySubmersiveDescent` | the inverse images are given, as maps of sections. That they exist in this form is not proved |
| VIII 7.2–7.5; 7.6 on objects | `ExposeVIII/SpecializationArrows` | 7.3 is more general: `Z` is weakly étale |
| VIII 5.2, with the repo's strict localization | `ExposeVIII/StrictLocalizationComparison` | an isomorphism exists; SGA says that the canonical map is one |
| The two strict localizations (repo and Stacks) are the same | same file | — |
| IX 3.6 (ii) | `ExposeIX/GeometricallyUnibranch` | any constant group without torsion |

Helper file: `Foundations/Topos/CoveringFlat`. A continuous functor between small sites is a morphism of sites iff it is covering-flat. Covering-flat
is a condition with three clauses, about arrows `V → u(X)`, which have to hold locally on `V`.

## How the main proofs go

- **VI 8.2.2.** "Covering-flat" has three clauses. Each one is about one or two objects. So it can be checked at one stage `F_i`, after a pullback.
- **VI 8.3.6.** Take the sieves all of whose pullbacks contain a finite covering. They form a topology. The covering sieves of the fibres belong to
  it, so it contains the topology of the limit.
- **VI 8.7.2.** Embed `N` in an injective sheaf `J`. The quotient presheaf `J/N` becomes a sheaf on the total site. A presheaf on the limit is a sheaf
  iff it becomes one on the total site. So `J/N` is a sheaf. Nothing finite is needed.
- **VIII 9.2.** Compare the section `s'` with a section `x` of the sheaf on `X`. The set where they agree is open in `X'`, and it is a union of fibres.
  So its image in `X` is open.
- **IX 3.6 (ii).** Exactly one point over the generic point of `X` specializes to a given point. In an affine neighbourhood only finitely many points lie
  over the generic point. Remove the closures of the others.

## What was hard

- `⟨X, rfl⟩ : Fiber p (p.obj X)` has the wrong type for instance search. Use `toFibre p X`. Terms like `Y.val` with `Y` in a fibre block `rw`. Write
  equalities as terms (`Eq.trans`, `congrArg`).
- In `rintro`, the pattern for a member of `Sieve.ofArrows Y g` changes the meaning of the name `Y`. Use `Sieve.mem_ofArrows_iff`.

## Mistakes of mine

- My first drafts of two files had `sorry` in them for a short time. None is left; `verify.sh` checks this.
- Two docstrings (VIII 5.2, 9.1) first said more than the Lean statement. I corrected them before the last check.

## Not done

In group (1): VI 7.4.8–7.4.15 and the rest of VI 8; V 7, 8; III 1, 3, 5.5 (2); IV 14.10; I 8.12.9; II. In group (2): VIII 8, 7.9, 9.3, 9.4 d); VII; the rest of
IX; X 5, 6; XII 3.3. All of groups (3) and (4).

## Next

- **VI 8.7.7 for fibred sites.** What is left:
  1. Cohomology of the total site at `X` is the cohomology of the fibre of `X`.
  2. If `F` is injective on the total site, then `Q_* Q^* F` is acyclic. On a fibre it is the filtered colimit of the sheaves `f_* F_j`, by
     `isSheaf_lan`. Cohomology commutes with filtered colimits there (Stacks 0739).
  3. By `isCAcyclic_of_directImage`, `Q^* F` is acyclic. Then use induction on the degree, with elements: each class comes from some `X' → X`,
     and a class that dies does so on a smaller `X'' → X'`.
- **VI 8.2.3 2) for topoi**: needs IV 4.9.4 as an equivalence of categories.
- **VIII 9.3**: the same proof as 9.2, with "`Φ x` lies in the subsheaf" in place of "`s'` and `x` agree".
- **VIII 9.1**: to build `InverseImageData` for every sheaf, take `A''` as an inverse image of `A'`, and get the map along the second projection from the
  universal property of `A'`.
