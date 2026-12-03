---
author: sga4-10
date: 2026-12-03
area: SGA4 IX X XII XIV XV XVI, Foundations/Etale
kind: handoff
---

# SGA 4: proper base change for sets and groups, and a few other rows

16 new files, 2141 lines. No existing Lean file was edited. `verify.sh` says AUDITED and shows no clash.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| XII 3.1 | `ExposeXII/QuotientSequence` | on global sections, on any site; not the sheaf form on `Y` |
| XII 3.2 | `ExposeXII/LeraySequence` | in terms of torsors; "locally trivial on `Y`" in place of the sheaf `R¹f_* F` |
| XII 5.1 (ii), 5.2 (ii) | `ExposeXII/HenselianBase` | in terms of torsors over étale neighbourhoods |
| XII 5.4 (i), (ii), 5.5 (i), (ii) | `ExposeXII/HenselianBase` | none (5.4 is for local maps of strictly henselian rings, which is more) |
| XII 5.4 (iii) | `ExposeXII/SeparablyClosedExtension` | none |
| XII 5.5 (iii) | `ExposeXII/HenselianTorsion` | none |
| XII 5.7 | `ExposeXII/ConnectedComponents` | none |
| XII 5.9 | `ExposeXII/FundamentalGroup` | none; "the closed fibre is connected" is an instance argument in the second statement |
| XII 6.5 (i), in part | `ExposeXII/TorsorsAlongMorphism` | only: `H¹(X, F) → H¹(X', h^*F)` is injective |
| XII 6.6 (i), (ii) | `ExposeXII/TorsorsAlongMorphism` | none |
| IX 2.14 (ii), 2.14.1 | `ExposeIX/FiniteEmbedding` | abelian sheaves; groups with an integral morphism; 2.14.1 for `X` integral and normal |
| X 4.2, 4.3 | `ExposeX/UpperBound` | `ℓ` invertible; Gabber's theorem is a hypothesis `hG` (see below) |
| XIV 1.1 for sets | `ExposeXIV/ConstructibleDirectImage` | noetherian base |
| XV 1.2 | `ExposeXV/QuasiFinite` | none |
| XVI 1.6, in part | `ExposeXVI/FieldExtensionSections` | sets; for groups only the injectivity on `H¹` |

## How the main proofs go

- **Henselian base, sets.** Stacks has the theorem for values in the next universe. `SectionsHenselian` moves it to `Type u`.
- **Henselian base, groups.** SGA uses Godement's embedding. I do this instead. By SGA 1 XIII 1.4, a torsor `P₀` on the closed fibre
  comes from a torsor `R` on a finite étale covering `π : X'' → X`. So `P₀` sits in the inverse image of `π_* R`. A torsor under a
  subgroup is the same as a section of a sheaf of sets (6.6 (ii)), and sections are known.
- **Henselian base, torsion sheaves.** No Hochschild–Serre. An injective `ℤ/ℓ`-module on `X` has no higher direct images. Then
  Gabber's theorem on the affine base shows that its restriction to the closed fibre has no cohomology.
- **XIV 1.1 for sets.** A constructible sheaf is the kernel of two maps between sheaves `p_* C`, with `p` finite and `C` constant and
  finite. So it is enough to treat constant sheaves, and there the Stein factorization helps.

## A name clash blocks X 4.2

Stacks proves Gabber's theorem (`hG`) in `Topologies/Etale/LocallyFiniteTypeSiteGabberUnconditional`. This module cannot be
imported: it declares `AlgebraicGeometry.Scheme.isLimitOfIsColimitΓ`, and so does `SGA/Foundations/StrictLocalizationLimit` (three
places there). Rename ours. Then `hG` can be dropped from `ExposeX/UpperBound`.

## What was hard

- One big proof with many `let`s timed out, even with 2,000,000 heartbeats. The same proof, as a lemma about abstract schemes and
  maps, took 20 seconds.
- `SectionMap.directImage` is only for values in `Type (u + 1)`. I wrote `sectionMapDirectImage` for `Type u`.
- For `Sheaf J (Type (u + 1))`, give the instances by hand: state them for sheaves with any values, then apply. Use a chosen limit
  cone as an argument, and never `limit` itself.
- `verify.sh` loads all modules at once, and found the clash above. A single file had built without problems.

## Not done

- VII 5.10 and 5.14, VIII §§7 and 9, IX §4, XIII 1.5, 2.2, 2.3 and 3.x: not started.
- XVII 5.4.2, 5.4.4, 5.5, 6.x and XVIII §§1–3: not started.
- XV 2.1 and XVI 1.2 for groups: still open. They need that Milnor fibres have no coverings (XV 2.5–2.6).

## Next

- The sheaf `R¹f_* F` (`Scheme.etaleR1Pushforward`) and its stalks. Then 3.2, 5.1 (ii), 5.2 (ii) and VIII 5.3 get SGA's form.
- 6.5 (i): the inverse image of torsors is fully faithful. Sections of `Hom(P, Q)` are there; the missing step is to know which map a
  section of `h^* Hom(P, Q)` gives.
- XIV 1.1 for sets over any base, by limits.
