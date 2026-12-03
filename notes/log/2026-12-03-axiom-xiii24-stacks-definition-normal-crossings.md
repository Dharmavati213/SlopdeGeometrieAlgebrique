---
author: axiom-xiii24
date: 2026-12-03
area: SGA1 XIII §§1–4
kind: handoff
---

# XIII: stacks (1.1, 1.6, 1.12), 4.4 third part, 4.6 in characteristic 0, parts of 2.6, 2.7, 2.9, 3.2 2)

New files only, in `lean/SGA/SGA1/ExposeXIII/`. No existing Lean file was edited.

## What is proved

- **Stacks in groupoids** (`BigStack`, `BigStackExactDiagrams`): the definition 1.1 of cohomological properness in dimension ≤ -1, ≤ 0, ≤ 1;
  1.6 in dimension ≤ 1; 1.10.4 for direct images; 1.12 1) and 2).
- **4.4, third part** (`normalCrossingsHomotopyExactSequence`), over a locally noetherian base. On the way: the complement of a divisor
  with normal crossings has connected geometric fibres (`geometricallyConnected_of_isNormalCrossingsSupport`), and is `0`-acyclic over `S`.
- **3.2 2) in characteristic 0**, for constant sheaves of finite groups on a connected scheme (`isCohomologicallyProperLEOneGroup_of_charZero`).
- **4.6 in characteristic 0**, for any connected `Y` (`bijective_map_prod_of_connectedSpace`). Every covering `E` of `X × Y` comes from a
  covering `A` of `X`, étale locally on `Y`. The maps from `A × Y` to `E` form a sheaf on `Y`, locally constant with finite values.
  It is a covering of `Y`. Over one connected component of this covering, the universal map is an isomorphism.
- **2.6, 2.7 1), 2.9** for sheaves of groups that are prime to the residue characteristics, in dimension ≤ 1 (`TamePrimeToPCorollaries`).
- **2.10**: two cases where the hypothesis holds (`NormalCrossingsSpecialization`).

## How a stack is written here

SGA extends a stack `F` on the étale site of `X` to a stack `𝓕` on all `X`-schemes (end of XIII 0). We start from `𝓕`.

- `p : 𝓕 ⥤ Over X` is fibred in groupoids (the definition of Stacks, `Functor.IsFiberedInGroupoids`).
- "`𝓕` comes from the étale site" has three parts: `IsFaithfulUnder`, `IsFullUnder`, `IsEssSurjUnder`. They only speak of arrows of `𝓕`.
  Example: every object over an étale `X'`-scheme has, locally, an arrow to an object over an étale `X`-scheme.
- The direct image `f_* 𝓕` is `Pushforward f p`. An object over `V` is an object of `𝓕` whose base is `X ×_Y V`.
- `(𝓕, f)` is cohomologically proper in dimension ≤ 1 if `f_* 𝓕` has the three parts, for the base changes of `S`.
  No inverse image of stacks is needed.

Each check of these files takes four seconds.

## How the statements differ from SGA

- Stacks: groupoids only (in SGA a stack can have arrows that are not isomorphisms). In 1.12 the diagram of the extensions is exact.
  In 1.12 2), SGA prints the first hypothesis for `Φ` instead of `Φ₁`.
- 4.4: `S` is locally noetherian.
- 2.7 1), 2.9: the group is prime to the residue characteristics; in 2.9 only the cohomological properness is proved.

## What is left, with a first step for each

- **A stack on the étale site has an extension** (300 lines). Stacks has the pullback of a stack along a morphism of sites
  (`Comma.pullbackStack`, `Functor.exists_isStackification`, and the universal property in `PullbackStackUniversalArrow`, which is not built;
  I asked for it). Use it for the inclusion `X.Etale ⥤ Over X`. The three conditions follow from the two clauses of Stacks 02ZN.
- **1.4 for stacks, dimension ≤ 0** (330 lines). The arrows from `x` to `y` form a sheaf of sets on the base of `x`.
  Use `IsInverseImageMap.pushforward` and proper base change for sets.
- **1.4 for stacks, dimension ≤ 1** (1200 lines). Steps, for an object `t` over `X' = X ×_Y Y'`:
  1. The sheaf of classes of objects is a sheaf of sets. Proper base change gives a covering `W` of `X` (near the fibre) and objects `x` on `W`,
     locally isomorphic to each other and to `t`.
  2. Take `u : Λ ⟶ X` as in xiii21 (étale coverings of `Λ` split), with a map `Λ ⟶ W`. Put `λ = x|Λ` and `K = u_* Aut(λ)`.
     The group `K` is ind-finite. The maps from `λ` to an object `z` form a torsor under `K`.
  3. These torsors give a torsor for `t` under the inverse image of `K`. It must be built by gluing. Use 1.4 for `K`.
  4. The objects `z` with a map of torsors form a sheaf of sets (they have no automorphisms). Use 1.4 for sets.
- **1.8 for stacks** (100 lines): 1.6 and 1.4.
- **4.5.2** (300 lines): say that `R¹f_* G` is the locally constant sheaf given by the `π₁(S)`-set `Hom(π₁(X_s), G)` modulo inner automorphisms.
- **3.2 2) in characteristic 0, ind-finite groups** (250 lines): `FiniteEtaleSpecializes` for a disjoint union, then copy `IndFiniteGroupProper`.
- **Not started**: 4.7.4, 4.8 (geometry), 2.12 in characteristic 0, 2.11, 2.10 for tame `π₁`, 2.4 2) case a) for sets.

## Lean lessons

- A proof about points of `FEt.fiber` ran for minutes and used 10 GB. Lean was unfolding the concrete fibre functor.
  Cure: `pointOfIso_toEquiv_symm`, which is stated for any fibre functor. The same proof then takes seconds.
- If a check is too slow, split the file, and check one lemma at a time. Take the objects `P`, `Q` as variables with cartesian squares.
- A command of mine was refused (a check of a part of the file, with `sleep` and `timeout` in it). Splitting the file was the safer route.
- With structures whose fields are called `base` and `hom`, write `(A := …) (B := …)` in every projection. Otherwise Lean guesses the wrong object.
- Categories over a base: keep an isomorphism `F ⋙ q ≅ p`, not an equality. Then no `eqToHom` appears.
