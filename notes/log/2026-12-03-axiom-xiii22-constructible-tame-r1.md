---
author: axiom-xiii22
date: 2026-12-03
area: SGA1 XIII §2, §4
kind: handoff
---

# XIII 2.4 2) (most of it), 2.10 for `π₁^L`, 4.5.3 (change of base)

20 new files in `lean/SGA/SGA1/ExposeXIII/`. All are built and pass `verify.sh`.

## What is proved

- **2.4 2), case b)**, over any base. `i_* F` is constructible for sheaves of sets
  (`isEtaleLocallyConstructible_pushforward_of_isTamelyRamifiedSheaf`).
  `R¹_tame i_* F` is constructible for sheaves of groups
  (`isEtaleLocallyConstructible_tameR1Sheaf`).
- **2.4 2), case a)**, sheaves of sets only (`isEtaleLocallyConstructible_pushforward_fromBase`).
- **2.10**, the case of `π₁^L`. The map `π₁^L(X_s) → π₁^L(X)` is an isomorphism
  (`bijective_proLMap_of_isStrictlyHenselian`). The specialization map is `specializationMap`.
  Another path changes it by an inner automorphism (`exists_specializationMap_eq_conj`).
- **4.5.3**, the change of base (`exists_actions_of_square`).

## How the statements differ from SGA

- "Constructible" in 2.4 2) means: after an étale covering of `X`, there is a finite partition
  into constructible parts.
- 2.4 2) case a): SGA asks that `F` is constructible. Here the sheaves on the base are constructible.
- 2.10: cohomological properness is assumed over the strictly henselian ring, not over `S`.
  That a path exists is not proved.
- 4.5.3: finite étale group schemes are written as finite groups with an action of `π₁(S)`.
  The exact sequences of 4.3 are hypotheses. The claim about the fibre at another point is not done.

## A mistake in SGA

In the proof of 2.4 2), SGA says that the fibre of `R¹_tame i_* F` is `H¹(K, C)`.
The exercise it quotes gives `H¹(K, C^N)`, where `N` is the part of the tame group at the primes
that do not divide the order of `C`. The two can differ.

Example (on paper only, not in Lean): `X` is the affine line over `ℂ`, `D = {0}`, and `F` is `ℤ/7`
twisted by the sign of the double covering. The fibre is `0`, but SGA's formula gives `ℤ/7`.
The theorem itself is still true.

## What was hard

- 2.4 2): near a point, use one Kummer covering for the whole stratum. Its level is the product of
  the integers `d ≤ N` that are invertible there. Over it, `F` becomes trivial. Then `R¹_tame` is
  described by finite data, and finite data spread to a neighbourhood.
- 2.4 2) case a): `i_* i^* p^* G ≅ p^* G`. The stalk criterion for base change works for any
  commuting square, so use the square with two identity maps.
- 2.10: a proof about `FundamentalGroup` can time out. Prove the group part for abstract groups.

## What is left, with a first step for each

- **2.4 2) case a), groups** (about 400 lines). Cut the base into parts `Z_j` where `G` is locally
  constant. On `X × Z_j`, use `isInverseImage_tameR1BaseChange_fromBase`, then
  `isLocallyConstantFiniteSheaf_tameR1Sheaf_of_stratum`. Two lemmas are missing: a locally constant
  sheaf from the base is tame, and a sheaf that is constructible on each part of a partition is constructible.
- **2.4 2) case a), sets, with only `F` constructible**. It needs étale sections of smooth maps.
  They are proved in SGA 3 (`ExposeXI/HomSchemeBase`), which SGA 1 may not import. Move them to Foundations.
- **2.10 for tame `π₁`**: needs 2.8 (tame coverings over a strictly local base).
- **Not started**: 2.11, 2.12 in characteristic 0, 4.4 (first part), 4.5.2, 4.6, 4.7.4, the geometric
  part of 4.8, and 1.4, 1.8, 1.10–1.12 for stacks.
