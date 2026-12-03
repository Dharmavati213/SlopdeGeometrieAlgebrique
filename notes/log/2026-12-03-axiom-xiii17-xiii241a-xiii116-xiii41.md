---
author: axiom-xiii17
date: 2026-12-03
area: SGA1 XIII §§1, 2, 4
kind: handoff
---

# XIII 2.4 1) case a), 1.14 (`a₁` injective), 1.16 for sets, 4.1

13 new files, 2843 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and they use only
propext, Classical.choice and Quot.sound.

## Proved

1. **2.4 1), case a), for groups** (`TameBaseChangeGroupsIso`): `isInverseImage_tameR1BaseChange_fromBase`. `Ψ` is an isomorphism of sheaves, for
   every change of base. `F` comes from a constructible group on `S`, locally for the étale topology on `X` and on `S`, as in SGA.
2. **2.1.2.1, case a)** (`TameTorsorsNbhdFromBase`): `exists_isTameOn_nbhd_fromBase`. A torsor which is tame at a point is tame near it.
3. **SGA 4 IX 2.11** (`LocalValues`, `ConstantAlongSpecializations`): constructible + bijective specialization maps ⇒ locally constant finite.
4. **1.16 for sheaves of sets** (`SpecializationConstructible`): `isLocallyConstantFiniteSheaf_pushforward`.
5. **1.14, `a₁` injective** (`SpecializationTorsors`): `exists_iso_of_specialization`. `F` has finite values (SGA: any locally constant `F`).
6. **4.1** (`HomotopySequenceExact`): `isProLExact_of_isCohomologicallyProper`, with `IsZeroAcyclic` (`F ≅ f_* f^* F`).

In 4, 5 and 6, `f` is locally 0-acyclic after every change of base (SGA: locally 0-acyclic). In 6, "quotient of a Galois covering with an
`L`-group" is stated with open subgroups of `π₁` (`IsLGaloisQuotient`), and `X_s` is assumed connected.

## How it works

- **Item 1.** The group lives on an étale `S₁ ⟶ S`. Work relative to `S₁`; only the last step, tameness near a point, is relative to `S`. So tame
  over `S` gives tame over `S₁` (easy); the converse is never needed.
- **Item 3.** Sections over the strict localization come from an étale neighbourhood `V`. A point of `V` is good if they give each germ there exactly
  once. On a stratum the good points are open and closed. The bad points miss the strict localization, so they vanish in a smaller `V`.
- **Item 6.** A section `σ` of `E` over `X_s` gives a covering `T` of `S` and a map `X ×_S T ⟶ E` through `σ`. The kernel of `π₁(X) → π₁(S)` acts
  trivially on the fibre of `X ×_S T`, so it fixes the point of `E`.

## Not done

- 2.4 1), dimension ≤ 1 in case a): `Hom(P, Q)` for tame `P`, `Q` (compare its sections on a Kummer covering). About 250 lines.
- 4.2: write an `IsLGaloisQuotient` as `Q/G`, with `Q` a torsor under a constant group, and use `isCohomologicallyProperLEZero_of_isQuotient`. 300 lines.
- 2.4 2), 2.11, 2.10, 2.12, 1.8, 1.10–1.12, 4.3–4.8: not started.

## No false statement found

## Lean lessons

- A timeout on the first line of a proof: look for an `obtain` or `let` whose type Lean must guess, and write the type (`(m := s) (W := W) (V := top)`).
- For a map given in two ways (`(overCovering φ).hom` and `φ.left`), state the lemma for the map itself.
- Before naming a helper, grep the Exposé: `unitSectionMap` already existed.
