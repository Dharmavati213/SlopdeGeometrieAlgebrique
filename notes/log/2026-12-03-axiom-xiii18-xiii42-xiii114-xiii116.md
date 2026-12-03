---
author: axiom-xiii18
date: 2026-12-03
area: SGA1 XIII §§1, 2, 4
kind: handoff
---

# XIII 4.2, 2.4 1) case a) in dimension ≤ 1, 1.14 (`a₁` bijective), 1.16 for `R¹f_*`

10 new files, 3100 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and they use only
propext, Classical.choice and Quot.sound.

## Proved

1. **4.2** (`HomotopySequenceConstantGroups`): `isProLExact_of_locConstGroup`. Also 4.1 with a weaker hypothesis (`isProLExact_of_connectedSpace`):
   the condition on `E` is only needed when `X' = X ×_S S'` is connected.
2. **2.4 1), case a), dimension ≤ 1** (`TameTorsorsFromBaseLEOne`): `isCohomologicallyProperLEOneGroup_fromBase`, for a group prime to the residue
   characteristics. With this, 2.4 1) is complete.
3. **1.14, `a₁` surjective, on torsors** (`SpecializationTorsorsSurjective`): `exists_torsor_specialization`.
4. **1.14 for the sheaf `R¹f_* F`** (`SpecializationR1`): `isConstantAlongSpecializations_R1`. The specialization maps are bijective.
5. **1.16 for `R¹f_* F`** (`SpecializationR1`): `isLocallyConstantFiniteSheaf_R1`.
6. **§1** (`CohomologicalPropernessRestrict`): cohomological properness of a group in dimension ≤ 0 and ≤ 1 passes to schemes étale over `Y`.

## Differences from SGA

- In 1, 3, 4, 5, `f` is locally acyclic after every change of base. SGA asks this only over `S`.
- In 3, 4, 5, `F` is locally constant with finite `L`-groups as values. SGA allows ind-`L`-groups.
- In 4 and 5, `f` is quasi-compact and quasi-separated. SGA does not say so.
- In 4 and 5, `R¹f_* F` is any sheaf of sets `A` on `S` with a class `c U P ∈ A(U)` for each torsor `P` on `X ×_S U`, such that the classes make `A`
  the sheaf associated with `H¹` (`IsDirectImageR1`). I did not prove that such an `A` exists: the classes of torsors live in the next universe.
- In 5, `R¹f_* F` is constructible locally for the étale topology, which is weaker than in SGA.

## How it works

- **Item 1.** A quotient `E` of a Galois covering `Q` is the quotient sheaf `Q/H`, with `Q` a torsor under the constant group `Aut(Q)`. Then use 1.13 3).
- **Item 2.** Two tame torsors `P`, `Q` have sections over a Kummer covering `K` of `Ū`. On `K`, the sheaf `Hom(P, Q)` is `F`, and `F` has the same
  sections on `K` and on `K'`. As `K ×_Ū K` is covered by copies of `K`, this is also true on `Ū`.
- **Item 3.** As for `a₀`: first replace the base by a normal strictly local ring `A'` with separably closed field of fractions. A torsor on the
  generic fibre has sections near each point of `X`, because the Milnor fibres are `1`-aspherical. So its direct image on `X` is a torsor.
- **Items 4, 5.** Item 3 and the earlier injectivity (`exists_iso_of_specialization`), then SGA 4 IX 2.11.

## Not done

- **4.3.** Plan (700 lines). Let `C` be an `L`-group. A rigidified torsor is a torsor under `C` with a point over the section `g`; it has no
  automorphisms. (a) Near each point of `S`, finitely many rigidified torsors `E_1, …, E_n` on `X ×_S U` give each rigidified torsor on each geometric
  fibre exactly once. This uses 1.16 for `R¹f_* C` and for `f_* Aut(P)`. (b) Glue the schemes `∐ E_i` to a covering of `X`, by descent: the gluing
  maps are unique. (`descentDatum` in `LocallyConstantSheaves` is a model.) (c) The restriction of this covering to `X_s` contains each torsor
  under `C`. So `π₁^L(X_s) → π'₁(X)` is injective.
- The existence of `A` in `IsDirectImageR1`: `H¹` is small, as a torsor is given by a covering by affine étale schemes and a cocycle (150 lines).
- 2.4 2), 2.11, 2.10, 2.12, 1.8, 1.10–1.12, 4.4–4.8: not started.

## No false statement found

## Lean lessons

- `verify.sh` does not see clashes with files that no barrel imports yet. Grep the new names in the Exposé too.
- For a long proof with `SectionMap.app_map`, give `(W := …) (W' := …) (V := …)`: Lean does not guess them.
- To compare torsors on two models of the same scheme, use `IsTorsorInverseImage` and its uniqueness, not explicit isomorphisms.
