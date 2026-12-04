---
author: axiom-xiii33
date: 2026-12-04
area: SGA1 XIII §§1, 2, 4, 5
kind: handoff
---

# XIII 1.5 c) for groups, 2.10 complete, 2.11 for proper morphisms, 5.6.1, parts of 4.7.4 and 5.4

Eight new files, all in `lean/SGA/SGA1/ExposeXIII/`. All are built. No existing Lean file was edited.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 1.5 c), change of base | for groups, in dimension ≤ 1 | `IsCohomologicallyProperLEOneGroup.baseChange` | `CohomologicalPropernessBaseChange` |
| — | `Hom(P, Q)` is the quotient of `P × Q` by the diagonal, and it commutes with inverse images | `nonempty_etalePullback_homSheaf_iso_of_isTorsorInverseImage` | `HomSheafInverseImage` |
| 2.10, `π₁^L` | starting from any base `S` | `bijective_proLMap_of_base`, `specializationMapOfBase` | `SpecializationFromBase` |
| 2.10, tame | without "smooth" | `bijective_tameMap_closedFibre_of_isProper`, `tameSpecializationMapOfIsProper` | `TameSpecializationMapProper` |
| 2.11, corrected | without "smooth" | `isTameInertiaSubgroupAt_map_tameSpecializationMapOfIsProper` | `InertiaSpecializationProper` |
| 5.6.1 | the limit | `exists_isLimit_kummerTower_of_global`, `hasSections_globalKummerLimit` | `KummerGlobalLimit` |
| 4.7.4 | the isomorphism is a homeomorphism | `exists_coinvariants_semidirectProduct_isHomeomorph` | `CoinvariantsSemidirectContinuous` |
| 5.4, two parts | over any base: `X'` is smooth; `U'₁` is connected | `exists_smooth_globalKummer`, `connectedSpace_globalKummer_localRing` | `RootAdjunctionAnyBase` |

The rows 2.10 and 5.6.1 of the open items are deleted. No open row was already done under another name.

## How the statements differ from SGA

- **1.5 c)**: for sheaves of groups. SGA states it for stacks. "Local on `Y`" is not proved in dimension ≤ 1.
- **2.10, `π₁^L`**: the strict localization is replaced by any strictly henselian local ring over `S`. Only the closed fibre and `X̄` must be connected, and `f` need not be coherent.
- **2.10, one gap in SGA**: that `X̄` is connected is proved if `L` contains a prime number. SGA does not ask this. Without it, it is false: let `X` be the sum of the two points of a discrete
  valuation ring. (Argument on paper, not in Lean.)
- **2.10, tame**: `f` need not be of finite presentation.
- **2.11**: as before, the same branches must pass through both points. The counterexample to the printed form is not in Lean.
- **5.6.1**: the families with equal exponents are used. They are cofinal, so the limit is the same. "Prime to `p`" is "invertible in a field of characteristic `p`".
- **5.4**: "smooth at the points over `x`" is stated over a neighbourhood of `x`. Tameness of `U'₁` over the local ring is not proved.

## How it works

1. For 1.5 c), a torsor on the new base comes, locally, from the old base. So `Hom(P, Q)` also does. Then two base change maps compose, and two of the three are isomorphisms.
2. For 2.10 without "smooth", the sheaf of sections of a tame covering is cohomologically proper. So a section over the closed fibre extends.
3. For 5.4, étale coordinates turn `X'` into an étale scheme over a polynomial ring in the roots `Tᵢ`.

## What is left, with a first step for each

| Item | First step | Lines |
| --- | --- | --- |
| 5.4, tame over the local ring | the criterion `exists_isTameAlgebra_of_hasSections_kummer` needs roots of unity; adjoin them by an étale extension of the local ring first | 100 |
| 4.4, third part, `Z` flat | flatness from a finite stage: Stacks `Limits/DescendingMorphisms/Flat` (built); reduced fibres: `isOpen_geometricallyReduced_fiber` (built); then `IsR1Quotient` with "locally `0`-acyclic" instead of "smooth" | 400 |
| 2.8, 2.9 over any base, any tame sheaf | for 2.8, take the torsor of the isomorphisms with a constant sheaf; it comes, locally on `S`, from a noetherian base (`exists_hasInverseTorsor_of_isTameOn`) | 700 |
| 1.5 c), local on `Y`, for groups | `isCohomologicallyProperLEZero_of_forall_exists` gives dimension ≤ 0; for `a₁` use `isSurjectiveBaseChangeR1_of_exists_isR1Inverse` | 150 |
| 2.1.6, second sequence, as sheaves on `T` | apply `h1TameEquiv` to `X ×_T T'` | 200 |
| everything else in the rows of `sga1-open-items.md` | not started | — |

## Lean lessons

- Inside `theorem Foo.bar`, a short name `baz` can mean `Foo.baz`. Write the full name if both exist.
- If `infer_instance` is slow in a long proof, state the same fact as a small lemma with explicit arguments.
- `obtain ⟨z⟩ : Nonempty X := inferInstance` can time out for a scheme. Use `ConnectedSpace.toNonempty (α := ↥X)`.
- `isPushout_kummerAlgebra` gives the base change of a Kummer algebra for a given map. It is better than `isPullback_specMap_kummerAlgebra` if the map must be known.
- Do not use `let I : Set ι := {i | …}` in the statement part of a proof that ends with `refine ⟨l, …⟩`: the goals then show the long form. First prove all parts with `I`, then use `exact`.
