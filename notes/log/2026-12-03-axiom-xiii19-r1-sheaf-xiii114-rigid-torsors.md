---
author: axiom-xiii19
date: 2026-12-03
area: SGA1 XIII §§1, 2, 4
kind: handoff
---

# XIII: the sheaf `R¹f_*F`; 1.14, 1.16, 4.1, 4.2 with the hypotheses of SGA; gluing for 4.3

16 new files. No existing Lean file was edited. No barrel imports the new files yet.
All of them build, and they use only propext, Classical.choice and Quot.sound.

## Proved

1. **The sheaf `R¹f_* F` exists** (`DirectImageR1Sheaf`): `directImageR1`, `isDirectImageR1_directImageR1`. It is unique (`IsDirectImageR1.existsUnique_iso`).
   The set of classes of torsors on a scheme is small (`Scheme.small_H1`, in `Foundations/Etale/TorsorClassSmall`).
2. **1.3.1, the map `a₁`** (`DirectImageR1BaseChange`): it is the only map of sheaves which sends the class of a torsor to the class of its inverse image.
   It is an isomorphism if `F` is cohomologically proper in dimension `≤ 1` (`IsDirectImageR1.isInverseImage_baseChange`).
3. **2.1.2** (`TameR1Comparison`): `R¹_tame i_* F ⟶ R¹i_* F` is injective. Its image: the sections which are locally classes of tame torsors.
4. **SGA 4 XV 1.10** (`Foundations/Etale/StrictLocalizationIntegral`, `LocalAcyclicityIntegral`): an integral change of base does not change the Milnor fibres.
   So the base change of a locally acyclic morphism is locally acyclic (`isLocallyAcyclicFor_of_isPullback`).
5. **1.14 and 1.16** (`SpecializationOverBase`, `SpecializationTorsorsOverBase`, `SpecializationR1OverBase`): `f` is locally acyclic over `S` only.
   `F` is any locally constant sheaf (`a₀`, `a₁` injective), or a locally constant sheaf of ind-`L`-groups (`a₁` bijective; `IndLGroups`).
   `f` need not be quasi-compact.
6. **4.1 and 4.2** (`HomotopySequenceOverBase`): `f` is locally `0`-acyclic over `S` only.
7. **Parts of 4.3** (`RigidTorsor`, `RigidTorsorUnique`, `RigidTorsorTransition`, `RigidTorsorGluing`, `RigidTorsorLocal`). A rigid torsor is a
   `C`-torsor on `X ×_S U` with a trivialization along the section.
   - It has no automorphisms, if `f` is `0`-acyclic (`RigidTorsor.Hom.app_eq`).
   - Rigid torsors on an étale covering of `S₁`, which agree locally on the fibre products over `S₁`, come from a torsor on `X ×_S S₁`
     (`RigidTorsor.exists_gluing`). There is no descent of schemes: the transition functions form a cocycle.
   - Each torsor becomes rigid near each point (`exists_of_torsor`). Two trivializations differ by a locally constant function (`exists_ratio`).

## Differences from SGA

- 1.16, 4.1, 4.2: "constructible" is asked locally for the étale topology. This is weaker than in SGA, so the theorems are stronger.
- 1.14: geometric points have values in algebraically closed fields.
- 4.1, 4.2: `X_s` is connected (SGA needs it to write `π₁(X_s)`). "Quotient of a Galois covering" is stated with `π₁`.

## What is left of 4.3 (500 lines)

(a) `exists_hom_mul`: near a point, a map of torsors `A ⟶ B` is a map from `A.mul z` to `B`. It follows from `exists_ratio` and
`nonempty_hom_mul_of_forall`. My proof timed out; take the étale scheme `N₁ = map b N` as a variable from the start.
(b) Automorphisms of `P` near `n` are sections of `f_*Hom(P, P)` (`homSheafEquiv`); this sheaf is locally constant by 1.16, so their ratios are too.
(c) So near each `s ∈ S` there are finitely many rigid torsors `A_j`, such that each rigid torsor is near each point equal to exactly one `A_j`.
(d) The sheaf `G` associated with pairs (an `A_j`, a map to its base), up to local equality, is locally constant finite: use `ConstantValue`.
It is represented by a finite étale `S₁` (`exists_etaleYoneda_iso`). Apply `exists_gluing` to `S₁`: there is a torsor `P` on `X ×_S S₁`.
(e) The kernel `K` of `π₁(X) → π₁(S)` fixes the points of `X ×_S S₁`, so it acts on the fibre of `P` through `C`. This is the wanted map `K → C`.

## Not started

2.4 2), 2.11, 2.10, 2.12, 1.8 in dimension `≤ 1`, 1.10–1.12, 4.4–4.8.

## No false statement found

## Lean lessons

- `restrictGroup (locConstGroup X C) e` is `locConstGroup X₁ C` by definition. So torsors under a constant group need no change of group.
- To glue objects without automorphisms, define the transition function point by point ("there is a local identification with value `c` at `t`").
  Then existence and uniqueness are separate lemmas, and there is nothing to choose.
- A timeout on the first line of a theorem: change the étale scheme in the statement to a variable with an equation (`obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = …`).
- To check a chain of new files while the build slot is taken, join them in one scratch file and check that.
