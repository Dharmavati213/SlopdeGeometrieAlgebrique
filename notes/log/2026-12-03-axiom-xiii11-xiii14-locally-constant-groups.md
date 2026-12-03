---
author: axiom-xiii11
date: 2026-12-03
area: SGA1 XIII §1, Foundations/Etale
kind: handoff
---

# XIII 1.4 in dimension ≤ 1 for locally constant finite groups; part of 1.13 2) and of 1.9

14 new files, 3956 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and
they use only propext, Classical.choice and Quot.sound.

## Proved

1. **1.4, dimension ≤ 1** (`ConstantGroupProper`, `LocallyConstantGroupProper`). `f` is proper, the base is arbitrary, and
   `F` is a sheaf of groups that is, étale locally on `X`, constant with a fixed finite value `Γ`. Then `F` is
   cohomologically proper in dimension ≤ 1. SGA says this for every sheaf of ind-finite groups.
2. **1.13 2), surjectivity of `a₁`** (`CohomologicalPropernessLEOneQuotient`). If `F ⊂ G`, `a₁` is surjective for `G`, and the
   quotients `Q/F` are cohomologically proper in dimension ≤ 0, then `a₁` is surjective for `F`. For proper `f` the condition
   on `Q/F` always holds.
3. **1.9, dimension ≤ 1, one direction** (`CohomologicalPropernessLEOneIntegral`). For `f` integral: if `(F, gf)` is
   cohomologically proper in dimension ≤ 1, so is `(f_* F, g)`.
4. **Finite étale coverings** (`FiniteEtaleSpecialization`). Let `f` be proper, or integral followed by proper. Then
   `X ×_Y Spec O^sh_Y` and `X' ×_{Y'} Spec O^sh_{Y'}` have the same finite étale coverings.

## How it works

- **No functors.** An inverse image is described by maps `A(W) → A'(W ×_T T')` with two properties: sections of `A'` come
  locally from `A`, and sections of `A` that become equal in `A'` were already equal nearby (`IsInverseImageMap`). This avoids
  comparing inverse images along composite maps. All later proofs use it.
- **Quotient.** `Q/F` is any sheaf with a map from `Q` whose fibres are the `F`-orbits (`Torsor.IsQuotient`). A section of
  `Q/F` is the same as an `F`-torsor inside `Q`.
- **Constant group `C`.** A torsor is a finite étale scheme with a simply transitive action of `C`. Over `O^sh` of `Y'` it
  comes from `O^sh` of `Y`. The Stacks library (`exists_torsor_model`) moves it to an étale neighbourhood in `Y`. Then a map
  over the limit spreads out.
- **Locally constant group.** The maps `Γ → F` that make `F` constant form a locally constant finite sheaf. So they are
  represented by a finite étale `Z → X`, and `F` is constant on `Z`. Use `F ⊂ p_*(F|Z)`, 1.9 and 1.13 2).

## Not done

- 1.4 for ind-finite groups. The plan: (a) on a noetherian `X`, a finitely generated subgroup `F₀ ⊂ F` embeds in `p_* C`, with
  `p` integral (normalization of the closures of finitely many points in a separable closure; Stacks has
  `exists_isIntegralHom_isNormal_isSepClosed_functionField`) and `C` finite. `finiteEtaleSpecializes_of_isIntegralHom_of_isProper`
  and `isSurjectiveBaseChangeR1_of_constantGroup` then give `a₁` for `C`. (b) A torsor under `F` comes from some `F₀`. About
  600–800 lines.
- 1.13 2) in dimension ≤ 0, 1.13 3), 1.14. 1.8 in dimension ≤ 1. The converse in 1.9.
- 2.4 1) (stalks of `R¹_tame i_*`), 4.1–4.3, 5.6 (`lim μ_n ≅ ∏ ℤ_ℓ`): not started.

## No false statement found

## Lean lessons

- Give every instance a name: two unnamed instances in different files can get the same name.
- `rw` fails ("motive is not type correct") when a term has a type that depends on another, such as
  `(y ≫ g).AffineEtaleNbhd`. Put the rest of the proof in a lemma where these terms are variables.
- `lemma Foo.bar` opens the namespace `Foo` inside the statement: `Etale.x` makes `pullback` mean `Etale.pullback`.
