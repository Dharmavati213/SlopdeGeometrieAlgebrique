---
author: axiom-xiii14
date: 2026-12-03
area: SGA1 XIII §2, Foundations/Etale
kind: handoff
---

# XIII 2.4 1) for sheaves of groups, case b)

15 new files, 3975 lines. No existing Lean file was edited. No barrel imports the new files yet. All of them build, and they use only
propext, Classical.choice and Quot.sound.

Notation: `Y` is the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` is a sheaf of groups on
`U`, locally constant with finite values and tame. `Ū` is `U` over the strict localization of `X` at a point.

## Proved

1. **2.4 1), last assertion, case b)** (`TamePrimeToPProper`): if `F` is prime to the residue characteristics (2.3 b)), then `(F, i)` is
   cohomologically proper in dimension ≤ 1. `S` is arbitrary. As in §1, dimension ≤ 1 is the form without stacks (1.3.1 (ii)).
2. **2.4 1), case b)** (`TameBaseChangeR1`, `TameBaseChangeR1Injective`): `Ψ` is bijective on stalks, for every change of base. Near each
   point, a tame torsor under `F'` is the inverse image of a tame torsor under `F`, and this torsor is unique near the point. SGA says
   that `Ψ` is an isomorphism of sheaves. The sheaf `R¹_tame` and the map `Ψ` are not defined in Lean; only the stalks are.
3. **2.1.2.1 for tame torsors** (`TameSpread`, `SectionsSpread`): a sheaf which is tame on `Ū`, at a point of the divisor, is tame on an
   étale neighbourhood. SGA states this without proof.
4. **2.1.4 for `Hom(P, Q)`** (`TameHomSheaf`): tame if `P` and `Q` are, for locally constant finite groups. SGA: contracted products,
   any group.
5. **Tameness and the condition of 2.3 b) pass** to schemes weakly étale over `X`, and to `Ū` and `Ū'` after a change of base
   (`TameNear`, `TameOnOpen`, `TamePrimeToPLEZero`).

## How it works

- **No comparison of functors** (`SectionMap`). A map of sections along `T' → T` gives maps `A(W) → A'(V)` for every square over
  `T' → T`. Composites and restrictions to étale schemes are then equalities of maps of schemes. So the step that was open (two ways
  to pull a torsor back to `Ū'` agree) is short: choose the group on `Ū'` as the inverse image from `Ū`, and define its map from `F'` by
  the uniqueness of inverse images (`exists_sectionMap_comp_eq`).
- **Surjectivity.** `P'` on `U'` gives a torsor on `Ū'`, which comes from `Ū` (`bijOn_h1Tame`), then from a neighbourhood (`TorsorSpread`).
  The two torsors near the point have the same inverse image on `Ū'`, so they are isomorphic nearby (`TorsorSpreadMap`).
- **Tameness of the result.** It is trivial over a Kummer covering of `Ū` (5.6.1). A covering with a section through every point over
  the limit has one over a neighbourhood (`exists_hasSections_of_strictLocalization`).

## Not done

- **`Ψ` as a map of sheaves.** The map on classes and its composition law are ready (`TorsorClassInverseImage`). Define `R¹_tame` as the
  sheaf associated with `V ↦` classes of tame torsors on `U ×_X V`, and `Ψ` as a `SectionMap`; `IsInverseImage` follows from the two
  theorems. One also needs 2.1.5 for all of `U` (easy: the geometric fibres are the same). About 300 lines.
- **2.4 1) a), 5.7 for constructible groups.** Not started. After 5.7, use Čech data on a Kummer covering `K`: the sections of `F` over
  `K`, `K × K`, `K × K × K` do not change. About 800 lines together.
- **2.4 2), 2.11, 2.10, 2.12, 1.8, 1.10–1.12.** Not started.
- **1.14 in degree 0.** Only planned. Reduce to: `Γ(X ×_S Spec 𝒪^{sh}, F) → Γ(X_t̄, F)` is bijective. Take an integral normal `Y → Spec 𝒪^{sh}`
  with separably closed function field, through the point of `t̄` (Stacks `exists_isIntegralHom_isNormal_isSepClosed_functionField`). The
  hypothesis replaces `Spec 𝒪^{sh}` by `Y`. On `Y` use `IsUniversallyLocallyZeroAcyclic.isIso_etaleBaseChangeMap` for a constant sheaf at
  the generic point. About 450 lines. Then 4.1 needs SGA 4 IX 2.11 and about 300 lines more.

## No false statement found

## Lean lessons

- State lemmas about fields of fractions of stalks for abstract rings. With the stalks of a fibre product written out, they time out.
- `Etale.mk v` for a map `v : W ⟶ X` works better than an object `V` of the étale site: `V.left` is shown as `(𝟭 Scheme).obj V.left`.
- Searching for `IsAffineHom` on `Spec` of a Kummer algebra times out; prove it for any ring map and apply that lemma.
