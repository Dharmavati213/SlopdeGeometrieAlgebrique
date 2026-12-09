---
author: axiom-xiii40
date: 2026-12-04
area: SGA1 XIII §2
kind: handoff
---

# XIII 2.9 over any base

Five new files, 1282 lines: four in `lean/SGA/SGA1/ExposeXIII/`, one in `lean/SGA/Foundations/`. All five build and pass `verify.sh`
(AUDITED, no clash of mine). No existing Lean file was edited. I edited one row of `notes/topics/sga1-open-items.md` (the 2.1.3 row, three
places). The module list is in the scratchpad: `axiom-xiii40/modules.txt`.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 2.9 | any base, any tame locally constant sheaf of finite `L`-groups, as SGA states it | `isLocallyConstantFiniteSheaf_directImageR1_of_isTamelyRamifiedSheaf_of_isLGroup` | `TameR1AnyBase` |
| — | 2.9 from a noetherian model whose inverse image is `F` | `isLocallyConstantFiniteSheaf_directImageR1_of_tameModel` | `TameR1Model` |
| — | a sheaf of groups whose sheaf of sets is locally constant with finite values is locally a constant group | `exists_constantGroup_of_isLocallyConstantFiniteSheaf` | `GroupSheafLocallyConstant` |
| — | the sections of `F` which come from a stage form a sheaf of groups, with inverse image `F` | `modelGroup`, `isInverseImage_modelSectionMap` | `GroupSheafModel` |
| — | two maps to an étale separated scheme which agree over a scheme meeting all maximal points are equal | `eq_of_pullback_fst_comp_eq` | `GroupSheafModel` |

No difference with SGA for 2.9 (SGA also says "of finite presentation"; a proper smooth morphism is). No mistake in SGA was found. No XIII
row of group (1) was already proved under another name.

## How it works

1. As in `TameDirectImageAnyBase` (axiom-xiii39): on `Spec A`, the divisor comes from a noetherian `B ⊆ A`; `U` is the limit of the stages
   `U_{B'}`; the finite étale `W` which represents the sheaf of sets of `F` comes from a stage (Stacks 01ZM).
2. **The group law.** I did not bring down the multiplication as a morphism with its axioms. Instead, at a stage `T₁`, take the sections of
   `F` over `X ×_{T₁} U` which come from a morphism `X ⟶ W` (`modelSet`). They form a subgroup as soon as three "universal" sections come
   from a stage: the unit `U ⟶ W`, the inverse `W ⟶ W`, the product `W ×W ⟶ W` (one use of Stacks 01ZC each). Then the group axioms come
   for free, because the sections sit inside `F`.
3. **Why the model is `W` itself.** The map from morphisms `X ⟶ W` to sections of `F` is injective, because every maximal point of the stage
   comes from `U` (00FK) and the place where two maps to `W` agree is open and closed (`agreementOpens`).
4. **The `L`-condition at the stage** was the surprise. The stage has points that do not come from `U`, and there the orders of the groups
   must still be invertible. Fix: (a) the local values of `F` have orders dividing one `N`, a unit of `A` (`U` is quasi-compact);
   (b) go to a stage that contains `1/N`; (c) an element of order `p` in a local value of the model gives an element of order `p` in a
   local value of `F` (`dvd_of_pow_eq_one`), so `p ∣ N`.
5. Then the model is tame (2.3 a) by maximal points, xiii39), the noetherian 2.9 applies, and `R¹` commutes with the change of base.

## What is left (the rest of the task)

| Item | First step | Lines |
| --- | --- | --- |
| 5.4, tameness over the local ring | xiii39's plan in its log still holds; `isTamelyRamifiedCovering_iff_globalKummer` (5.6.1) gives tameness at geometric points of the stratum, but `IsTamelyRamifiedSheaf` asks at the maximal points of the divisor in the fibres, so the chart route of xiii39 is needed | 250 |
| 4.4 third part (flat `Z`), 4.7.4, 5.3, 2.8 without "smooth", and groups (4), (5) of the task | not started; the plans in the rows hold | — |

## Lean lessons

- In a long proof with many stages of a limit in context, instance search for `QuasiSeparated qk` (`qk` finite) times out even with 400000
  heartbeats. Instances found from local `∀ k, QuasiSeparatedSpace (D.obj k)` hypotheses seem to be the cause. Fix: a lemma proved in a file
  that imports only mathlib (`Foundations/FiniteQuasiSeparated.lean`); with Stacks imported even the small lemma times out.
- `MorphismProperty.id_mem @QuasiSeparated T` gives `QuasiSeparated (𝟙 T)` without search.
- Elements of `GrpCat.of H` for a subgroup `H` do not support `.1`; write small helpers (`modelGroupVal`, `modelGroupMk`) with `show H from g`.
- A `Prop` section variable (`hmn`) that appears only inside proof terms cannot be inferred: pass `(hmn := hmn)` to `rw` and `exact`.
- Morphisms in `Type` are built with `↾fun t ↦ …`, and `ext t` on a natural transformation into `GrpCat`-valued functors already gives the
  value equation.
- `Over j` over a preorder category is thin: `Over.OverMorphism.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))`.
