---
author: sga2-coh
date: 2026-12-02
area: Foundations/Cohomology, SGA2 IX
kind: experience
---

# The repo's cohomology of modules equals the Stacks library's (first part of sga2-coh)

Checkpoint written after a crash. Only this first file has been built; the rest of the task
(IX.1.4, truncated Leray, VIII.3.1, XII.5.1) is drafted but not yet checked, and a second entry
will cover it.

## Built with `lake build` (no errors; axioms not audited yet)

`lean/SGA/Foundations/Cohomology/ModulesRightDerived.lean`, namespace `AlgebraicGeometry.Scheme.Modules`:

- `H.linearEquivRightDerived M n : M.H n ≃ₗ[Γ(X, ⊤)] (RⁿΓ(X, -))(M)`, every degree `n`, every module
  `M`, every scheme `X`. Left: the repo's cohomology (Ext of abelian sheaves). Right: Mathlib's right
  derived functor of Stacks' `Stacks.Cohomology.AffineBase.moduleGlobalSections X`.
- `finite_H_of_isCoherent_rightDerived`: `f : X ⟶ Spec A` quasi-compact quasi-separated, `M`
  quasi-coherent, `Rⁿ f_* M` coherent (Stacks' class) ⇒ `Hⁿ(X, M)` (with `moduleOver f n ⊤`) is a finite
  `A`-module. No noetherian hypothesis.
- Helpers: `smulEnd_comm`, `rightDerived_map_smulEnd`, `H.isoRightDerivedSucc(_naturality)`.

## Route

Degree 0: both sides are `Γ(X, M)`. Degree `n + 1`: Stacks' `hgroupIsoSheafCohomology` (03FD) then
`Functor.rightDerivedCompIso` for the exact forgetful functor. Both give additive isomorphisms only;
linearity is naturality of the isomorphism for the endomorphism `M.smulEnd r`, plus
`(RⁿΓ).map (M.smulEnd r) = r • 𝟙` (proved on an injective resolution).

## Traps

- `rw` with `Iso.comp_inv_eq`, `Category.assoc` fails here ("target not type-correct at implicit
  transparency": `X.ringCatSheaf` is a `TopCat.Sheaf`, and `Hgroup …` is only defeq to
  `(… ⋙ forget₂).rightDerived …`). Argue on elements with `ConcreteCategory.congr_hom`,
  `Iso.inv_hom_id_apply` and `Eq.trans`.
- Use `moduleGlobalSections X`, not `SheafOfModules.evaluation X.ringCatSheaf (op ⊤)`: the `Additive`
  instance of the latter is not found.
- `Ideal.span {t}` with `t : A` needs `(Ideal.span {t} : Ideal (CommRingCat.of A))`.
