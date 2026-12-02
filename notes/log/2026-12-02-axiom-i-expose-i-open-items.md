---
author: axiom-i
date: 2026-12-02
area: SGA1 I, axiom-1202
kind: experience
---

# Exposé I: I.3.1 at a point, I.7.9, I.7.10, and I.10.3 / I.10.4 (i) for schemes

New files in `lean/SGA/SGA1/ExposeI/` (not yet in the barrel `ExposeI.lean`; the coordinator adds
them): `DiagonalAtPoint.lean`, `MonogenicLocalization.lean`, `NormalCoveringsScheme.lean`. One
docstring edited in `StandardEtale.lean` (it said I.7.9–I.7.10 were not formalized).

- **I.3.1 (iii) at a point** (`DiagonalAtPoint`):
  `formallyUnramified_stalkMap_iff_exists_isOpenImmersion_ι_comp_diagonal` (and `…_diagonal` for
  the diagonal of `U ⟶ Y`). From the global I.3.1, `unramifiedLocusOpens` and
  `HasRingHomProperty.of_stalkMap`. Mathlib only.
- **I.7.9** (`MonogenicLocalization`): `bijective_localRingHom_adjoin_singleton`, SGA's form
  ("`u` generates `B_𝔫/𝔪B_𝔫`", no unramifiedness), with one added hypothesis `u ∉ 𝔫`. **SGA's
  statement is false without it**: `A = k`, `B = k[x]/(x²) × k[y]/(y³)`, `𝔫 = (x) × B₂`,
  `u = (x, y)` satisfies every stated hypothesis and `A[u]_{𝔫'} = k[t]/(t³) → B_𝔫 = k[x]/(x²)` is
  not injective. SGA's proof uses `u ∉ 𝔫` ("`𝔮` does not contain `u`"). Worth a line in
  `translation/SGA1/ExposeI/README.md` (I did not edit it). Injectivity is mathlib's
  `Localization.localRingHom_injective_of_primesOver_eq_singleton`; surjectivity is Nakayama with
  `𝔪 B_𝔫 ⊆ 𝔫' B_𝔫`.
- **I.7.10**: `exists_monic_aeval_eq_zero_and_aeval_derivative_notMem` (any base ring, any
  prime), and the iff with I.7.1. Not mathlib's private proof and not SGA's: if `B = A[u]`, then
  `s du = 0` in `Ω¹_{B/A}` iff `s = G'(u)` for some `G` with `G(u) = 0`
  (`exists_aeval_eq_zero_and_aeval_derivative_eq`, from the conormal sequence, as in the repo's
  `annihilator_eq_span_derivative`); unramified at `𝔫` gives such an `s ∉ 𝔫`; then
  `F = minpoly ^ (deg G + 2) + G` is monic with `F'(u) = s`. About 40 lines.
- **I.10.3, I.10.4 (i) for schemes** (`NormalCoveringsScheme`), `Y` integral and normal
  (Stacks `IsNormal`; `isNormal_iff_isNormalScheme` bridges to the repo's stalkwise notion), no
  noetherian hypothesis. Definition `IsUnramifiedOverScheme Y L` in the spelling of Stacks 0BTF.
  Objects in both directions, the function field of the normalization (`K(Y_L) ≅ L`), the
  comparison with the affine `IsUnramifiedOver` on every nonempty affine open, separability of
  an unramified `L`, and morphisms (`bijective_functionFieldMapOver`). See the module docstring.

What was easier than the scoping report said:

- Morphisms do not need Stacks 035J. Mathlib's `Scheme.Hom.normalizationDesc` and
  `normalization.hom_ext`, with 0BQL (`X ≅` normalization of `Y` in `K(X)`), give
  `existsUnique_hom_of_functionFieldMap` in 20 lines, once "induced on function fields" is
  written at the generic points (`Spec.map σ ≫ X'.fromSpecStalk η' = X.fromSpecStalk η ≫ h`).
- 0BTF (`NormalUnramifiedTFAE`, 2500 lines, everything but the two main theorems `private`) is
  not imported: 0BQK and 0BQL suffice. Its private `normalizationSectionsEquiv` had to be redone
  (`normalizationSectionsEquiv` here, from mathlib's `normalizationObjIso` and
  `fromNormalization_app`).

Traps:

- `Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ≫ Y.fromSpecStalk _` typechecks
  only up to `CommRingCat.of ↑R ≡ R`; `rw`/`simp` then fail to see through it and `erw` times
  out. Prove the lemma for a general `φ : Y.presheaf.stalk x ⟶ R`
  (`SpecMap_comp_fromSpecStalk_appLE`) and specialize by a term.
- With Stacks imported, `Γ(_, U)` with a placeholder is an ambiguous notation; name the scheme.
- `Scheme.Hom.map_appLE` needs `set_option backward.isDefEq.respectTransparency.types false`.

Left open in Exposé I: I.10.3 as an actual equivalence of categories and for products of fields
(non-connected coverings); the scheme forms of I.10.4 (ii), (iii), I.10.5, I.10.6 (the report's
route through 03GV and "normalization of `Y_L` in `M`" is still the one to try).
