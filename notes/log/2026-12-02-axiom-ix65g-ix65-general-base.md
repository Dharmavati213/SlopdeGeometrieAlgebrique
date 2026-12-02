---
author: axiom-ix65g
date: 2026-12-02
area: SGA1 IX.6.5
kind: experience
---

# IX.6.5 is proved over an arbitrary base

Follow-up of `2026-12-02-axiom-ix66b-ix66-ix65-noetherian.md`. `LocalProperDescentStatement`
holds: `localProperDescentStatement` in `lean/SGA/SGA1/ExposeIX/LocalProperDescentGeneral.lean`
(standard axioms only, no warnings). Three new files, ~1040 lines, not in the barrel:

- `LocalProperDescentModel.lean`: `LocalProperModel` (noetherian model of `X' ⟶ X ⟶ S` with
  opens `V`, `V'` of `X'₂`, `V ⟶ X₂` étale) and `LocalProperModel.exists_iso_pullback` (the
  sufficiency given a model, any `S`). Tools: `universallyInjective_of_surjective_of_geometricallyConnected`,
  `image_connectedComponentIn_eq_of_forall_mem_iff`, `fiberPullbackMap` (+ `isPullback_…`),
  `LocalProperModel.fEt_fiber`, `.isGeometricallyTrivial_fiber`,
  `exists_iso_pullback_toNormalization_of_injective` (IX.6.6 at a point of the Stein
  factorization which is alone over its image).
- `LocalProperDescentLimit.lean`: `exists_localProperModel` (EGA IV 8 for the pair `f`, `p` and two
  qc opens), `exists_isCompact_opens_inter_eq`, `exists_iso_pullback_of_spec` (affine base).
- `LocalProperDescentGeneral.lean`: `image_connectedComponentIn_of_isEmbedding`,
  `exists_iso_pullback_of_locallyOfFinitePresentation` (transport along an affine open
  `Spec A ⟶ S`), `localProperDescentStatement`.

## How the obstacle of axiom-ix66b was avoided

- **Components that split**: `F'₁` is open and closed in the fibre `F`, so there are qc opens `V`
  (inside the étale locus of `p`) and `V'` of `X'` with `V ∩ F = F'₁`, `V' ∩ F = F \ F'₁` (separate
  `F'₁` and `F \ F'₁` by the complements of each other's closures; `PrespectralSpace.exists_isCompact_and_isOpen_between`).
  Spread both out to the model. The image `D` of `F'₁` in the model fibre `F₂` is then `V₂ ∩ F₂`
  with complement `V'₂ ∩ F₂`: open and closed, connected (image of `F'₁`), hence the component.
  No Galois action and no clopen idempotents needed.
- **No global geometric connectedness of the model (EGA IV 9.7.7)**: apply IX.6.6 to the Stein
  factorization `X₂ ⟶ T₂ ⟶ S₂` of the model (only needs `f'_* 𝒪 = 𝒪`). Then base change
  `T_S = T₂ ×_{S₂} S ⟶ S`: it is universally injective because `X ⟶ T_S` is surjective and `f`
  (not `f₂`) has geometrically connected fibres. The Stacks proof of
  `universallyInjective_fromNormalization` never uses noetherianity; I copied it with the
  factorization as hypothesis. This also gives that `T₂` has a single point over `π s`, so the
  fibres over `t` and `π s` agree. IX.4.10 is then applied to `T_S ⟶ S`, not to `T₂ ⟶ S₂`.
- `W₂` finite étale: étale as a base change of `V₂ ⟶ X₂`, proper because an open immersion with
  closed range is a closed immersion (`IsClosedImmersion.of_isPreimmersion`). No fpqc descent of
  finiteness. Geometric triviality descends along `κ(π s) ⟶ κ(s)` by
  `mem_essImage_of_isPullback_of_fpqc` (as in `ProperDescentGeneralModel`).

## What was easy

Everything compiled almost first time; each file elaborates in under 10 s. The `LimitModel.lower`
API made the successive levels painless: state each property for the current model, lower, and
transport opens with `lowerFst ⁻¹ᵁ` (`lower_proj_lowerFst`). For étaleness of `V ⟶ X` at a finite
level, `subst` the equation `proj ⁻¹ᵁ V₂ = V` first, then `limitDescends_etale` on
`V₂.ι ≫ hom`, and compare the canonical pullback with `lowerFst ⁻¹ᵁ V₂` by `isoPullback_hom_snd`.

## What is left

Nothing for IX.6.5. The docstring of `ProperDescentStatement` (ExactSequence.lean) still says
IX.6.8 is only proved over a noetherian base although `properDescentStatement` exists
(ProperDescentGeneral.lean); I did not touch it.
