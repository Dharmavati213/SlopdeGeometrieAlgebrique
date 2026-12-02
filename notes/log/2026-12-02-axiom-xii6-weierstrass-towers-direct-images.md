---
author: axiom-xii6
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic
kind: experience
---

# Exact direct images along finite maps, Weierstrass towers, uniqueness over `X^an`

Goal was XII.4.6 (ramified) / XII.4.5 for H-projective `X`, continuing axiom-xii5. Neither is
proved. I did step 1 of the xii5 plan completely, a piece of step 3 (uniqueness), and the
coordinate bookkeeping that step 2 needs. Everything builds (`lake build`), no sorry, axioms
`propext`/`Classical.choice`/`Quot.sound`. Barrels and `docs/` untouched.

## Proved

- `Foundations/Analytic/ModulesPushforwardFinite.lean`:
  - `TopCat.Presheaf.bijective_stalkPushforwardToPiAb` / `stalkPushforwardPiAddEquiv`: the stalk
    formula `(p_* F)_x ≅ ∏_{p(y)=x} F_y` for sheaves of abelian groups (copy of xii5's ring
    version), so it applies to modules;
  - `LocallyRingedSpace.Modules.preservesEpimorphisms_pushforward`, `preservesHomology_pushforward`,
    `exact_map_pushforward`: `f_*` is exact on `𝒪`-modules for `f` closed with finite fibres from
    a Hausdorff space (stalkwise via naturality `stalkPushforwardToPiAb_stalkMap_pushforward`,
    then mathlib's `Functor.preservesHomology_of_preservesEpis_and_kernels`);
  - `pushforwardCompIso` (`Iso.refl`), instance `additive_pushforward`, `pushforwardFreeIso`
    (`f_*(𝒪ᴵ) ≅ ∐ f_* 𝒪`).
- `Foundations/Analytic/WeierstrassTower.lean`: `LocallyRingedSpace.HasFreeDirectImage f I`
  (`f_* 𝒪 ≅ 𝒪ᴵ`), `.comp` (index `I × J`), `.isFinitePresentation`,
  `hasFreeDirectImage_weierstrassProjection`, `IsFiniteMap.comp`, `isFiniteMap_`/
  `isProperMap_`/`finite_weierstrassSubspaceProjection(_fiber)`, and
  `isFinitePresentation_pushforward_weierstrassSubspace`: for `p : Z(D) → X` closed, finite
  fibres, free direct image (e.g. a Weierstrass tower) and `Y = Z(ω, e)` over `Z(D)`, the direct
  image of `𝒪_Y` along `Y → Z(D) → X` is finitely presented (= `p_*` of xii5's cokernel
  presentation). Towers are handled by iterating `.comp`; no tower type.
- `Foundations/Analytic/FiniteMapHomExt.lean`: `LocallyRingedSpace.hom_ext_of_pushforward`: for
  `q₂ : Y₂ → X` closed with finite fibres, `Y₂` Hausdorff, two morphisms `Y₁ → Y₂` over `X` that
  induce the same `q₂_* 𝒪 → q₁_* 𝒪` (germ form) are equal. Points are separated by an
  idempotent section from the stalk formula (`1 ≠ 0` in `𝒪_{Y₁,y}`), stalk maps agree because
  every germ at a fibre point comes from `q₂_* 𝒪`.
- `SGA1/ExposeXII/FiniteAnalyticHomExt.lean`: `AnalyticGluing.eq_of_pushforward_analyticMap`, the
  same for `Y → X''^an` over `X^an`, `f''` finite.
- `Foundations/Analytic/LocalModelCoordinates.lean`: `AnalyticMap.ext_toFun`, `comp_eq_id`,
  `ofEquations`, `ofIdealLE`, `isoOfInverse`, `isoOfIdealEq` (same zero set, same ideals ⇒ iso),
  `reindex`/`reindexIso` (`Z(D) ⊆ 𝕜^σ` ≅ its copy in `𝕜^τ` along `σ ≃ τ`).
- Edited: docstring of `Foundations/Analytic/FiniteMapStatements.lean` (new proved case).

## Traps

- `T2Space X` for `X : LocallyRingedSpace` must be written `[T2Space X.toPresheafedSpace]`; for
  `analyticSpace X''` supply it by `have : T2Space (analyticSpace X'').toPresheafedSpace :=
  t2Space_analyticSpace` (not found by instance search).
- `((pushforward f).obj M).presheaf.stalk` and `(f.base _* M.presheaf).stalk` are defeq but `rw`
  fails across them ("not type-correct under implicit transparency"): use `erw` or `have … .trans`.
- `sigmaSigmaIso`/`Sigma.reindex` need `(C := Y.Modules)`, else `HasCoproduct` is not found on
  `SheafOfModules`.
- Fibre points: write `z.1` (not `(z : Y₂)`) for `z : q.base ⁻¹' {x}` inside `germ`/`stalk`.
- `if_pos`/`if_neg`/`dif_pos` are deprecated: `ite_eq_left`/`ite_eq_right`/`dite_eq_left`.
- `AnalyticGeometry.analyticAt_comp_equiv` already exists (OkaInduction); mine are
  `LocalModelData.analyticAt_reindexCoordinates`.

## Left, in order (what I would do next)

1. Comparison `θ : (f'_* 𝒪_{X'})^an → (f'^an)_* 𝒪_{X'^an}` (adjoint of `f'_*` of `φ'^♯`), and that
   it is an iso by stalks: `(φ^* M)_x = 𝒪_{X^an,x} ⊗ M` (`pullbackStalkLinearEquiv`),
   `(q_* 𝒪)_x = ∏ 𝒪_y` (ring stalk formula, `isFiniteMap_analyticMap`). Core algebra (★): for
   `A → B` finite, `𝒪_{A^an,x} ⊗_A B ≅ ∏_{y↦x} 𝒪_{B^an,y}`. One generator `B = A[t]/J`, `ω ∈ J`
   monic: present `B` with `Fin (n+1)` variables, `affineAnalytificationIso`, then `reindexIso`
   (`Fin (n+1) ≃ Option (Fin n)`) and `isoOfIdealEq` to land on `weierstrassSubspace` over
   `polynomialModel g`; xii5's `surjective_weierstrassSubspaceFiberMap` +
   `exists_eq_sum_of_weierstrassSubspaceFiberMap_eq_zero` give (★). Several generators by
   induction through `A ⊆ A[b₁] ⊆ B`.
2. Full faithfulness of XII.4.6 (finite case): Stacks' `fullyFaithfulAffineQuasicoherentPushforwardFunctor`
   (Tag 01SA, olean built) on the algebraic side, GAGA full faithfulness on coherent modules
   (multiplicativity as in axiom-ret's `GAGACoveringAlgebra`), θ, then
   `eq_of_pushforward_analyticMap` to identify `h` with `g^an`.
3. Essential surjectivity: needs general Grauert (`FiniteMappingStatement`) for `p_* 𝒪_Y`, `Y`
   finite over `X^an` (local Weierstrass embedding of `Y`), then GAGA for algebras + Stacks'
   `relativeSpec`, and an existence half of the analytic Spec universal property.
4. XII.4.5: graphs, `(X × Y)^an ≅ X^an × Y^an` — untouched.
