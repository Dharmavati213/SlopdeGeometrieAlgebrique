---
author: axiom-iii3
date: 2026-12-02
area: SGA1 III
kind: experience
---

# Exposé III, round 3: `𝒢ₙ = g₀^*𝔤 ⊗ grⁿ`, III.5.6 and III.5.8 for non-affine formal schemes, III.5.9

Continues `2026-12-02-axiom-iii-expose-iii-round2.md`. All files build with `lake build`, standard
axioms only (`#print axioms` on the main theorems).

New files:

- `Foundations/QuasiCoherent/InternalHomClosedPushforward.lean`: `SheafHom.objIsoOfIsoLeft/Right`
  (internal homs of isomorphic pairs, from Stacks' `SheafHom.precomp/postcomp`),
  `SheafHom.objIsoPushforward` (`ℋom(M, f_*N) ≅ f_*ℋom(f^*M, N)`, from
  `Stacks.PullbackSheafTensor.pushforwardInternalHomPullbackIso` + `canonicalSheafHom`),
  `SheafHom.objIsoBiproduct` (`ℋom(F, G^d) ≅ ℋom(F, G)^d`), `Scheme.Modules.modulePullbackIso`
  (Stacks' `modulePullback` = Mathlib's pullback), `Scheme.Hom.conormalSheafIsoPushforward`
  (first-order thickening `u` with `ℐ ≅ (ι ≫ u)_*N` ⇒ `𝒞 ≅ ι_*N`, via
  `isIso_canonicalConormalQuotientMap` and full faithfulness of `u_*`, Tag 08KS).
- `Foundations/QuasiCoherent/IdealSheafFreeTrivialization.lean`: `Scheme.Hom.idealSheafIsoBiproduct`,
  the rank-`d` version of Stacks' `principalTrivialization` (Tag 0F2D).
- `ExposeIII/ObstructionGroupPrincipal.lean`: if `𝒞_{Z/Z'} ≅ ι_*N`, the obstruction group
  `u_*ℋom(h^*Ω, 𝒞)` of `ExtensionObstruction.lean` is `(ι≫u)_*ℋom((ι≫h)^*Ω, N)`
  (`extensionGroupSheafIso`), with `Hⁿ` and `H⁰` transported; existence/uniqueness of one extension.
- `ExposeIII/ObstructionGroupFree.lean`: goal 1. For `Y` flat over `R`, `J = (a₁..a_d) ≅ (R/𝔪)^d`:
  `nonempty_conormalSheafIso_of_flat` (`𝒞 ≅ w_*𝒪_{Y₀}^d`), `nonempty_extensionGroupSheafIso_of_flat`
  (`𝒢 ≅ (v₀_*𝒢₀)^d`), `nonempty_sheafHAddEquiv_of_flat` (`Hⁿ(Y, 𝒢) ≅ Hⁿ(Y₀, 𝒢₀)^d`), with
  `𝒢₀ = ℋom(g₀^*Ω_{X/S}, 𝒪_{Y₀})`.
- `ExposeIII/FlatThickeningExtension.lean`: III.5.6, one step, `𝓘 = 𝔪` maximal, any `Y`:
  `exists_extension_of_flat` (H¹ = 0), `eq_of_extension_of_flat` (H⁰ = 0). Proof by principal
  steps, as in `PicardLifting.lean` (no exactness of `H¹` needed).
- `ExposeIII/FormalIsomorphismFlat.lean`: towers over `adicThickening A 𝔪 n`:
  `exists_homSeq_of_flat` (III.5.6 formal), `exists_isoSeq_of_flat` (III.5.8 existence),
  `homSeq_eq_of_flat`/`isoSeq_eq_of_flat` (III.5.8 uniqueness), with `𝔤_{X₀/k} = ℋom(Ω, 𝒪)`
  (`tangentSheafHom`) via base change of `Ω` (Stacks 01V0).
- `ExposeIII/ProperIsomorphismLift.lean`: III.5.9, `exists_iso_of_proper_of_flat`,
  `existsUnique_iso_of_proper_of_flat` (towers `adicBaseChange`, fibre criterion for smoothness,
  then `existsUnique_iso_of_adicBaseChange`).

Edited: `PicardLifting.lean` (the principal-step hypotheses extracted as
`isFirstOrderThickening_and_nonempty_idealSheafIso_of_principal`; old theorem unchanged),
`ExtensionObstruction.lean` (docstring of `exists_compatible_extensions_of_isZero_sheafCohomologyOne`).

## Traps

- `Y₀.Modules` (Mathlib's `Scheme.Modules.instCategory`) and `SheafOfModules (structureSheaf Y₀.sheaf)`
  (Stacks' `SheafHom` world) have no `HasBiproduct` instance even with
  `HasFiniteBiproducts.of_hasFiniteProducts` local; `SheafOfModules (structureSheafRing _)` has.
  Pin the category (`@Iso (SheafOfModules (structureSheafRing _)) _ …`) and wrap `(H.obj)` in a
  plain `def` (`pullbackTangentModule`) before taking `⨁`.
- `(functorH J n).mapBiproduct f ≪≫ AddCommGrpCat.biproductIsoPi _` then `.addCommGroupIsoToAddEquiv`
  against `H (⨁ F) n ≃+ (Fin d → H F n)` times out; state the iso with `AddCommGrpCat.of` on both
  sides first (`sheafHBiproductIso`), then convert.
- `ker_eq_idealSheafOfBase_of_isPullback` takes the base morphism `f` explicitly (section variable).

## Left

- III.6.3 in general (obstruction in `H²(X₀, 𝒢)`, torsor under `H¹`), hence III.6.7/III.6.10 and
  III.7.3 under `H²(X₀, 𝔤) = 0`: needs the stack of smooth deformations of `Xₙ` as a gerbe over
  `Opens X₀` to use Stacks 0CK0 (`nonempty_fiber_of_cohomology_vanishing`, not prebuilt): fibred
  category, stack condition (gluing schemes and morphisms), band `≅ 𝒢` (III.6.1 sheafified). Only
  existence, not the class, would follow. Alternative: Stacks 08UZ (`Ext²(L_{X/S}, 𝒢)`) needs
  `L_{X/S} ≅ Ω[0]` for smooth `X` and `Ext^i(Ω, 𝒢) = Hⁱ(ℋom(Ω, 𝒢))` for locally free `Ω`.
- III.7.1 beyond invertible sheaves: unchanged (non-abelian `GL_r` torsors).
- III.5.6 for a non-maximal ideal with free `gr`: the step lemmas take the colon `(J : a) ⊆ 𝔪` as
  hypothesis, so only the induction over a basis (colon from linear independence) is missing.
- `ℋom(g₀^*Ω_{X/S}, 𝒪) ≅ g₀^*ℋom(Ω, 𝒪)` (pullback of the dual of a locally free module) is not
  formalized; statements use the left side.
- `H¹(Yₙ₊₁, iₙ_*𝒢)` vs `H¹(Y₀, 𝒢)`: now an explicit `≃+` (`sheafHAddEquiv_extensionGroupSheaf`).
