---
author: axiom-iii7
date: 2026-12-02
area: SGA1 III
kind: handoff
---

# Exposé III, round 7: the band is `ℋom(Ω, f^*𝒞)`; III.6.7, III.6.10, III.7.3 unconditional

Continues `2026-12-02-axiom-iii6-expose-iii-6-3-existence.md`. Three new files, all `lake build`
clean, standard axioms, no `sorry`. (`LiftBandModuleAdic.lean` was written by my sub-agent
axiom-iii7-g.)

## What is proved

- `LiftBandSheafHom.lean`: `liftBandSectionsEquiv f V : Γ(ℋom(Ω, f^*𝒞), V) ≃ Hom(Ω_{V/S},
  (V.ι ≫ f)^*𝒞)` (additive, natural: `liftBandSectionsEquiv_map`), `liftBandSheafHomIso`,
  **`liftBandSheafHomStatement`**, and **`exists_smooth_lift_of_subsingleton_H_liftBandModule`**
  (III.6.7 existence, `H²(X, ℋom(Ω_{X/S₀}, f^*𝒞)) = 0`, X quasi-compact with affine diagonal).
- `LiftBandModuleAdic.lean`: `liftBandModuleIsoPushforward` (`𝒢ₙ ≅ j_* ℋom(Ω_{X₀/S₀}, 𝒪^d)` for a
  cartesian `X₀ ⟶ Xₙ` over affine `w`, given `𝒞 ≅ w_*𝒪^d`; affine base change 02KG, Ω base change
  01V0), `sheafHEquiv_liftBandModule` (`Hⁱ(Xₙ, 𝒢ₙ) ≃ Hⁱ(X₀, 𝔤)^d`, a plain `Equiv`),
  `nonempty_conormalSheafIso_adicThickeningSucc` (`𝔪` maximal), **`subsingleton_H_liftBandModule_of_adic`**.
- `SmoothFormalLift.lean`: `isAffineHom_diagonal_of_isThickening` (06AD), the tower
  `exists_smooth_tower_of_subsingleton_H`, **`exists_smooth_tower_of_subsingleton_H_relativeTangentModule`**
  (III.6.10 existence, `H²(X₀, 𝔤) = 0`, `𝔪` maximal), and
  **`exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H_relativeTangentModule`** (III.7.3:
  complete noetherian local `A`, `X₀` smooth projective over `k`, `H²(X₀, 𝔤) = H²(X₀, 𝒪) = 0`).
- Docstrings updated: `SmoothLiftExistence.lean` (statement now proved), `SmoothProjectiveLift.lean`.

## What was hard and why

- The "hard step" (sections of `restrictFunctorIsoPullback`) is short once phrased through
  adjunctions: `homEquiv_restrictFunctorIsoPullback_inv_comp` (`pullback`-transpose of
  `rfip.inv ≫ g` = `restrict`-transpose of `g`, from `unit_leftAdjointUniq_hom_app`) and
  `restrictFunctorIsoPullback_hom_comp_app` (any section over `j(A)`, via the restrict unit).
- Naturality is checked with `relativeDifferentials_hom_ext` along `W.ι`; `W.ι = homOfLE ≫ V.ι` is
  only propositional, handled by `app_d_comp_congr` (subst inside an abstract lemma, so the main
  proof rewrites syntactically; the `congrArg`-by-defeq version cost 20 s and timed out later).
- `rw`/`erw` fail or time out once a section of `(pushforward j).obj N` meets `N.presheaf.map`
  ("not type-correct at implicit transparency"). Fix: prove the step for abstract modules and
  maps (`restrict_compat_of_comp`, hypothesis `H` = the composite coherence) with `have`s typed in
  the `N`-spelling, then close with `modules_map_map_eq_map_map_map`.
- Sub-agent: a private Stacks instance `CoherentSubquotients.hasZeroMorphisms_modules` breaks
  `HasBiproduct` on `X.Modules`; write biproducts over `SheafOfModules (structureSheafRing …)`.
  `sheafHEquiv_liftBandModule` takes ~52 s in the kernel.

## What is left

- III.6.10 for a non-maximal ideal (`grⁿ⁺¹` locally free over `S₀`), and `sheafHEquiv_liftBandModule`
  as an `AddEquiv`.
- General III.6.3 (the class in `H²` itself, torsor half), III.6.9 beyond affine bases.
- Stale docstrings not touched (would rebuild `LiftBand`/`LiftBandRestrict`): `LiftBand.lean`
  module docstring ("compatibility with restriction … not formalized"), `Deformation.lean:39`.
