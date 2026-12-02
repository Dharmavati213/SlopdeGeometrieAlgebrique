---
author: axiom-iii6
date: 2026-12-02
area: SGA1 III
kind: handoff
---

# Exposé III, round 6: III.6.3 / III.6.7 existence by the Čech route

Continues `2026-12-02-axiom-iii4-expose-iii-6-3.md` and `2026-12-02-axiom-iii5-expose-iii-6-3-band.md`.
Steps 1–3 of their list are done, step 4 is reduced to one precisely stated lemma. All files
build with `lake build`, standard axioms, no `sorry`.

## What is proved

- `CechObstruction.lean` (edited): `CechBand` refactored so that `Hom i j V hi hj` carries the
  proofs `V ≤ U i`, `V ≤ U j` (needed: local objects only exist over opens of `Uᵢ`). Every lemma
  went through unchanged except that `diff`/`eq_diff`/`act_injective` lost their `hi hj`
  arguments. No other users.
- `LiftCechBand.lean` (new): `liftBandPresheaf hst f` (the band `V ↦ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞)`
  as a `TopCat.Presheaf AddCommGrpCat`), `localLift` (restriction of the `i`-th local flat lift to
  `V ≤ Uᵢ`), generic `FlatDeformation.Iso` operations (`isoComp`, `isoAct` by `liftAut`,
  `isoAlong`/`isoRestrict` by lifting through open immersions), and the instance
  `liftCechBand hst D : CechBand U (liftBandPresheaf hst f)`.
- `LiftCechGluing.lean` (new): `liftGlueData` (`Scheme.OpensGlueData` from transitions satisfying
  `CechBand.CocycleCondition`; index lifted with `ULift`, so `ι : Type`) and
  `exists_smooth_lift_of_cocycleCondition`.
- `SmoothLiftExistence.lean` (new): `exists_smooth_flatDeformation_of_isAffineOpen` (III.6.8 over
  an affine open of `S'`), `nonempty_iso_localLift` (III.6.8 uniqueness + Stacks 06AD),
  `exists_smooth_lift_of_exactAt` (III.6.3 existence for a finite affine cover, Čech exactness of
  the band in degree 2), `exists_smooth_lift_of_iso_presheaf` / `exists_smooth_lift_of_subsingleton_H`
  (III.6.7 existence by Leray, given a quasi-coherent `F` with `liftBandPresheaf ≅ F.presheaf`),
  `exists_finite_affine_cover_over_affines`, `liftBandModule` (= Stacks' `sheafHomModules Ω f^*𝒞`)
  with `isQuasicoherent_liftBandModule` for smooth `f`, `LiftBandSheafHomStatement` (the missing
  identification) and `exists_smooth_lift_of_liftBandSheafHomStatement` (III.6.7 existence with
  `H²(X, ℋom(Ω, f^*𝒞)) = 0`, assuming the statement).
- Docstrings of `LiftGluing.lean` and `SmoothLiftUniqueness.lean` updated (stale "not formalized").
  `LiftBandRestrict.lean`'s module docstring still says the presheaf/`CechBand`/gluing are not
  done; not edited to avoid its 4–5 min rebuild while the coordinator integrates it.

## What was hard and why

- Kernel deterministic timeout when the `TopCat.Presheaf` was written as one structure with
  `pullHom` inside `map` and `ext`-proofs of `map_id`/`map_comp`: the kernel unfolded `pullHom`.
  Fix: separate defs `liftBandObj`, `liftBandMap` (an `ofHom` of `AddMonoidHom.mk'`), lemmas
  `liftBandMap_id/comp` proved by `AddCommGrpCat.ext fun α ↦ …`, and the presheaf fields just cite
  them. Compile went from >4 min (timeout) to 5 s.
- `(localLift …).X'` vs `↑(localOpen …)`: with `localLift := deformationRestrict …` (a plain def)
  every `rw` and instance search failed ("motive is not type correct", no `Mono`/`IsOpenImmersion`
  instance). Fix: `localLift` is an `abbrev` *structure literal* whose `X'`, `f'` are spelled out
  (`i`, `isPullback` taken from `deformationRestrict`), so projections reduce reducibly.
- Do not use `@[reassoc]`/`reassoc_of%` on statements mentioning `localLift`: the generated lemma is
  simp-normalized and unfolds the abbrev (`deformationRestrict … .i`), so it no longer matches.
  Write `_assoc` lemmas by hand.
- Same problem for the glue data: `(liftGlueData …).ι ⟨i⟩` with `⟨i⟩ : ULift ι` is ill-typed at
  reducible transparency unless `liftGlueData` is an `abbrev`.
- Unification timeouts: `CechBand.res_tr` vs `isoRestrict …` (fix: a `rfl` lemma
  `liftCechBand_res` and `.trans`), and passing `inf_le_left` where the lattice term had to be
  guessed (`localOpen_inf … inf_le_left` made the unifier try `U i ⊓ U j =?= U i`): give the
  intended opens explicitly.
- `IsZariskiLocalAtSource.resLE (P := @Smooth)` fails to find its instance; `inferInstance`
  finds `Smooth (f.resLE …)` directly.

## What is left

1. `LiftBandSheafHomStatement`: a natural iso `liftBandPresheaf hst f ≅ (liftBandModule f t).presheaf`.
   Sections of `sheafHomModules F H` over `V` are `F.over V ⟶ H.over V` (`sectionsSheafHomModulesEquiv`,
   rfl), `Stacks.Modules.overHomEquivRestrictHom` turns these into `F.restrict V.ι ⟶ H.restrict V.ι`
   (sections-level `rfl` lemma `overHomEquivRestrictHom_val_app`). Then
   `a_V : Ω.restrict V.ι ≅ Ω_{V/S}` (`restrictFunctorIsoPullback` + `relativeDifferentialsMap` iso)
   and `b_V : (f^*𝒞).restrict V.ι ≅ (V.ι ≫ f)^*𝒞` (`restrictFunctorIsoPullback` +
   `pullbackConormalCompIso`). Naturality for `k = X.homOfLE (W ≤ V)`: check on `d(W.ι^♯ x)` with
   `relativeDifferentials_hom_ext (j := W.ι)`; `pullHom_app_d` computes the band side; the remaining
   identity is `b_W (m|_{W∩A}) = homEquiv(pullbackConormalCompIso k) (b_V m)`, i.e.
   `homEquiv_pullbackConormalCompIso_comp` (LiftBandRestrict) plus a sections-level description of
   `restrictFunctorIsoPullback` (not found; it is a `leftAdjointUniq`). Expect heavy
   `maxHeartbeats` as in iii5. With it, `exists_smooth_lift_of_liftBandSheafHomStatement` becomes
   unconditional III.6.7 existence.
2. III.6.10 existence by iteration (needs 1, and `𝒢ₙ ≅ 𝒢₀ ⊗ grⁿ⁺¹` as in `ObstructionGroupFree.lean`
   for the group `ℋom(Ω, f^*𝒞)`), then III.7.3 with III.7.2.
3. General (non-finite, non-Leray) III.6.3: the class in `H²` itself, and the torsor half.
