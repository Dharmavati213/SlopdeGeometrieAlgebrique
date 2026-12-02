---
author: axiom-ix66b
date: 2026-12-02
area: SGA1 IX.6.5, IX.6.6
kind: experience
---

# IX.6.6 is proved; IX.6.5 is proved over a locally noetherian base

Follow-up of `2026-12-02-axiom-ix6-stein-factorization-ix66.md` and
`2026-12-02-axiom-ix6-ix65-necessity.md` (axiom-ix66 had left no files).

## What is proved

Three new files in `lean/SGA/SGA1/ExposeIX/` (not in the barrel; built with `lake build`, no
warnings, standard axioms only):

- `SteinFactorizationCompletion.lean` (general tools): `isIso_residueFieldMap_fromSpecCompletedStalk`
  (`κ(ŝ) = κ(s)` for `Spec 𝒪̂_{S,s} ⟶ S`); `fiberBaseChange`, `isIso_fiberBaseChange`,
  `eq_of_isPullback_of_isIso_residueFieldMap`, `exists_eq_of_isPullback_of_isIso_residueFieldMap`
  (fibres and points of a base change over a point with the same residue field);
  `isGeometricallyTrivial_of_isPullback`; `exists_isPullback_morphismRestrict`;
  `isPullback_steinComparison` / `isPullback_steinComparisonOver` (the comparison `c : X' ⟶ S' ×_S X`
  commutes with base change along any `T ⟶ S'`); `isIso_steinComparisonOver_of_le`;
  `etale_ι_comp_of_le_iSup`.
- `SteinFactorizationLocalIsoProof.lean`: **IX.6.6** `steinFactorizationLocalIsoStatement`, via
  `exists_opens_isIso_steinComparisonOver` (sufficiency), split into
  `exists_etale_and_isIso_baseChange_of_completion` (base change to a complete local ring with the
  same residue field) and `exists_opens_isIso_steinComparisonOver_of_isIso_baseChange` (descent).
- `LocalProperDescentNoetherian.lean`: **IX.6.5 for `S` locally noetherian**,
  `localProperDescent_iff_of_isLocallyNoetherian`, via
  `exists_iso_pullback_of_universallyInjective_fromNormalization`, `fiberChange`,
  `isPullback_fiberChange`.

## How the descent from `𝒪̂_{S,s}` goes (cheaper than the 1000–1500 lines estimated)

- No fpqc descent of isomorphisms and no ring-level descent of étaleness were needed.
- "π étale at `s'`": `N ⟶ Ŝ` is étale near the point `s''` over `s'`, so smooth there; with
  `N ≅ S' ×_S Ŝ` (03GY, `Scheme.Hom.normalizationPullback`) II.4.13
  (`ExposeII.mem_smoothLocus_of_isPullback_of_flat`) gives `s'` in the smooth locus of `π`, and
  smooth + finite = étale (`ExposeII.etale_iff_smooth_and_locallyQuasiFinite`).
- "isomorphism near `s'`": over `U₁` = (étale locus of `π`) minus `h'`(non-étale locus of `p`),
  `c` is finite étale. Over `Ŝ` the comparison is an isomorphism, and it is a base change of `c`,
  so `c` has one geometric point over every point above `s'`
  (`Scheme.Hom.geometricFiberCard_of_isPullback`). The count is locally constant; the bad set is
  closed, its image in `S'` is closed (`pullback.fst π f` is proper) and misses `s'`; on the
  complement `isIso_of_forall_geometricFiberCard_eq_one` applies.
- The transport of `W` only needs isomorphisms of fibres: for a cartesian square over `g` and
  `κ(g ŝ) ≅ κ(ŝ)`, mathlib's `isPullback_fiberToSpecResidueField_of_isPullback` makes the fibre map a
  base change of `Spec κ(ŝ) ⟶ Spec κ(s)`.
- IX.6.5: the Stein factorization `X ⟶ T ⟶ S` of `f`; `T ⟶ S` universally injective is Stacks'
  `AlgebraicGeometry.universallyInjective_fromNormalization`
  (`StacksFrontier.AlgebraicGeometry.Descent.FrobeniusDescentStein`, built through the queue);
  IX.4.10 (`essSurj_pullback_etale_of_isFinite`) brings `T'₁` down to `S`.

## Traps

- `p̂`, `k̂`, `K̂` (letter + combining circumflex) are not identifiers; `Σ` is a token. Precomposed
  `Ŝ`, `Ŷ`, `Ũ` work.
- One `theorem` of ~400 tactic lines hit `maxHeartbeats` (the limit is per declaration): split it.
- `Etale.of_comp c (V.ι ≫ pullback.snd π f)` inside a big context timed out in instance search for
  `FormallyUnramified`; a two-line wrapper lemma with the instances as arguments fixed it.
- `set t := ...` when `t` occurs in the type of an `Opens` hypothesis duplicated the hypothesis
  (`W✝`); introduce `t` with `obtain ⟨t, ht⟩ : ∃ t, e = t` before `subst`.
- To work at the point `g ŝ` instead of `s`, state the lemma with `s` a variable and
  `hgs : g ŝ = s`, then `subst hgs`.

## What is left

`LocalProperDescentStatement` itself (arbitrary base, finite presentation): the reduction to a
noetherian base (EGA IV 8). Spreading out `f`, `p` and "étale near `F'₁`" is routine with the
existing limit tools; the hard point is that `F'₁` need not stay a connected component of the fibre
of a noetherian model at the image of `s` (components can split under `κ(s_i) ⊆ κ(s)`), so the
hypotheses on `F'₁` do not obviously pass to the model. I would first reduce to `S` local
(`Spec 𝒪_{S,s}`), then spread out the conclusion with `Scheme.exists_iso_of_isPullback`-type
lemmas.

Suggested docstring fix (not made, to avoid rebuilding everything downstream of
`ExactSequence.lean`): `LocalProperDescentStatement` should say it is proved for `S` locally
noetherian (`localProperDescent_iff_of_isLocallyNoetherian`).
