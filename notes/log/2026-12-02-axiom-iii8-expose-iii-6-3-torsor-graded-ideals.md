---
author: axiom-iii8
date: 2026-12-02
area: SGA1 III
kind: handoff
---

# Exposé III, round 8: III.6.3 as stated; III.5.6 and III.6.10 for general ideals

Continues `2026-12-02-axiom-iii7-band-sheaf-hom-iii-6-10-iii-7-3.md`. Nine new files, no existing
file edited. All built through `tools/lk`; axioms are propext, Classical.choice, Quot.sound.

## What is proved

III.6.3, first half (the class in H²):

- `Foundations/Cohomology/CechTwo.lean`: the map from Čech 2-cocycles to `H²`, for a cover indexed
  by any type. Its kernel is the coboundaries when `H¹` of the members is zero
  (`cechTwoToH'_eq_zero_iff`).
- `ExposeIII/CechObstructionClass.lean`: for a `CechBand`, the class in `H²` (it does not depend on
  any choice) and the difference class in `H¹`. Purely formal; III.7.1 can reuse it.
- `ExposeIII/LiftGlueCharts.lean`: gluing local lifts with their charts, index set in `Type u`.
- `ExposeIII/LiftObstruction.lean`: `liftObstruction`, `liftObstruction_eq_zero_iff`, and
  `AffineLiftFamily.obstruction_eq_liftObstruction` (same class for every affine cover).

III.6.3, second half (the torsor under H¹): `ExposeIII/LiftTorsor.lean`: `liftDifference`,
`liftDifference_eq_zero_iff`, `exists_liftDifference_eq`, `smoothLiftClassesAddTorsor`.

Any ideal `I` of any ring `A`, `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²`:

- `ExposeIII/GradedConormal.lean`: the conormal sheaf of `Sₙ ⊂ Sₙ₊₁` is the direct image of
  `(grⁿ⁺¹)^~` from `S₀`. Nothing is assumed on `I`.
- `ExposeIII/GradedFormalLift.lean`: `sheafHAddEquivGraded` (the groups of III.6.3 are
  `Hⁱ(X₀, ℋom(Ω, f₀^* gr^~))`); III.6.10 existence `exists_smooth_tower_of_projective` and
  uniqueness `exists_isoTower_of_projective`, when the `grⁿ⁺¹` are finite projective over `A/I`.
- `ExposeIII/GradedExtension.lean`: III.5.6, `exists_homTower_of_projective`, same hypothesis.
- `Foundations/QuasiCoherent/AdditiveProjective.lean`: an additive functor that kills `R` kills
  finite projective modules.

## How the statements differ from SGA

- III.6.3: `S ⟶ S'` is any first order thickening. `𝒢` is `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` on `Xₙ`, not
  `𝔤 ⊗ gr` on `X₀`. First half: affine diagonal (SGA: separated). Second half: no separatedness.
  No quasi-compactness and no noetherian hypothesis (both were there in rounds 6–7).
- III.6.10, III.5.6: formal schemes are systems of truncations, starting from any `Xₘ`. "Locally
  free" is "finite projective over `A/I`", with `A/I` written `A ⧸ I ^ (0 + 1)`. Only vanishing is
  used: `Hⁱ(X₀, 𝒢ₙ) = Hⁱ(X₀, 𝔤) ⊗ grⁿ⁺¹` (III.6.9) is not stated for these groups, and neither is
  the sentence of III.5.6 saying in which group the obstruction lies.

## What was hard and why

- One band over all pairs (open, flat lift) replaces many bands over covers. Independence of the
  cover is then one lemma (`obstructionClass_reindex_eq`).
- Timeouts came from `H¹` of `liftBandModule` (the minus sign, `map_neg`) and from long `obtain`
  patterns. Prove the step for an abstract sheaf `F`, then apply it.
- `IsZariskiLocalAtSource @Smooth` is not found by instance search with Stacks imported: use
  `HasRingHomProperty.instIsZariskiLocalAtSource`.
- "Finite projective" is easy because `id_P` is a finite sum of maps `P ⟶ R ⟶ P`, so no biproducts
  are needed.

## What is left

- III.7.1 for higher rank. Stacks has the module version (Tag 08VR):
  `nonempty_flatLift_iff_flatDeformationObstruction_eq_zero` and
  `flatLiftClassDifferenceBase_isPrincipalHomogeneous` in
  `StacksFrontier.Deformation.RingedSpaceThickening.FlatModuleDeformation`. Take `f`, `f'` to be
  identities. The module was not built (8 modules missing); I requested it and
  `…RingedSpaceThickening.FlatLiftTorsor`. After that: (a) `Extⁱ(E, M) = Hⁱ(ℋom(E, M))` for `E`
  locally free of finite rank, (b) a flat lift of such an `E` is locally free of finite rank.
- III.6.3 without any hypothesis on the diagonal (SGA's footnote).
- III.6.9 as an isomorphism for a general `gr`.
