---
author: sga4-0
date: 2026-12-02
area: SGA4 VII VIII X XII XIV, Foundations/Etale, conventions
kind: experience
---

# SGA 4 phase 0: the abelian étale dictionary and the first transfers

Everything below compiles with `lake build <module>`; nothing is wired into barrels (the
coordinator does that). Spot `#print axioms` checks give only `propext`, `Classical.choice`,
`Quot.sound`.

- Conventions: new section "SGA 2 VIII–XIV and SGA 4" at the end of
  `lean/SGA/SGA1/CONVENTIONS.md` (layout, namespaces, `AddCommGrpCat.{u + 1}` coefficients, universe
  pins, bounded site only through dictionaries). Draft `lean/CheckSGA4Axioms.lean` (audits by
  module prefix `SGA.SGA4` and by namespace).
- `Foundations/Etale/AbelianSheaves.lean`: SGA ↔ Lean table; `Scheme.etalePushforwardAb`,
  `etalePullbackAb`, `etaleAdjunctionAb`, `etaleHigherDirectImage` (Stacks' functors with the
  universe pinned), `etaleSheafHIsoRightDerivedΓ` (H^q = R^qΓ), `homologyDerivedGlobalSectionsSingleIso`
  (H^q = H^q RΓ), `etaleHigherDirectImageIsoRightDerivedPlus` (R^q f_* = H^q Rf_* on D⁺),
  `etaleSheafHPushforwardAbAddEquiv` (f integral), `etaleStalkAb`, `etaleStalkAbForgetIso`,
  high-priority `IsGrothendieckAbelian`/`HasExt` instances.
- `CoefficientUniverse.lean`: `Scheme.etaleSheafAbULift` (exact, preserves injectives) and
  `Scheme.etaleHigherDirectImageULiftIso`: R^q f_* commutes with the lift Ab.{u} → Ab.{u+1}
  (Stacks only had H^q).
- `BoundedSite.lean`: `SmallEtale.sheafCohomologyIso`, `sheafHRestrictionAddEquiv`,
  `sheafHFunctorAddEquiv`, `subsingleton_sheafH_restriction_iff`, `etaleStalkSheafRestrictionAbIso`.
- `CohomologicalDimension.lean`: `Scheme.etaleCohomologicalDimensionAt` (cd_ℓ, sheaves killed by
  a power of ℓ) with `…_le_iff`, `≤ cd`, values for separably closed and finite fields.
- `CompactSupport.lean`: `Scheme.Hom.chosenCompactification`, `etaleDerivedLowerShriek`,
  `etaleDerivedLowerShriekIso` (Stacks 0F7I).
- SGA 4 files: `SGA4/ExposeVII/Cohomology.lean` (3.3, 4.1 (ii), 4.3, 5.7, 5.8),
  `SGA4/ExposeVIII/{TopologicalInvariance,GaloisCohomology,StrictlyLocal,StrictLocalization,
  FiniteMorphisms,ClosedImmersions}.lean` (1.1 sites and topoi, 1.2, 2.2 on mathlib's site, 2.3 per
  degree, 2.4, 4.7 on mathlib's site via the bounded-site dictionary, 4.8, 5.2 in SGA's form, 5.5,
  5.6, 6.3), `SGA4/ExposeX/CohomologicalDimension.lean` (4.3 over a separably closed field),
  `SGA4/ExposeXII/ProperBaseChange.lean` (5.1 (i), 5.1 (iii) derived and per degree, 5.2 (iii),
  5.3 bis ℓ-part, 5.4 (iii) for dim ≤ 1), `SGA4/ExposeXIV/AffineLefschetz.lean` (3.1, 3.2, and 3.2
  as `cd_ℓ X ≤ dim X`).

What was hard:

- **Universe-stuck instance search.** Stacks registers `IsGrothendieckAbelian`/`HasExt`/`Additive`
  instances indexed by `AddCommGrpCat.{max (u + 1) v}`. When instance search meets one while looking
  at `AddCommGrpCat.{u + 1}` (or `.{u}`), it errors "stuck at solving universe constraint
  `u + 1 =?= max (u + 1) ?v`" instead of backtracking. Fixes: high-priority instances at the
  concrete universes (in `AbelianSheaves.lean`), pinning Stacks declarations (`….{u, 0}`; check the
  declaration's `universe` line for the order), and `Sheaf.H.{u + 1}`,
  `Sheaf.functorH.{u + 1, u + 1}`, `Sheaf.H'.{u}` written out. An `abbrev` unfolding to a Stacks
  `abbrev` can trigger it too; give it its own instance.
- `(SmallEtale.sheafEquiv B X hX A).inverse` and `toEtaleSite.sheafPushforwardContinuous` are
  defeq, but letting the unifier find it inside an `AddEquiv.trans` timed out; define the
  restriction as the `inverse` and keep an `rfl` lemma.
- Name clash caught by grep: Stacks already has `AlgebraicGeometry.SmallEtale.hasLimitsOfShape_
  structuredArrow_toEtaleSite`; mine is `…_succ`.
- Inside `namespace AlgebraicGeometry.Scheme`, `forget` is `Scheme.forget`.
- A `collectAxioms` loop over ~100 declarations importing these Stacks closures ran > 7 minutes
  (no shared cache between calls); `#print axioms` on single declarations takes seconds.

What is left in phase 0c: repo `Scheme.Hom.strictLocalization` vs Stacks `strictHenselization B`
(needed to state VIII 4.8/5.2 with the repo's strict localization); an `AddCommGrpCat.{u}` inverse
image and its comparison with the lift (as the repo does for sets, via the affine subsite);
`cd_ℓ` with ℓ-primary torsion sheaves (needs VII 3.3 and the ℓ^k-torsion filtration);
VIII 6.4 on mathlib's site; constructibility of abelian sheaves on mathlib's site; the transitivity
isomorphisms of `Rf_!`. Stacks modules requested for this work are all built (none failed).
