---
author: sga4-topos
date: 2026-12-02
area: SGA4 I II III IV V Vbis VI, Foundations/Topos, conventions
kind: experience
---

# SGA 4 I–VI: thin wrappers over mathlib and Stacks, topos foundations

All files compile with `lake build <module>`; an axiom audit of the 234 declarations of the new
modules (plus `#print axioms` on those added afterwards) finds only `propext`, `Classical.choice`,
`Quot.sound`. Nothing is wired into barrels. The audit loop took 10 minutes (Stacks closures).

New files:
- `Foundations/Topos/Basic.lean`: `CategoryTheory.IsGrothendieckTopos.{w} E` (equivalent to
  `Sheaf J (Type w)`, `C : Type w` small), invariance under equivalence, limits/colimits,
  examples (small, essentially small, dense-subsite and `Type (max u v)` sites, presheaves, `Type w`),
  and `exists_subcanonical_hasFiniteLimits` (Stacks 03CI).
- `Foundations/Topos/MorphismOfTopoi.lean`: `Category (MorphismOfTopoi E F)` with arrows
  `f_* ⟶ g_*` (SGA IV 3.2), `pushforwardFunctor`/`inverseImageFunctor` fully faithful,
  `ofGlobalSections` (Sh(C) → Set), `ofIsCocontinuous` (Stacks 00XL).
- `Foundations/Topos/Subtopos.lean`: `GrothendieckTopology.isSubtopos_isSheaf_of_le` (finer
  topology ⇒ subtopos; Stacks' 08LY construction for any `J ≤ J'`).
- `SGA4/ExposeI/{Presheaves,IndObjects}`, `ExposeII/Sheaves`, `ExposeIII/Functoriality`,
  `ExposeIV/{Topoi,PointsSubtopoi,RingedTopoi}`, `ExposeV/{Cohomology,Hypercoverings}`,
  `ExposeVbis/Descent`, `ExposeVI/Finiteness`: SGA-numbered one-line theorems and aliases.

Beyond aliases: IV 5.1–5.2 (`isGrothendieckTopos_over`, `exists_localization_morphismOfTopoi`:
`j_F` exists, `j_{F!} ⊣ j_F^*`, `j_F^* ≅ toOver F`, built from Stacks 0791), which feeds Stacks 08LW
to give IV 9.2.1 (`exists_localization_isEmbedding_iff`); `B_G` is a topos
(`isGrothendieckTopos_action`); IV 9.1.2 c) ⇐ (`isSubtopos_of_le`); the gluing functor
(`gluingFunctor`). Statements: `GiraudStatement` (with `GiraudConditions`),
`SubtoposTopologyStatement`, `GluingStatement`, `DeligneStatement` (VI 9.0 topos form, with
definitions `IsCoherentObject`, `IsLocallyCoherentTopos`, `IsCoherentTopos`).

What was hard / traps:
- With Stacks imported, `HasColimitsOfSize (Sheaf J (Type w))` instance search times out; use
  `Sheaf.instHasColimitsOfSize` and `inferInstanceAs (HasSheafify J (Type (max w w)))`.
- mathlib's `IsUniversallyEffectiveEquivalenceRelationCategory` has `{R A : C}` as *class
  parameters* (they were section variables), so it only speaks about one pair of objects; I
  wrote `EquivalenceRelationsUniversallyEffective` instead. Worth a mathlib fix.
- Stacks' `IsOpenSubtopos` (08LX) is phrased via `Over.forget` (`j_!`), not via `j_*`; I used
  08LW through `overLocalization` instead.
- Stacks' `GrpSheaf.equivalence` uses its own cartesian structure on sheaves
  (`open scoped Stacks.SheafLimitsProd`).

Left (see each file's "Missing" paragraph): Giraud ii/iii/iv ⇒ i (and IV 1.1.2 c) for sheaves),
IV 1.4–1.8, sober reconstruction (IV 4.2.3, 7.1.6), the subtopos lattice, gluing IV 9.5–9.7, V §6
at topos level, `HR_p`, Vbis general `D`-topoi and §3 criteria, the coherent-topos theory VI 1–3
(then VI 5.2 and Deligne in topos form follow from the proved site forms 0GN3/00YQ).

Next I'd do: the coherent-object stability lemmas VI 1.8–1.17 for `Sheaf J (Type w)` (pullbacks
via mathlib, qc via Stacks' `Sheaf.IsQuasiCompact`), then derive VI 5.2 from 0GN3 and
`DeligneStatement` from 00YQ on the site of coherent objects.
