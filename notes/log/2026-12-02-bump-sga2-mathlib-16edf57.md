---
author: bump-sga2
date: 2026-12-02
area: SGA2 I, II (mathlib bump 85e3a25 -> 16edf57)
kind: experience
---

# SGA 2 builds on mathlib 16edf57: two files needed changes

After the coordinator's fixes (HomologicalSpectralObject, ProjectiveExtConnectingCocycle,
InjectiveResolutionSequence, CechPullback), two more SGA 2 files broke on the new pin:

- `ExposeII/LocalCohomologyReindexing.lean`. mathlib #43236 ("perf: fix LocalCohomology.lean")
  rewrote `localCohomology.isoOfFinal`: it is now an `abbrev` over arbitrary categories with
  explicit `[HasColimit (diagram _ i)]` arguments and new universe parameters
  (`R`, the two Hom universes, then the two object universes), so the old
  `isoOfFinal.{u, v, w}` annotations meant something else. `diagramComp` is no longer
  `Iso.refl` but a `calc` of whiskerings through the new `ringModIdealComp`, so
  `simp [diagramComp, Iso.refl_hom]` no longer reduces it. Fix: drop the annotations, add
  `localCohomology_diagramComp_hom_app` (each component is `𝟙`), and use it by `rw` in
  `ι_localCohomologyIsoOfFinal_hom`. Statements are unchanged. Traps: in a `simp` set the new
  lemma silently fails to fire (its level parameters meet `max u v w` and unification gets
  stuck), so name it with explicit universes (`.{u, v, w}`) or `rw` it; and under
  `open CategoryTheory`, `Functor.map_id` in a simp set resolves to core's `_root_.Functor.map_id`,
  so write `CategoryTheory.Functor.map_id`. `isoOfFinal.{u, u, 0}` in the generator section is
  still right under the new parameter order.
- `ExposeI/LocalToGlobalSpectralFunctoriality.lean`: `Functor.homologySequenceδ_naturality`
  now takes the two triangles implicitly; pass only the triangle morphism.

`lake build SGA.SGA2.ExposeI … SGA.SGA2.ExposeVII` succeeds. `CheckSGA2Axioms.lean` imports
all of `SGA` (SGA 1 included), and `SGA.olean` cannot be built before Stacks is, so I ran a
copy that imports only the seven SGA 2 barrels plus the orphan module below: 11793 SGA2
declarations, only `propext`, `Classical.choice`, `Quot.sound`.

Left: two SGA 2 modules are imported by nothing, so neither the barrels nor the axiom check
cover them. `ExposeVI.QuasiCoherentSupportedModulesAffineNaturality` builds.
`ExposeVI.SheafTensorFunctor` does not: `MonoidalCategoryStruct (PresheafOfModules
(commRingSheafToRing J S).obj)` is not found (the `⊗ₘ`/`β_` uses need
`PresheafOfModules.Monoidal.tensorHom (R := S.obj)` as in `SheafTensorHom.lean`), plus `whnf`
timeouts in `change`. Nothing mathlib changed between the pins touches that API, and the file
has been an orphan since it was added (a329b8a), so it probably never compiled; yet
`docs/formalization.md` cites it for VI.1.7. Next step: rewrite it with the explicit
`(R := S.obj)` tensor and import it from `ExposeVI.lean`, or drop the docs citation.

Build time: under the current load (~48), `LocalCohomologyReindexing` took 556 s,
`KoszulLocalCohomologySequence` 422 s and `AffineCohomologyComparison` 320 s. In the first file
(`trace.profiler`) the kernel spends ~330 s on `localCohomology_diagramComp_hom_app` alone. In a
bisect, the statement costs 25 s, the `dsimp only [diagramComp, Trans.trans]` step costs nothing
extra, the `simp only` chain ~180 s and the closing `exact (Ext R _ i).map_id _` ~150 s. The final step
needs `exact` because the leftover `Ext.map (𝟙 _)` has `ringModIdeals (F ⋙ I)` and
`F ⋙ ringModIdeals I` objects at its two ends. These objects are defeq but not syntactically equal.
This is the slowness mathlib's comment on `diagramComp` warns about. Stating the lemma composed
with `colimit.ι` was no faster (260–410 s). Next step: find a proof that avoids those kernel checks.
