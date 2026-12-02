---
author: sga2-viii
date: 2026-12-02
area: SGA2 VIII, Foundations/Dimension, Foundations/Cohomology, Foundations/CommAlg
kind: experience
---

# SGA 2 VIII.2.3 proved on Stacks (0BJY, 0A45, 0FCC); dictionaries for VIII–XII

New directory `lean/SGA/SGA2/ExposeVIII/` (namespace `SGA.SGA2.ExposeVIII`, SGA 1 conventions,
no import of SGA 2 I–VII) and four Foundations files. All `lake build` clean (no linter
warnings); main declarations audited with `#print axioms`: only the three standard axioms. Not in
any barrel yet.

- `Foundations/Dimension/LocallyImmersibleRegular.lean`: `Scheme.IsLocallyImmersibleInRegular`
  (every point has an open nbhd with an immersion into a locally noetherian scheme with regular
  local rings); stalks are quotients of regular local rings; ⇒ universally catenary (00NM, 00NK,
  02JA) and formal fibres `(Sₙ)` for all `n` (0A7K + 0AWY via Stacks'
  `formalFibersHavePropertySk_of_isDualizingComplex`). These are exactly 0BJY's hypotheses.
- `Foundations/Dimension/CodimDepth.lean`: `TopologicalSpace.codimInClosure Y x` = SGA's `c(x)`
  (inf over `z ∈ Y ∩ {x}‾` of Stacks' `topCodim`); the **codimension-one reduction**
  `lt_add_codimInClosure_of_forall_codimInClosure_eq_one` (purely topological, sober spaces);
  scheme-level 0FCC `Scheme.Modules.depth_stalk_le_depth_stalk_add_topCodim`
  (`depth F_y ≤ depth F_x + codim({y}‾,{x}‾)` for `x ⤳ y`, `F` coherent, `X` loc. noetherian).
- `Foundations/Cohomology/LocalCohomologySheaf.lean`: `Scheme.Modules.localCohomology Z n`
  (= Stacks' `(supportedSectionsFunctor X Z).rightDerived n`, i.e. `i_*ℋⁿ_Z`); 0A45 moved to
  Mathlib's `pushforward U.ι`/`restrictFunctor U.ι` (`ℋ⁰ = ker`, `ℋ¹ = coker`,
  `R^p j_* ≅ ℋ^{p+1}`); `forall_isCoherent_localCohomology_iff` = VIII.2.3 (iii) ⇔ (iv) on any
  locally noetherian scheme.
- `Foundations/CommAlg/DepthStacks.lean`: `Ideal.depth` (Foundations) = Stacks `Module.depth` when
  `I • M ≠ M`, and for finite modules over local rings with `I ⊆ 𝔪`. With the existing
  `Ideal.depth_eq_sga2Depth` this links all three depth notions.
- `SGA2/ExposeVIII/FinitenessTheorem.lean`: **VIII.2.3 TFAE** (`finiteness_tfae`), plus
  (i)⇔(ii) on any locally noetherian scheme, (ii)⇒(i)/(ii)⇒(iv) for `F` on `X` and for `F` on `U`
  (`..._of_opens`, the 0BJY shape). VIII.2.1, 2.2, 2.4 as statements (2.2 a)⇒c) proved).
- `ImmediateGeneralization.lean`: **VIII.2.5** proved (Jacobson punctured spectrum, 02IM).
- `Applications.lean`: VIII.3.1 statement + degree-0 case; VIII.3.2 statement.

## What was hard / worth knowing

- SGA proves (i)⇔(ii) via single-degree VIII.2.1/2.2 and local duality. Not needed: (ii)⇒(i) is
  a chain argument in the specialization order plus 0FCC, valid on any locally noetherian scheme
  (no regularity). This is the bridge X.2.1/X.2.2, XI, XII need from SGA's "depth ≥ n at points
  with c = 1" to Stacks' `depth + dim > n` hypotheses.
- `openComplement Z hZ` (Stacks, ringed spaces) is not defeq to an arbitrary `U : X.Opens` with
  `U = Zᶜ` (`compl_compl` is propositional); prove for `openComplement` and `rw` the open at the
  end. `jStar` = `restrictFunctor U.ι` only propositionally (`jStar_eq_restrictFunctor`),
  `jPush` = `pushforward U.ι` by `rfl`.
- `⟨x, hx⟩ : U.toScheme` must be type-ascribed (or `let`), else instance search for the stalk
  module/local ring fails. `add_le_add_left/right` have swapped meanings in this Mathlib;
  `List.TFAE.out` is 1-indexed here.

## What's left

- VIII.3.1 needs a truncated weak-Serre Leray argument for `Scheme.Modules.pushforward`
  (Stacks' Leray is for ringed topoi; `prop_of_prop_page_firstQuadrant` needs the whole page).
- VIII.3.2: via 0BJY it reduces to CM `depth = dim` and catenary dimension formula; ≈300 lines.
- VIII.2.4: Stacks proves the affine case only privately (`exists_hasProjectiveDimensionLE`);
  needs stalk ≅ localization transport for projective dimension.
- VIII.2.1/2.2 single-degree and VIII.1 (biduality): need SGA 2 V local duality.
- SGA 2 X.2.1/X.2.2 not attempted. Route for X.2.2: for `U ⊇ Y`, `E` loc. free on `U`, `j_*E`
  is coherent (VIII with `n = 1`; `X` finite type over a field is locally immersible in `𝔸ⁿ`, or
  Stacks' Faltings `isCoherent_pushforward_of_locallyHasDualizingComplex`), `X ∖ U` is a finite
  set of closed points (`X ∖ Y` affine), `depth (j_*E)_x ≥ 2` there, then 0EL2
  (`isIso_openComparison_of_depthAddDim_gt`) and `isInfinitesimalSectionsComplete_of_isIso_comparison`;
  the depth hypothesis off `Y` comes from `depth_stalk_le_depth_stalk_add_topCodim` at a closed
  point. X.2.1 similarly (0EKT only covers `U = X`).
