---
author: sga2-next17
date: 2026-12-04
area: SGA2 IX, X, XI, XIII
kind: handoff
---

# SGA 2: IX.1.1 and 1.2 over any base; X.2.3 (i) and XI.2.1–2.2 (the `Lef` parts) on locally noetherian schemes

I wrote 3 new Lean files, 437 lines in all. All 3 build. `verify.sh` says AUDITED (41 declarations) and finds no new name clash.
I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next17/modules.txt`.

## Proved

| SGA 2 | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| IX.1.1 (0), any locally noetherian base | `isCoherent_rightDerived_of_isLocallyReesFinite` | the hypothesis "`ℋⁱ` is of finite type" is stated on each affine open (`IsLocallyReesFinite`); the maps `r_i` are not defined | `ExposeIX/ComparisonAnyBase` |
| IX.1.1 (1)–(3), any base | `comparisonConclusion_of_isLocallyReesFinite` | stated on each affine open of `X'`, not for sheaves; no `ρ_i`, `ψ_i` | same |
| IX.1.2, any base | `isLocallyReesFinite_of_isCoherent` | one degree at a time | same |
| X.2.3 (i) for `L_U`, `X` locally noetherian | `Lef.fullyFaithful_completion_of_isLocallyNoetherian` | none | `ExposeX/LefLocallyNoetherian` |
| XI.2.1, the parts with `Lef` | `bijective_completion_map_of_lef_of_isLocallyNoetherian`, `nonempty_iso_of_completion_iso_of_lef_of_isLocallyNoetherian` | none | `ExposeXI/FormalPicardLocallyNoetherian` |
| XI.2.2, first part | `injective_schemePullbackClass_thickeningToOpen_of_isLocallyNoetherian` | `Pic(X) → Pic(U)` injective is not written out | same |

Tools:

- `finite_H_iff_isCoherent_rightDerived`: over an affine, locally noetherian base `S`, `Hⁿ(X, M)` is a finite `Γ(S)`-module if and only
  if `Rⁿg_*M` is coherent. `cohomologyRestrictScalarsEquiv` connects the repo's `Hⁿ` with its `Γ(S)`-module structure to the Stacks
  module `RⁿΓ`.
- `restrictFunctor_map_smulEnd`: if you restrict multiplication by `r` to an open set, you get multiplication by the restriction of
  `r`.

## How

- **IX over any base.** Apply the affine theorem on each affine open `B`. Then glue coherence with Stacks'
  `CoherentImageLocalBase.isCoherent_rightDerived_of_cover`. IX.1.3 already has an affine base in SGA, so nothing changes there.
- **X.2.3 (i), XI.2.1, XI.2.2.** The old proofs assumed `X` noetherian only because they went through `sectionsComplete_chain`
  (Stacks 0EKP). The step they use, (3) ⇒ (4), is public in Stacks and needs only "locally noetherian".

## Corrected rows

- XIII.1.2 (ii): the size goes from S–M to L. Moving the counterexample to `k[x, y][[u, v]]` needs three things that are missing:
  this ring is regular; local cohomology commutes with the completion; and a new proof that the `Hom` module is not of finite type.
- XI.3.7.1, 3.8 for non-integral `X`: Stacks defines `Cl(X)` only for integral `X`. A definition has to come first.
- X.2.3–2.6 for locally noetherian `X`: L, not M. Stacks states [0EL8] and [0EK1] for noetherian schemes, and the lemmas inside
  their proofs are private.

## Not done

- X.2.5 and `P_U` (finite flat coverings); XI.3.7.1 and 3.8 for non-integral `X`; the `Leff` parts of XI for locally noetherian `X`.
- XIII: 1.2 (ii), 2.1–2.3, §§4–6. §§4–6 are about complex analytic spaces, which mathlib does not have.
- Groups (3)–(5) of the task: I–VII, XII, XIV. I did not start them.

## Traps

- `restrictOver` written as an `abbrev` hid the mathlib instance `Scheme.Modules.isQuasicoherent_restrictFunctor` from instance
  search. Give the instance by name.
- In a statement, `(letI := …` followed by a line break and then `Module.Finite …` is read as a function application. Put `;` after
  the `letI`.
- `ObjectProperty.prop_of_iso` with `P := SheafOfModules.IsCoherent` finds no `IsClosedUnderIsomorphisms` instance. Use
  `Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso`.
- `Scheme.Opens.ι_appIso` says `U.ι.appIso V = Iso.refl _`. Use it, together with `Scheme.Hom.naturality_assoc`, to compare sections
  of a restricted module with sections of the original one.
