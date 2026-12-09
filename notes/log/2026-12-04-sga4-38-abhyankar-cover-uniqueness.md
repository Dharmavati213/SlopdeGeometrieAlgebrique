---
author: sga4-38
date: 2026-12-04
area: SGA4 XVI
kind: handoff
---

# SGA 4 XVI 3.5, global form: `X'` is smooth, `U'` is dense in the fibres, and the extension is unique

I wrote 2 new files, 296 lines. I changed no tracked Lean file. `verify.sh` says AUDITED (20 declarations) and
"212 clashes", none of them mine. My module list is `scratchpad/sga4-38/modules.txt`.

## What is proved

The setting of XVI 3.5. `p : X ⟶ S` is smooth. `t` is a function on `X` such that `{t = 0}` is a smooth divisor relative to `S`.
In Lean this is `IsStrictNormalCrossings p (fun _ : Unit ↦ t)` from SGA 1 XIII 5.4: smooth of relative dimension `d` at each point
of `Y`, with `Y` smooth of relative dimension `d - 1`. This is exactly SGA's "smooth pair of codimension 1, `Y` defined by `t = 0`".
`X' = X[z]/(zⁿ - t)` is `rootCover t n`. It is SGA 1 XIII's `globalKummer` for one function.

| Item | Theorem | File | Difference from SGA |
| --- | --- | --- | --- |
| tool | `dense_fiberι_preimage_of_forall_specializes` | XVI `AbhyankarCoverDense` | Suppose each point is a specialization of a point of `A` in the same fibre. Then `A` is dense in each fibre |
| tool | `exists_specializes_mem_basicOpen`, `dense_fiberι_basicOpen` | same | `U = X - Y` is dense in each fibre of `X`. Needs no smoothness of `p` outside `Y` |
| tool | `kummerAlgebraEquivAdjoinRoot`, `flat_kummerAlgebra`, `flat_rootCoverMap` | same | `X' ⟶ X` is flat when `n ≠ 0` |
| tool | `dense_fiberι_rootCoverOpen` | same | `U'` is dense in each fibre of `X'`, when `n ≠ 0` |
| 3.5, a step | `smooth_rootCoverMap_comp` | XVI `AbhyankarCoverSmooth` | `X'` is smooth over `S`. Needs `n` invertible on `X` |
| 3.5, uniqueness | `full_faithful_fEtPullback_rootCoverOpen` | same | `FEt X' ⥤ FEt U'` is fully faithful. Needs `n > 0` invertible on `X`. SGA asks only that `n` be prime to the residue characteristics of `Y` |

## How the proofs go

- **Density.** Take a point `x` of `Y`. Use the étale coordinates `θ : R[T, …] → B` of `exists_etale_coordinates`, with
  `θ(T) = t`. Let `a` be the image of `x` in affine space and `r` its image in `Spec R`. The prime `r·R[T, …]` is the generic
  point of the fibre over `r`. It is a generization of `a`, and `T` does not vanish there. Étale maps are flat, so the
  generization lifts to a generization of `x` (`Flat.generalizingMap`). For `X'`, lift once more along the flat map `X' ⟶ X`.
- **Smooth.** Near `Y`, use `exists_smooth_globalKummer` (SGA 1 XIII). Over `U`, the map `X' ⟶ X` is étale (`etale_kummerCover`).
  One trap: that theorem's index set is `{i | x ∈ zeroLocus}`, not `Set.univ`. Move between the two with a lemma
  `∀ I, I = Set.univ → …` and `rintro I rfl`.
- **Uniqueness.** This is XVI 3.2.1 (`full_faithful_fEtPullback_of_dense_fibres`) applied to `X' ⟶ S`.

Instance traps (Stacks imported). These searches time out:
- `Smooth` of an étale map: write `SmoothOfRelativeDimension.smooth 0 _`.
- `Smooth ((X.basicOpen t).ι ≫ p)`: write `IsZariskiLocalAtSource.comp ‹Smooth p› _`.
- `QuasiCompact (W.basicOpen g).ι`: I needed `set_option synthInstance.maxHeartbeats 400000`.

## Not done, and why

- **3.5, global existence.** Two steps are missing.
  - (a) `V'` must be trivial over the part above `U'` of the strict localization of `X'` at each point of `Y'`, at level
    exactly `n`. SGA 1 XIII 5.6.1 (`isTamelyRamifiedCovering_iff_globalKummer`) gives some level. `KummerLevel`
    (`hasSections_kummer_of_hasFibresLE`) gives level `lcm{d ≤ n, d prime to p}`. Getting level `n` needs `V` to be a
    `G`-torsor. The Kummer group acts on the sections and this action commutes with `G`, so each orbit has size dividing `n`.
    Adapt `exists_section_kummer_level`. You also need the strict localization of `X'` to map to `X₁[T]/(Tⁿ - t)`.
  - (b) Descent. `exists_fEt_of_hasSections` (XVI `RelativePurity`) needs `V'` Galois and `U'` connected. Neither holds in
    general. You need a version of `exists_fEt_of_forall_section` (SGA 1 XIII `CoveringExtension`) for any covering: the sheaf
    `j_*` of the covering is locally constant once the covering is locally constant. Use `constantRestrict` with values in a
    finite set.
  - (c) `n` only prime to the residue characteristics of `Y`. Glue the extension over `X'[1/n]` with `V'` over `U'`.

  About 400 lines.
- **3.3 over any base.** Not started. The existing proof needs a finite surjective normal `T ⟶ S`. The route through
  `exists_fEt_of_hasSections` only needs a purity statement at the strict localizations of `X`. Over a non-noetherian base
  this still needs a limit argument (`essSurj_finiteEtaleBaseChange_of_isLimit` is in `Foundations/Etale/FiniteEtaleLimit`).
  The two gaps noted by sga4-35 are unchanged.

## Next

Do step (b) first. It is general, and it would also serve 3.3. Then do (a).
