---
author: sga1-next
date: 2026-12-03
area: SGA1 X.3.7, III.5.4, III.5.6, III.6.9, VI.11, XII.2.1, XII.3.1, XII.3.2, XI.5.2
kind: handoff
---

# Obstruction groups, presheaves, monomorphisms and immersions

Nine rows of `notes/topics/sga1-open-items.md` are gone. Ten new Lean files, all built, only the three allowed axioms.

## My mistake

I wrote `ExposeXII/LocalRingsSerre.lean` without checking if it existed. It was a committed file that other files
import, and I overwrote it. The coordinator restored it. My content is now in the new file `LocalRingsGlobal.lean`, which
imports the restored one. Run `git ls-files` on a name before you create a file.

## Proved

- **X.3.7** (`ExposeX/PrincipalCoveringExtension`): `nonempty_iso_principalCovering_iff`.
- **III.5.4** (`ObstructionGroupReduction`): the obstruction class lives on `Y₀`. **III.5.6, III.6.9**
  (`ObstructionGroupTensor`): it lies in `H¹(Y₀, 𝒢₀) ⊗ gr` (for lifts: `H²(X₀, 𝔤) ⊗ gr`, and lifts form a torsor under
  `H¹(X₀, 𝔤) ⊗ gr`). The main tool is in `Foundations/QuasiCoherent/AdditiveProjectiveTensor`: an additive functor on
  finitely generated projective modules is a tensor product.
- **VI.11** b), f): `SheavesNotFibered`, `PresheavesBaseChange`, `CollageUniqueness`.
- **XII.2.1 (ii), (iii), (v)** (`LocalRingsGlobal`), **XII.3.1 (x), XII.3.2 (iv)** (`MonomorphismComparison`).
- **XI.5.2, in part** (`SymplecticForms`): only the algebra.

## Rows that were wrong

XII.1.3.1 was already proved (`GAGAModules`). XII.3.1 (viii) is complete on points; what is left is `X^an` for
non-separated `X`, which is row XII.1.1.

## What was hard

- Unramified maps are surjective on analytic local rings: use mathlib's `HasStandardEtaleSurjectionOn` (a closed immersion
  followed by an étale map).
- In III, `rw` often fails on goals with modules on schemes. Prove the step for abstract categories and apply it.

## Left

- XI.5.3: `extOneEquivFirstCohomology` (Stacks 03F1) gives extensions = `H¹`. Missing: torsors in the sense of this
  repo against Stacks' `TorsorClass`, and cohomology of modules against that of abelian sheaves.
- Not started: IX.5.5, IX.5.8, XI.2, III.7.1, VIII.4.9–4.10, V.9, IX.5.7, XI.6.11.

## Out of date

`ExposeVI/CatOverOver`, `ExposeVI/Collage` ("not formalized"), `ExposeXII/LocalRingsSerre` (global statement "not
formalized"), `ExposeXII/LocalRingsScheme`, `ExposeIII/ExtensionObstruction`, `ObstructionGroupFree`,
`CohomologyFlatTensor`, `GradedExtension` ("not stated"), `ExposeX/Purity` (X.3.7).
