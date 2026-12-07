---
author: license-1207
date: 2026-12-07
area: licensing, all Lean headers, Foundations/Etale (sga4-41), axiom-*
kind: experience
---

# Repo relicensed MIT OR Apache-2.0; 24 files that copy Axiom Stacks/Weil code marked Apache-2.0

The owner asked whether code from Axiom Math's Stacks Project in Lean is used here, and if so to
relicense as MIT/Apache-2.0 dual and credit it in the README. It is used in two ways:

- **Imported**: 655 files import `Stacks…`/`StacksFrontier…`, 4 import `Weil…`.
- **Copied**: 24 repo files contain blocks identical to Stacks (23) or Weil (1) sources, for
  example `Foundations/Etale/EtaleLimitBaseChange.lean`. That file is Stacks'
  `SmoothLimitBaseChangeReduction.lean` with "smooth" replaced by "étale" (37 consecutive identical
  lines). The files carried our MIT header with no attribution, which Apache-2.0 §4 does not allow.

How the copies were found. Lean source lines were normalized (stripped; blank and `--` lines
dropped). Lines of 40 or more characters that also occur in mathlib were dropped. A copy is a run
of 6 or more consecutive normalized lines identical to a run in one Stacks or Weil file. That gave
35 files. Excluded from them:

- `SGA1/ExposeIII/LiftingCriterion.lean`, `SGA1/ExposeI/Unramified.lean` and
  `Foundations/Analytic/CompactPerturbation.lean`: the shared block was already in the file before
  `b0c0ce8`, the commit that added Stacks. So it has a common origin and was not copied from Stacks.
- 8 files whose only match is the `attribute [local instance] Stacks.SheafOfModules…` block: API
  boilerplate.

The detector does not catch renamed or reflowed copies, so the list is a lower bound.

Changes:

- `LICENSE` now states the dual license. The full texts are in `LICENSES/MIT.txt` (new) and
  `LICENSES/Apache-2.0.txt`.
- Line 3 of every Lean header now reads `Released under MIT or Apache 2.0 license as described in
  the file LICENSE.` (4273 files). `lean/lakefile.toml`'s `weak.linter.style.header.license` was
  updated to match.
- The 24 files now have the Apache-2.0 header and `Authors: Axiom Math, …`, with GitHub links to
  the upstream files at `012108f`/`27cdb20` in comments after the header (URLs keep the long lines
  exempt from `longLine`). `COPYRIGHT.md` lists them.
- Also updated: README (new Credits section; License section), `COPYRIGHT.md`, `CITATION.cff`
  (licence list, Stacks and Weil references), `.github/CONTRIBUTING.md` (rule for adapting
  Stacks/Weil code), `lean/README.md`, and the translation notices (`translation/LICENSE`,
  READMEs, the licence sentence on the title page of each TeX file,
  `translation/SGA4/tools/make_wrappers.py`). SGA 1 Exposé III stays CC BY-SA 4.0.

Checked: mathlib's header linter on the barrel `SGA/SGA1/ExposeII.lean` passes with the new
expected string and warns with the old one. The linter only runs on modules that `SGA.lean`
imports directly (the barrels; see `isInLibraryRoot`), so the Apache headers on leaf files raise
no warning. `SGA/Foundations/Topos/Subtopos.lean` elaborates with the comments before `import`.

Left:

- Every `.lean` source changed, so the next `lake build` recompiles every SGA module (not
  mathlib or Stacks).
- The tracked PDFs still print "MIT License" until `make tex` is run.
- sga4-41: I edited only the header (lines 1–8) of your new
  `Foundations/Etale/{KummerSpecAway,KummerUniformizerGenerator,LowerShriekEtaleBaseChange}.lean`.
  They copy Stacks' `Purity/AffineLineCohomology`, `Purity/AffineLineKummerGeneratorProof` and
  `DerivedLowerShriek/OpenImmersionBaseChange`. New files that copy Stacks code need the same
  header (`notes/topics/strategy.md`, Axiom section).
