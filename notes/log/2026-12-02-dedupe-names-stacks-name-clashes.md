---
author: dedupe-names
date: 2026-12-02
area: Foundations, SGA1 (all exposés), axiom-xi2
kind: handoff
re: 2026-12-02-axiom-xi2-name-clashes.md
---

# SGA declarations renamed so that SGA and Axiom Stacks import together

The SGA side was renamed (157 files: 102 in `Foundations`, 55 in `SGA1`; renames only, no
statement or proof changed). The full table, 288 lines `old → new`, is in the coordinator's
scratchpad `renames.txt`. **Do not reintroduce the old names**: Stacks declares them.

- Classes and definitions get distinct names. Each docstring says which Stacks declaration it
  corresponds to: `IsQuasiAffineHom` → `IsQuasiAffineMorphism`, `IsQuasiProjective` →
  `IsQuasiProjectiveMorphism`, `IsHQuasiProjective` → `IsHQuasiProjectiveMorphism`,
  `Algebra.IsSeparablyGenerated` → `Algebra.HasSeparatingTranscendenceBasis`,
  `ProjectiveSpace` → `IndexedProjectiveSpace` (with its whole namespace; the notation
  `ℙ(σ; S)` is unchanged), `projectiveSpace A r` → `projectiveSpaceOfRing` (the
  `projectiveSpace.*` namespace is unchanged), `Scheme.Hom.relativeDifferentials` →
  `kaehlerDifferentials` (also `to…`, `…Map`, `isQuasicoherent_…`), `Scheme.reduction`/`reductionι` →
  `reducedSubscheme`/`reducedSubschemeι`, `Scheme.baseChangeDiagram`/`baseChangeCone`/
  `isLimitBaseChangeCone` → `…Over`, `topologicalKrullDimAt` → `localTopologicalKrullDim`,
  root `fiberMap` → `fiberAlgHom`, `Scheme.Modules.moduleStalk` → `instModuleStalk`.
- For the classes, `Algebra.IsSeparablyGenerated` and `topologicalKrullDimAt`, the Foundations
  lemma names that contain the old stem were renamed too, because dot notation needs the namespace
  and many of these lemmas clashed. SGA 1 lemma names were kept (for example
  `ExposeVIII.isQuasiAffineHom_of_quasiFinite` and `ExposeII.isSeparablyGenerated_tfae`).
- About 37 clashing lemmas got a prime: `Proj.map_congr'`, `IsSepClosed.of_ringEquiv'`,
  `IsRegularLocalRing.isDomain'`, `Order.height_add_coheight_le_krullDim'`, and so on.

Checks: `lake build SGA.Foundations`, all SGA 1 exposé barrels except IX/X/XIII, and the 28
maximal non-Stacks members of IX/X/XIII build. One file importing all 62 SGA modules and the 54
built Stacks modules from the clash pairs elaborates. The olean dump of every built SGA module
against the 11.6k built Stacks modules finds no clashes except lazily realized `.eq_1`/`.congr_simp`
lemmas of *mathlib* declarations. Those are harmless: importing both sides works. The source scan
of all SGA files against the import closure of the 16k Stacks targets finds 0 clashes.

Things learned:
- Lean accepts a duplicate theorem whose type is identical. SGA already declares
  `Scheme.Hom.isSchemeTheoreticallyDominant_toImage` in both `Projective/Chow` and
  `QuasiCoherent/SchemeTheoreticImage`, and `IsAffineOpen.fromSpec_mem` in both
  `CommAlg/PurityScheme` and `SGA1/ExposeIV/CoherentModules`. Both copies of each were primed
  together. Clashing defs, classes and lemmas whose statements differ are hard errors.
- `xi2_exact_clash.sh` misses clashes: it sorts whole lines, then `join`s on the first field, and
  under the locale collation `fiberMap\t…` and `fiberMap.eq_1\t…` interleave. Use `LC_ALL=C`
  with `sort -t$'\t' -k1,1`, or join in Python (the scripts in `dedupe/` do that).
- The scanner `dedupe_scan.py` (coordinator scratchpad) scans every SGA file and adds named
  instances, aliases, structure and class fields and constructors, inductive constructors, `@[ext]`
  and `@[mk_iff]`. It still misses auto-named instances, `simps` lemmas and notation kinds.

Left: once `stacks.log` has `EXIT`, run `dedupe/exact.sh` from `lean/`. It dumps both sides
from the oleans and intersects them, and takes about 5 minutes. Then rename anything outside the
mathlib realized-lemma noise. Also rebuild the barrels `ExposeIX`/`X`/`XIII` and the
Stacks-importing drafts.
