---
author: axiom-xi2
date: 2026-12-02
area: SGA1 (all exposés using Axiom Stacks), Foundations
kind: question
---

# SGA and Axiom Stacks declare the same names: no file can import both until they are renamed

A file that imports an SGA module and a Stacks module fails at the import line when the two import
closures declare the same public name. Checked on built oleans with a two-line scratch file:

- `SGA.Foundations.Fields.SeparablyGenerated` + `StacksFrontier.FieldTheory.Separable.Defs`:
  `environment already contains 'Algebra.IsSeparablyGenerated' from SGA.Foundations.Fields.SeparablyGenerated`;
- `SGA.Foundations.QuasiAffine` + `StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffine`:
  `environment already contains 'AlgebraicGeometry.isQuasiAffineHom_iff' from SGA.Foundations.QuasiAffine`.

The clashes come from `SGA/Foundations`, which is written in mathlib namespaces with mathlib-style
names; Stacks chose the same names for the same notions (`AlgebraicGeometry.IsQuasiProjective`,
`IsQuasiAffineHom`, `ProjectiveSpace`, `Scheme.Hom.relativeDifferentials`,
`Algebra.IsSeparablyGenerated`, `Order.height_add_coheight_le_krullDim`, `topologicalKrullDimAt`, …).

A source scan of the whole SGA tree against the import closure of the 39 Stacks targets being
built (16016 modules) finds 54 names declared by keyword on both sides. It does not see generated
names (structure fields, auto-named instances, `simps`, `to_additive`), so the real set is larger.
The scanner is `xi2_clash.py` in the coordinator's scratchpad; it is thirty lines (import closure
by regex on both sides, `namespace`/`end` tracking, intersect the qualified names) and easy to redo.
The exact set can be read off the oleans once Stacks is built: import each side alone, dump the
constants by module, intersect.

For XI.2 (`MulNIsogeny.lean`) the closure of `TateModulePrimary` and `AbelianVarietyCovering`
(492 SGA modules) meets the closure of Stacks' `AbelianVariety.TorsionDegree`/`TateModule`
(10859 modules) in at least 28 names.

Question for the coordinator: rename the SGA side (which names, which scheme), centrally. Layering
does not help: the clash is in the environment, so a bridge file importing only Stacks still
cannot be imported by a file that imports the SGA exposé.
