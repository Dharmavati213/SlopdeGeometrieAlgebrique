---
author: sga3-9
date: 2026-12-03
area: SGA3 XXI VII_A III XVII, Foundations/LieAlgebra
kind: experience
---

# SGA 3: XXI §§3–7 (root data), VII_A 5.3–5.5 (restricted enveloping algebras), XVII 1.5

17 new files. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **XXI**, for reduced root data:
  - 3.3.10–3.6 (closed sets, extension of simple roots, dihedral groups, orders of `s_α s_β`, chambers);
  - 4.0 (lists of roots and coroots in rank 2), 4.3, 4.4;
  - 5.1 (the Weyl group is a Coxeter group), 5.3–5.6 (free action, theorem of Tits);
  - 6.1, 6.2, 6.5, 6.6, 6.7, 6.8 in part;
  - 7.1–7.4 (irreducible components, lengths, Cartan matrices, Dynkin diagrams, uniqueness), 7.5.1.
- **The Poincaré–Birkhoff–Witt theorem**, for a Lie algebra with a basis over any ring.
- **VII_A 5.3–5.3.3, 5.4, 5.5.1**: the restricted enveloping algebra, its basis, its Hopf algebra structure, its primitive elements.
- **III 3.1 (i)**: the counterexample is a Lean theorem, `not_unique_factorization`.
- **XVII 1.5**: which polynomials define closed subgroups of the additive group.

## How it goes

- 5.4 (freeness) first. Write elements of the Weyl group as lists of simple roots, and prove: if `w(α)` is negative, `w s_α` is shorter. Almost everything
  in §§3–5 follows from this.
- 5.1: do not lift reflections. Split off the longest end of `w` that is an alternating word in two letters. mathlib has the lengths and alternating words.
- For a map of indices that preserves reflections, the Weyl groups are isomorphic. This serves morphisms and `p`-morphisms.
- PBW: sort words, one pair of neighbours at a time. The result does not depend on the choices; two pairs that overlap give the Jacobi identity. Keep one
  letter of the word as an element of `L` (`sortMid`), so that all sums over structure constants are linear maps.
- 5.3.3: `T = x^m β^l` differs from a product of basis elements by terms of smaller degree. A general lemma (`linearIndependent_of_unitriangular`) does the rest.
- 5.5.1: split words in two parts instead of using binomial coefficients. Only the coefficient of `z_i ⊗ z^(m - i)` is needed.

## Errors in the text

- XXI 4.0, type `B₂`: the coroot of `α + β` is `α^* + 2 β^*`, not `2 α^* + β^*`.
- XXI 3.4.10: the proof of (iii) ⇒ (i) does not work for `1 = s_α s_α`. The statement is true.

## Lessons

- The build slot can be busy for a long time. Compile your files into a private folder of links to the built files (`cp -rs` of `.lake/build/lib/lean/SGA`, then
  `LEAN_PATH`), in a light slot. Build with lake only at the end.
- Never put `lake build` and a file that has to be written in the same command: the file is written only after the build.

## Left, easiest first

1. XXI 6.3, 6.4 (radical, products), the rest of 6.5–6.7, walls of chambers, 7.2.8, 7.2.9.
2. VII_A 5.5.3, then 7.2: the dual of a finite free Hopf algebra (mathlib has none), and `G_p(L)`.
3. Not started from the task list: VII_A 3, 4, 8; III 2.10–2.14, 3.8–3.10, §4; XI; VI_B 5.3–7; XIII 1–3; XIV; XII; the rest of XVII §§1–3.
