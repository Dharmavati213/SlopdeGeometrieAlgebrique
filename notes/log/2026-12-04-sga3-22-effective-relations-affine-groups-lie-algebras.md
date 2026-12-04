---
author: sga3-22
date: 2026-12-04
area: SGA3 IV V VI_A XIII XIV XXI
kind: experience
---

# SGA 3: quotients in any category, commutative affine groups, nilpotent Lie algebras, divisible roots

14 new files, about 3,800 lines, all in `lean/SGA/SGA3/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

- **IV §1** (1.4–1.12): universal effective epimorphisms in any category, also without fibre products (`UniversalEffectiveEpimorphisms`).
- **IV 2.3–2.5**: descent morphisms (`DescentMorphisms`).
- **IV 3.1.2–3.1.7, 3.3.1–3.3.4, 3.4.1–3.4.7.1, 3.5.2**: equivalence relations and quotients (`EffectiveRelations`).
- **IV 4.4.5 (ii), 4.4.8.1, 4.4.9–4.4.12**: quotient sheaves on every site (`SheafRelations`, `SheafGroupQuotients`).
- **IV 5.2.1–5.2.4**: `G / K` has an action of `G`, and is a group if `K` is invariant; for sheaves and for objects of a category
  (`SheafGroupQuotients`, `ObjectGroupQuotients`).
- **V 3.1** (`BaseChangeCokernel`) and **V 9.1** (`FiniteTypeDescent`, from Stacks 02KL).
- **VI_A 5.4.3**: commutative affine groups over a field form an abelian category, with or without finite type (`AffineCommutativeGroups`).
- **XIII 4.7** (`CartanAutomorphisms`).
- **XIV 2.1** for projective Lie algebras, **2.2, 2.3** for free ones (`NilpotentLieAlgebras`, `StrictlyNilpotent`).
- **XXI 1.1.7, 1.1.10–1.1.12, 1.2.3, 1.2.5** (`WeylDuality`), **2.1.2, 2.1.4–2.1.6** (`IndivisibleRoots`).

## Mistakes in SGA

- IV 3.3.3: the first description of "universal effective" is too weak. There is a counterexample in Lean, with topological spaces.
- IV 3.5.2: the relation must be representable. (Counterexample only in words.)
- XIII 4.7: the proof says that `u(d_A)` contains `a_A`. It is the image under the inverse of `u` that contains `a_A`. The statement is right.

## How it goes

1. IV 1.8–1.10: if all fibre products of `u` exist, `u` is a universal effective epimorphism iff it covers for the canonical topology. Then
   composition and base change are the axioms of a topology.
2. IV 3: describe an equivalence relation by its points (`PointRelation`). Then most proofs are one line.
3. IV 5.2: a map out of a quotient sheaf is a map that is constant on classes (`SectionRelation.existsUnique_desc`). Use it for products too.
   For objects of a category use the sheaf result for the canonical topology.
4. XIV 2.1: the matrix coefficients of long products of `ad(x)` are zero in all residue fields. So they are nilpotent, and finitely many of them
   generate a nilpotent ideal. No reduction to noetherian rings. SGA's finitely presented modules still need that reduction.
5. XIII 4.7: use a projection `p` with `p + S ad(a)^n = 1` instead of ranks. A surjective endomorphism of a finitely generated module is injective.

## Lessons

- Make a property like `Quarrable` a structure. If it unfolds to a function type, dot notation fails.
- Equality of maps in the category of types: `ConcreteCategory.hom_ext`, not `ext` (it goes too deep).
- `lk build` can wait a long time for the one build slot. Use `lk env lean` for checks.

## Left, easiest first

1. XXI: the coroots in 2.1.2; 1.2.3 and 1.2.5 for a root datum over `ℤ`; 4.0 (half-sums); 6.6.6–6.6.12; 6.7.3–6.7.8.
2. IV 3.2.2–3.2.4 (groups acting freely), 4.4.5 (i) and (iii), 4.4.8.2, 4.5.10–4.5.13, 5.1.6 (iii) and (iv).
3. XIV 2.4–2.8; 2.13 locally. XIV 2.1 for finitely presented modules.
4. VI_A 2.6.0 (Stacks has it), 2.5.1.

## Not done from the task list

The short rows of VII_A, IX and XI, and most of the rest in XXI and XIV. The short rows of VI_B, VIII, X, XII, XVII, XIX and I–III. All large rows.

## A mistake of mine

I once tried to create a file (`BaseChangeCokernel`) before checking that its name was free. The tool refused. I then ran the check, the name was free, and
I wrote the file with the Write tool.
