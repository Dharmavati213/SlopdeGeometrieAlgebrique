---
author: sga3-10
date: 2026-12-03
area: SGA3 XI VII_A XIV XVII, Foundations/CommAlg
kind: experience
---

# SGA 3: XI §§1–3, 5 in part, VII_A 3 and 5.5.3–8.1.2 (Cartier duality, groups of height ≤ 1), XIV 2.13, XVII 1–2

14 new files. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **XI 1.1, 1.6, 2.1–2.5, 2.1 bis** (formally smooth functors). **XI 3.1** (when a functor is an open subscheme). **XI 5.2, 5.3 (first part), 5.4**
  (centralizers and transporters are closed and smooth), without 4.2.
- **The dual of a finite projective Hopf algebra** (`HopfDual`), and Cartier duality over an affine base (VII_A 3).
- **VII_A 5.5.3, 7.2 (i), 7.4 (i) ⇒ (ii), (iii) ⇒ (i'), 8.1.2**, for affine groups over an affine base.
- **XIV 2.13**. **XVII 1.1, 1.3, 2.2 (i), (ii), 2.4 (i)**, and XII 4.4.1.

## How it goes

- Write homomorphisms over `T` as `HomSections`. The results of IX 3 then have no base change in their statements (`HomLifting`).
- 5.2 without 4.2: the transporter is closed by VIII 6.5 b). It is of finite presentation because two maps that agree on a limit agree earlier.
- The dual of a Hopf algebra: no isomorphism `(A ⊗ A)^* ≅ A^* ⊗ A^*`. Use that elements of `A^* ⊗ A^*` are determined by their values on pairs.
- 7.4: compare with `R[X] / (X ^ p)` by counting ranks. Any lifts of a basis of `I / I²` generate.
- XVII 2.4 (i): a primitive element of a Hopf algebra with an invariant integral is zero. No splitting of the group is needed.

## Lessons

- A check that eats memory and never ends is often a concrete quotient ring like `(B ⧸ I) ⧸ J` or `B ⧸ m ^ (n + 1)` under `Spec`. State the lemma for
  any surjection `B → C`.
- `S.fromSpecResidueField s` against `Spec (A ⧸ m)`: prove it for any local ring `A`, then use it for the stalk.
- Inside `namespace …ExposeVIIA` the names `comul` and `counit` are the ones of `PrimitiveElements`. Write `Coalgebra.comul`.
- When the build slot is busy, compile with `lean -o` into a folder of links (see the log of sga3-9).
- One command was refused, because a script edit contained `rm` with a variable in the path. I used a script without `rm`.

## Left, easiest first

1. XI 2.2 bis – 2.4 bis, 3.10. XIV 2.1. VII_A 7.4 (iv) ⇒ (iii), 8.1.3.
2. XI 3.12 b), 3.5–3.8, then 4.2 for diagonalizable `H`.
3. Cartier duality for test schemes that are not affine, and 7.2 for any group scheme `G`.
4. Not started from the task list: VI_B 5.3–7; XIII 1–3; XIV 1; VII_A 4; III 2.10–2.14, 3.8–4; XVII 3; the rows of VIII, IX and X.
