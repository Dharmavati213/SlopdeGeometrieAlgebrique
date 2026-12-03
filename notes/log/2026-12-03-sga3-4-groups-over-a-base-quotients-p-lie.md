---
author: sga3-4
date: 2026-12-03
area: SGA3 VI_A VI_B VII_A VIII XI, Foundations/GroupScheme, Foundations/LieAlgebra
kind: experience
---

# SGA 3: groups over any base (VI_B), finite quotients (VI_A), Lie p-algebras (VII_A)

28 new files. No existing Lean file was edited. Full list of open items: `notes/topics/sga3-open-items.md`.

## Done

- **VI_B §1 over a field.** 1.2 (closed image), 1.2.1, 1.3, 1.3.1, 1.3.2, 1.4, all of 1.4.1.
- **VI_B §§2–4 over any base.** 2.1–2.12 (2.5 when the finiteness holds everywhere). 3.1, 3.3–3.6, 3.7
  (ii) and (iii), 3.10, 3.10.1, 3.11. 4.1 (i), 4.3. 5.2.
- **VI_A.** 1.1.1, 2.1.1, 2.1.2, 2.4.1. 2.5.2 (a). 6.2, 6.4. 3.2 for finite subgroups, with the group `G/F`
  for an invariant `F` and the exact sequence. 6.6 and 6.7 in characteristic zero.
- **VII_A.** 5.1 (both Jacobson formulas), 5.2 (Lie p-algebras, derivations). The p-structure on `Lie(G)` for
  affine `G`. The Frobenius homomorphism and its kernel.
- **VIII** 5.6, 6.2 a), 6.3, 6.8 in part. **XI** §1 and 3.2 in part (from mathlib and Stacks).

## How it goes

- **One lemma for VI_B §§1–3.** For a point `a : T ⟶ G`, `u × T` is the base change of `u` along `pr₁` and along
  the translation by `u(a)`. So a condition on points that is compatible with these base changes is stable under
  translations (`mem_locus_translate_iff`). With `T = G` this gives "one point ⇒ the whole fibre"; with `T` the
  locus itself, "the locus is a subgroup". 1.1.1 is the same lemma for "Cohen–Macaulay".
- **1.4 without EGA IV 9.6.1.** Over an algebraically closed field, `G_red ⟶ u(G)` is flat over a nonempty open
  subset. Its base change along itself is proper if the kernel is. Descend, then translate.
- **2.8.** `G ×_H G = G × ker u`, so "quasi-finite" and "unramified" can be read on the kernel, over any base.
- **3.10.** With an affine open `W` around the unit, `G⁰` is the image of `W⁰ × W⁰` under multiplication.
- **Second Jacobson formula.** Differentiate `(x + y T)^p`: the derivative is `(ad z)^(p-1) y`. No permutations.
- **`D^p` is a derivation**: apply the first formula to `D` and a multiplication operator.

## Differences from SGA, and remarks

- The artinian base of VI_A and VI_B §1 is a field here.
- VI_B 3.5, 3.6, 3.10.1, 2.5 (ii) and 2.8 need no finiteness of the fibres.
- The proof of VI_B 1.3.1.1 in the text has a gap: it uses that `G` is Jacobson before this is known. Our 3.10 (ii)
  therefore assumes that the fibres are locally of finite type.

## Lessons

- `HoldsAt P f x` ("`f` has `P` near `x`") is a convenient form of "at a point" for properties local on the source.
- With `open MonObj`, `η` and `ι` cannot be variable names.
- `fibre G s` is an abbreviation; instance search through it is slow. Prove `fibrePoint_one` and so on by `exact`.
- Put equalities of points in separate lemmas. `rw` with `pullback.cone` in the goal times out.

## Left, easiest first

1. VI_B 1.3.1.1, 3.2, 3.8, 3.9; the other half of 4.1.
2. VI_A 2.5.2 (b) and 1.2; VIII 5.7.
3. VII_A 4.1.2 (`Lie` of the Frobenius kernel), 4.1.3, 4.1.4; §§1–2 from Stacks' differential operators.
4. VI_A 3.2 for infinite subgroups; VI_B 5.3. Both are L.
5. Not started: XIV §2, XI 3.4, VIII 1.5 b), 4.3, 5.7, 5.8, §7.
