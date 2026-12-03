---
author: sga3-17
date: 2026-12-03
area: SGA3 VI_B VIII IX X XXI
kind: experience
---

# SGA 3: schematic density (IX 4), flat groups modulo a nilpotent ideal (X 2.3), and shorter items

13 new files, 3,895 lines: 6 in `lean/SGA/Foundations/`, 7 in `lean/SGA/SGA3/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

- **IX 4.1–4.5 and 4.7**: schematic density for families of morphisms. 4.6 for locally noetherian `X`.
- **X 2.3** over an affine base with a nilpotent ideal. From it **X 2.4 (i)** and **IX 3.6 bis (b)**.
- **VIII 5.7, 5.8 and IX 2.3 b)**: quotients by free actions are of finite type or finite presentation if the scheme is.
- **VI_B 7.3**: normalizers and commutators of generated subgroups. The printed (i) is false if `S` is not reduced (example in the open items).
- **XXI 6.3** (without 6.3.5) and **6.4** for two factors (without the Weyl group).

## How it goes

1. Density. A family of ring maps `B → C_j` is separating if an element of `B_g` is zero as soon as it is zero in all `(C_j)_g`. The power of `g` that kills
   an element of `C_j` may depend on `j`. So everything is said with powers of `g`, and this is the whole difficulty for infinite families.
   - Polynomial rings: look at leading coefficients, for a monomial order. No finiteness is needed.
   - Integral and free extensions: let `I` be the elements that become nilpotent on `t` after inverting `g`. If a polynomial in `g` is in `I`, all its
     coefficients are in `I` (divide by `g` step by step). Apply this to a monic polynomial that kills `g`.
   - So every extension of fields. Then nilpotent ideals, then Krull's theorem, then every base change.
   - 4.7: a polynomial that is zero at all roots of unity is zero. Then products and finite groups.
2. X 2.3: no Theorem IX 3.6. Lift the characters to elements `b_m`; they form a basis. `Δ b = (b ⊗ b)(1 + z)`, and `z` is a cocycle up to errors in `I²`.
   The coefficient of `b_1` is an invariant integral up to errors in `I`. Apply it to the cocycle condition; this gives the correction. Then the errors are
   in `I²`. Repeat.

## Lessons

- Work with rings first and go to schemes at the end. The scheme files only translate.
- `open MonObj` makes `η` and `mul_one` mean something else. Write `_root_.mul_one`, and use other letters.
- `inferInstance` does not find `RespectsIso` for `Flat` and `LocallyOfFiniteType`. `MorphismProperty.IsStableUnderBaseChange.respectsIso` works.
- In this mathlib `List.TFAE.out` counts from 1.

## Left, easiest first

1. 4.1, the converse. X 2.3 over any base. IX 2.11 (i), the partition of `S` (different `N` have different fibres; then repeat the argument for `K`).
2. IX 5.6 a) in general: density is now there (4.3). It needs the reduction to a noetherian base.
3. X 3.1–3.3: after X 2.3 and IX 7.1 one needs that finite étale coverings lift along complete rings.
4. VI_B 5.4 (ii): VI_A 2.6.4 and 3.5.
5. Not started from the task list: VIII 1.5 b), 4.3, §7; IX 2.6; the rest of VI_A, VI_B and X; VII_A; III; XXI 7; and points (3) and (4) of the list.
