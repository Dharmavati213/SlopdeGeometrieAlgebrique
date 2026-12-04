---
author: sga3-21
date: 2026-12-04
area: SGA3 I II III VI_B VIII X XII XIII XVII XIX
kind: experience
---

# SGA 3: small rows of ten exposés, Lean counterexamples, semisimple groups over any base

20 new files, about 3,560 lines, all in `lean/SGA/SGA3/`. No existing Lean file was edited.
What is open: `notes/topics/sga3-open-items.md`.

## Done

- **I**: 1.5, 1.5.1, 1.6.1, 1.7.1 b)–1.7.3 (functors on slices, `Hom`, `Isom`, `Aut`); 2.3.1, 2.3.3.1, 2.3.5 a), 2.3.8; 3.1.3, 3.1.4, 3.2; 4.3.3; `O_n` and
  `Sp_n` in 4.5.
- **II**: 3.7.1 (étale maps and tangent vectors), 5.3.3 (the Lie algebra of an invariant subgroup is an ideal).
- **III**, over an affine base: 2.10, 2.11, and a corrected 3.10.
- **VI_B**: 7.1 (i) "smooth"; 11.13 (affine groups are limits of groups of finite type).
- **VIII 1.5 b)**, **X 3.5**, **XIII 4.4–4.6**, **XVII 4.1.1 (i) ⇔ (v)** and **4.6.1 (i)** over an algebraically closed field.
- **XIX 1.9** for "semisimple", **XIX 2.7** for semisimple groups over any base; reductive and semisimple can be checked after an fpqc base change.
- The reader's report on VI_A and VI_B (`scratchpad/sga3-vi-reading.md`) is merged into the list. Most of its rows were there already.

## The statements that were reported as false

I compared all of them with the text. All reports are right.

| Item | In Lean |
|---|---|
| VI_B 7.3 (iii) | counterexample over every field: permutations of `ℚ`, `a = (x ↦ x + 1)`, `t = (x ↦ 2 x)` |
| X 5.16 | counterexample over every field: two points, `𝔾ₘ` on one and `1` on the other. The same example is against 5.11 b), c) |
| XII 8.8 b) | counterexample over every field: `t ↦ diag(t, 1)` in `GL₂` |
| XII 8.2 | only the matrix fact: two maximal tori of `GL₂` meet in scalar matrices |
| II 4.3.3 | the map `d` is zero, and the module is not good |
| III 3.10 | the corrected statement for affine groups; not the elliptic curve |
| I 6.8.4 | not formalized. Example: the closed point of the dual numbers has no flat schemes over it |

IX 2.11 (ii) looks false in the same way as X 5.16, but it is not: it speaks of a partition of `S`.

## How it goes

1. XIX 1.9. A group is semisimple iff it is reductive and its centre is finite. The centre commutes with base change, because it is defined by points. "Finite" can be checked over
   the bigger field.
2. XIII 4.5 needs no algebraically closed field. Take an element whose nilspace `W` on `V` is as small as possible. If some `y` is not nilpotent on `W`, then
   `x + t (y - x)` has a smaller nilspace for some `t`. So all elements are nilpotent on `W`. Use Engel's theorem.
3. X 5.16. Two types at two points of a sum cannot be the types of one `D(M)`.
4. VIII 1.5 b). Glue the constant schemes of 1.5 a).

## Lessons

- For points of constant groups, first write the points as a `MulEquiv` with fixed types. Otherwise `map_mul` runs into a timeout.
- `IsZariskiLocalAtSource @Smooth` and `IsZariskiLocalAtTarget @Etale` are not found by instance search. Use `HasRingHomProperty.instIsZariskiLocalAtSource (Q := …)`.
- If a proof with Lie algebras times out, split it into lemmas. Give equations with all arguments instead of `rw`.
- `IsAffineHom` and `Smooth` of a base change of groups: use `MorphismProperty.of_isPullback` with the pullback square.

## Left, easiest first

1. XIII 4.7; XII 4.9; XIV 1.3.
2. III 2.12–2.14: rewrite 2.11 with `Lie(X₀) ⊗ 𝔞 / 𝔟`. III 3.8 and 3.9, all steps: lift smooth affine schemes step by step.
3. XIX 2.8 for a maximal torus; XIX 1.3.1 (plan in the log of sga3-20).
4. IX 6.3 from `ExposeVIB/Fibres`; I 4.4.1–4.4.4; II 5.2.1, 5.2.2, 5.3.2.
5. XVII 4.1.1 over any field (the maximal tori of the group over an algebraic closure).

## Not done from the task list

The small rows of IV, V, VI_A, VII_A, IX, XI, XIV and XXI, and those of the other exposés that the list still shows. The large rows: III §4; VI_B 5–8, 11–13 (except 11.13); VII_A 4, 8;
VIII §7; XIX 1.3.1, 1.4, 1.10–1.13, 2.1–2.6.
