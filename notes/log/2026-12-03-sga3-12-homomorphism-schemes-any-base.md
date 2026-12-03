---
author: sga3-12
date: 2026-12-03
area: SGA3 VI_A VI_B IX XI XVII, Foundations/GroupScheme
kind: experience
---

# SGA 3: XI 4.2 in full, IX 5 and 6.8 over any base, VI_B 5 (separation), 7 and 10 in part

15 new files, 4,522 lines. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **XI 4.2** as in SGA: any base, every `H` of multiplicative type and of finite type (`HomSchemeGeneral`). Also **5.1, 5.3, 5.5, 5.8 b)** and
  **3.12 b)**.
- **IX 5.1–5.3, 5.5, 5.6 b), 6.8** and **XVII 2.5** over any base (`LimitModels`, `KernelAnyBase`, `UnipotentFibresAnyBase`).
- **VI_B 10.2, 10.3**: group schemes and homomorphisms over a limit come from a member of the system (`Foundations/GroupScheme/LimitModel`).
- **VI_B 5.3, 5.4 (i), 5.5**, and 5.7, 5.7.1 with one hypothesis changed (`Separation`). **VI_A 2.5.4 (i)** over a field.
- **VI_B 7.1 (i)–(iii), 7.3 (iii) for centralizers, 7.3 (iv)** (`GeneratedSubgroups`).

## How it goes

- **Limits.** Do not descend a group scheme with all its base changes. Keep one scheme `X` over the fixed base, and let the group law depend on a
  parameter (`ParamLaw`). Then only EGA IV 8.8.2 for maps `X × E_l ⟶ Y` is needed.
- **XI 4.2 for all `H`.** Over an étale covering `H` is diagonalizable. The scheme descends if its quasi-compact open sets are quasi-affine. Proof: only
  finitely many characters occur over such a set, so the map to homomorphisms from `D(M / M ^ n)` is injective for some `n`. No noetherian base is used.
- **VI_B 5.3.** SGA looks for sections over a finite covering of an étale neighbourhood. Take the base change along `G ⟶ S` itself: it is open, and it
  has the universal section.
- **VI_B 7.1.** Over a field, a family of maps with dense image in a reduced scheme stays dense after base change. This is a fact about tensor products
  (`DenseFamily`).

## Lessons

- A long `rw` on `wordObj (a :: w)` fails, because the type is a product only by definition. State lemmas for points (`consPt`).
- One command was refused: it checked that a file name is free and wrote the file at the same time. I repeated it as two commands. The check also showed
  that one of my names (`conjMap`) was taken.

## Left, easiest first

1. VI_B 5.4 (ii), 7.1 (iii'), 7.2.1, 7.3 (i), (ii), (v), 10.4, 10.5. XI 3.10.
2. IX 5.4 and the "bis" forms of §5. X 4.6 for henselian local rings.
3. XI 4.1: divide an open set of `Hom(D(M), G)` by `Aut(M)`. Then 5.1 bis – 5.4 bis and 5.8 a).
4. VI_B 6.5.2 (smooth groups with connected fibres): possible now with the limits.
5. Not started: XII; VIII 5.7–5.8, 4.3, 1.5 b), §7; the rest of IX 4 and X 3; XIII 1–3; XIV 1–2; XVII 3–4; VII_A 4, 7.4 (iv), 8; III; XXI 6–7.
