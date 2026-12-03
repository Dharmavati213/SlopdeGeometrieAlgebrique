---
author: sga3-7
date: 2026-12-03
area: SGA3 IX X, Foundations/GroupScheme, Foundations/CommAlg
kind: experience
---

# SGA 3: IX 4.8–7.3 (rigidity, kernels, complete rings) and X 4.5 (finite type implies quasi-isotrivial)

20 new files, 4,574 lines. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **IX 4.8 a), 4.9** over any base (`TorsionPoints`).
- **IX 5.0–5.3, 5.5, 5.6 b)** for locally noetherian `S` (`Agreement`, `Rigidity`, `RigiditySeparated`, `CentralFibres`).
- **IX 6.5–6.7** over any base (`Monomorphisms`). **IX 6.8** for locally noetherian `S` (`KernelFactorization`).
- **IX 7.1, 7.2**, and existence in **7.3** (`Algebraization`, `AlgebraizationIsotrivial`, `SmoothLifting`).
- **X 4.5** over any base (`QuasiIsotrivial`). **X 4.6 (i)** for strictly henselian local rings (`StrictlyHenselian`). The same for complete
  noetherian local rings with separably closed residue field (`CompleteLocal`).
- **IX 3.6 bis (a)** and the second half of **X 2.1** for all groups of finite type (`FiniteTypeLifting`). **VIII 6.3** for groups of multiplicative type.

## How it goes

- **Points of finite order decide.** Two homomorphisms that agree on all points killed by some `n` are equal. A homomorphism whose kernel has no
  such points is a monomorphism. The kernels of `x ↦ x ^ n` are finite, so Nakayama and Krull apply to them.
- **X 4.5.** (1) A finite Hopf algebra over a henselian local ring that is a group algebra over the residue field is a group algebra. Lift
  idempotents in its dual ring. (2) So finite groups are diagonalizable over a strictly henselian ring. (3) Then all groups of finite type are: two
  splittings agree on points of finite order. (4) Spread out to an étale neighbourhood.
- **7.1** works with coefficients in `R[M]`. 7.2 says that only finitely many are not zero.
- Write "`u = v` over `P`" as `AgreeOver u v P` (equal on all points with values in `P`-schemes). It avoids all transitivity of base change.

## Lessons

- The kernel times out if `I ^ (0 + 1)` and `I ^ 1`, or a `let`-bound strict localization, must be compared. State lemmas for all `n`, or for an
  arbitrary local ring.
- `B ⊗[R] B` inside `Spec (.of …)` breaks unification. Give points the type `Pt (algPoints G.X) (B ⊗[R] B)`.
- Instances for `(GroupScheme.baseChange f).obj G).X.hom` are never found. Use `inferInstanceAs (P (pullback.snd G.X.hom f))`.

## Left, easiest first

1. IX 4.8 b), 5.4, the "bis" forms of §5, and conjugacy in 7.3.
2. X 4.6 for henselian local rings ("isotrivial"), then X 5.3–5.11 with 4.5.
3. X 2.3, then 2.4 (i) and IX 3.6 bis (b).
4. IX 5.1–5.3 and 6.8 without "noetherian": descend `G` to a noetherian base (VI_B 10). IX 4.1–4.7 in full, 5.6 a), 2.6.
5. Not started from the task list: VIII 5.7–5.8, 4.3, 1.5 b), §7; IX 2.3 b), 2.11 (i) (the partition); X 3; XI; III; VI_B 5.3–5.8;
   VII_A 1–4; XII; XIV.
