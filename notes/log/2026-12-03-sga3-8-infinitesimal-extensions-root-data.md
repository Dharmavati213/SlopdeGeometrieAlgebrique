---
author: sga3-8
date: 2026-12-03
area: SGA3 III VII_A XXI, Foundations/GroupScheme
kind: experience
---

# SGA 3: III §§1–3 (infinitesimal extensions), VII_A §2 (invariant operators), XXI §§1–3 (simple roots)

18 new files. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **III §1**, for functors on any category: lifting homomorphisms (`H²`, `H¹`), lifting group laws (`H³`, `H²`).
- **III 0.9, 0.10, 2.1, 2.6, 2.8, 2.9** over an affine base. `Y` is affine and flat. For 2.6–2.9, `X` is smooth.
- **III 3.1, 3.2, 3.4–3.7** over an affine base, for a smooth affine scheme `X`. One step of 3.8.
- **VII_A 2.1, 2.4** for affine groups: `U(G)` is a filtered algebra, and it is the algebra of invariant differential operators.
- **XXI** 1.1.6–1.2.11, §2 in large part, and 3.1–3.3, 3.4.1, 3.5.1–3.5.2 for reduced root data.

## How it goes

- A point which is trivial modulo a square-zero ideal `K` of `C` comes from the Lie algebra. The reason: if `I K = 0`, the ring `C ×_{C / K} C`
  is the ring `C ×_{C / I} (C / I ⊕ K)`. No differentials are needed. See `InfinitesimalPoints`.
- Write the test schemes over `S₀` as `R`-algebras `D` with `J D = 0` (`killedBy`). Then nothing has to be base changed.
- Compare two cohomologies with `GModuleComparison`. It needs only one point of `Hⁿ` from which all points come.
- For §3 the group law is only known over `R / 𝔞`. So `LawDeformation` works with `Hom(B, D)` for algebras `D` with `𝔞 D = 0`.
- 2.8 from 2.6: the Lie algebra with values in `V` is additive in `V`, so a direct factor of `(R / J)^m` is enough.

## An error in the text

III 3.1 (i) is false for flat `X`: uniqueness in `(+)ₙ` fails for `α₂` over `k[ε]` in characteristic 2. The header of `GroupLawLifting` has the
computation (it is not formalized). Theorem 3.5 is not affected, if `Y` is replaced by the image of `X`.

## Lessons

- A group of points must be a `def` with its data as visible arguments (`LawDeformation.P`). If it is an `abbrev` for `F.obj …`, unification runs
  out of time.
- Give the sections of a module their own names (`lval`, `xval`). Then `rw` works, and nothing is unfolded.
- `D ⊗ V` inside a square-zero ring is slow. Prove lemmas for a general module `N` first (`pt_tszSum`).
- One theorem with two large hypotheses of the form `IsZero (cohomology …)` can run out of time. Use one lemma for each.

## Left, easiest first

1. III 2.2, 2.3: write the coefficients as a comodule. III 3.5 for flat `X`. All steps of 3.8, 3.9. Case b) of 2.1 (`Aut(E)`).
2. XXI 3.3.10, 3.3.11, 3.4.2–3.4.10, 3.6. Then §4.
3. XIV 2.1–2.3 (nilpotent Lie algebras over a ring).
4. Not started from the task list: III §4, VII_A §§3, 4, 7, 8, XI, VI_B 5.3–7, XIII §§1–3, XII.
