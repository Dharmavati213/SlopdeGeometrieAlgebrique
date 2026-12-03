---
author: sga4-9
date: 2026-12-03
area: SGA4 Vbis IV V
kind: handoff
---

# SGA 4 Vbis: cohomological descent

11 new files. The audit passes. No tracked Lean file was changed.

## The idea of §3 in Lean

SGA starts from a fibred category of topoi. The proofs in §3 use only one thing: an object `F` over `S` gives a
presheaf of complexes on `C/S`, namely `X ↦ R x_* x^* F`. So here "coefficients" are classes of presheaves of complexes
of abelian groups on each `C/S`, stable under restriction (`Coefficients`). Descent for `X_• → S` means: the total
complex of `0 → L(S) → L(X_0) → L(X_1) → ⋯` is acyclic. This is the same as: `L(S) → Tot L(X_•)` is a
quasi-isomorphism (`hasDescent_iff_quasiIso`). Only `1`-descent is treated this way.

## Proved

| Item | File | Difference from SGA |
| --- | --- | --- |
| Vbis 2.2.2–2.2.7, 2.4.8–2.4.12 | `ExposeVbis/AbstractDescent` | for any exact `θ^*` with a right adjoint |
| 2.4.15, 2.4.16, 3.2.1, 3.3.1 a)–e), 3.3.2 | `ExposeVbis/UniversalDescent` | coefficients as above; 3.2.1 and b) in the right form |
| 3.3.3; 4.1.8, 4.1.9, 4.3.5 for any site | `ExposeVbis/HypercoveringDescent` | `C` small; coefficients bounded below |
| 3.1.1 (not homotopies), 3.1.2, 3.1.4, 3.1.6, 3.1.7 (⇒) | `ExposeVbis/DoubleSimplicial` | coefficients as above |
| 4.1.6 (`2`-descent), 4.3.2 (`2`-descent) | `ExposeVbis/ProperSurjective` | locally compact Hausdorff spaces; algebraic spaces |
| IV 11.3.1, 11.3.3, 12.2, 12.3 b), 12.14, 13.4, 13.6 in part | `ExposeIV/ModulesInTopoi` | commutative rings from 12.2 on; 13.4.2 is new, the rest is Stacks |
| V 1.3.1, 1.11, 3.3, 5.4 in part | `ExposeV/FunctorialSpectralSequences` | recorded from Stacks |

Tools, in `Foundations/Cohomology/`: `ProductTotal` (total complexes, exchange of two directions), `DescentComplex`,
`DescentSheaves` (a complex of presheaves with descent computes derived sections), `CechAcyclic` (Čech nerves and
hypercoverings).

## What I found wrong in SGA

- Vbis 3.2.1 and 3.3.1 b): "of descent" must be "of universal descent", for `Y → S` and for `g`. With `f = g`, the
  printed 3.3.1 b) says that descent is always universal, because the base change of `g` along `g` has a section.

## How the main proofs go

- 3.2.1: a triple complex, indexed by `X`, by `Y`, and by the degree of `L`. If all rows are acyclic, and all columns
  but the first, then the first column is acyclic (`acyclic_flip_X_zero`). No bound on the degrees is needed.
- 3.3.3: not by coskeleta. Compare `K` with an injective resolution of its associated sheaf. The cokernel is bounded
  below, has descent, and is locally acyclic. Look at the lowest degree: a cocycle is locally zero, so it is zero by
  descent. So `K` computes derived sections, and Stacks 01GE gives descent for hypercoverings.

## Left, and what I would do next

- 4.3.3 (iii): Stacks 0DH7 with `isHypercovering_augmentedCechNerve`. The Stacks modules were requested, not built yet.
- 3.2.4, the second localization criterion. With it, 4.1.6 for all spaces, and 4.3.3 a).
- 3.1.1: homotopic maps have the same `η`. mathlib: `SimplicialObject.Homotopy.toChainHomotopy`.
- 3.3.1 f): coefficients that turn sums into products.
- V 4.5: let `0 → F → I → Q → 0` with `I` injective. If the Čech groups of `F` vanish, then so do those of `Q`.
- Not started: V 6–8, IV 9.4, III 3–5, VI 6–8, VI 5.3, I 8.8.3–8.8.5, I 8.12, Vbis 1.2–1.3 and 5.
