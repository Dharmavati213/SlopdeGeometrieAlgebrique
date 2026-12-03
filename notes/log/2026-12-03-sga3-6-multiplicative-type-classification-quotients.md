---
author: sga3-6
date: 2026-12-03
area: SGA3 IX X VIII, Foundations/CommAlg
kind: experience
---

# SGA 3: classification of groups of multiplicative type (X 1.1–2.5), quotients (IX 2.3–2.11), 3.2 bis–3.9

24 new files. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **X 1.1, 1.2, 1.4.** 1.1 for any principal action (`isEquivalence_splitCharModule`). 1.2 (`isEquivalence_geomCharModule`), for finite
  type `isEquivalence_ftCharModule`, over a field `isEquivalence_ftCharModule_of_field`.
- **X 2.1, 2.2, 2.4 (without flat groups), 2.5.** 2.1 for universal homeomorphisms along which étale schemes lift.
- **IX 2.3 a), 2.4, 2.5, 2.7, 2.8, 2.10, 2.11**, with the abelian category (`abelianFTMult`).
- **IX 3.2 bis–3.4 bis, 3.6 bis (a) in part, 3.8, 3.9** over an affine base.
- **VIII 5.1** for schemes with an action.

## A false statement

X 1.2 is false as printed if the modules are not finitely generated. See the remarks in `sga3-open-items.md`.

## How it goes

- **Characters** (`Chars H T`). Over a connected `T` on which `H` is diagonalizable they form the group `M`, and homomorphisms are
  homomorphisms of these groups. So 1.1 is "invariant homomorphisms descend" plus `GroupDescent.exists_grp`.
- **1.2.** `σ ∈ π` sends a character that comes from the point `x` of an étale covering to the one that comes from `σ x`. This does not
  depend on the covering, so there is nothing to choose.
- **2.1.** Lift the descent datum, not the group. `PtsHom` (natural families on points) are homomorphisms between groups over different
  bases, and X 2.1 says that they lift uniquely along a universal homeomorphism.
- **2.7.** Build the cokernel `H / u(G)` locally as `D(ker v)`. The image is the kernel of the cokernel.
- **Descent of quotients** (`QuotientDescent.lean`). A quotient over a covering descends if the relation "same image" on points does not
  depend on the map to the covering. This gives 2.3 and 2.7.
- **3.8.** The coaction shows the affine case: the part of degree `m ≠ 0` is contained in `J` times itself. Affine open subsets are stable
  since the action does not move the points.

## Lessons

- The kernel and the elaborator hang on the concrete fibre functor `FEt.fiber Ω s`. Put it behind a structure (`PointedFibre`) with a
  variable functor, with *explicit* arguments; with implicit arguments even the structure instance hangs.
- `timeout` around the wrapper does not stop the Lean process. Use `lk env timeout 100 lean …`.
- A failing `rw` between `(baseChange f).obj G).X` and `(Over.pullback f).obj G.X`: name the map with the type you want, then `exact`.
- `γ` and `η`, `ι` are notations when `MonObj` is open. Do not use them as names.

## Left, easiest first

1. The lifting in 3.6 bis (a) is an immersion. The partition in 2.11 (i).
2. X 2.3: lifting of characters of a flat group with diagonalizable reduction (an integral modulo the ideal is enough). Then 2.4 (i) and
   3.6 bis (b).
3. VIII 5.8, then IX 2.3 b).
4. Not started: X 3–5 (5.16 needs X 4.5), IX 2.6, 4–7, VI_B 5.3–5.8, VII_A 1–4, XIV 2, XII.
