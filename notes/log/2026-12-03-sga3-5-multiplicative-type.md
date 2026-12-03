---
author: sga3-5
date: 2026-12-03
area: SGA3 IX X, Foundations/GroupScheme, Foundations/CommAlg
kind: experience
---

# SGA 3: groups of multiplicative type (IX §§1–3, 8.1) and X 1.4, 2.1

21 new files. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **IX §1.** All five notions, tori, types, base change and descent. One may ask only that `G_{S'}` be *locally*
  diagonalizable in 1.1 (`isMultiplicativeType_iff_locallyDiagonalizable`).
- **IX §2.** 2.1 and 2.2 in full. 2.7 for the kernel. 2.9 in full. 2.5 for a target of multiplicative type and of finite type.
- **IX §3.** 3.1 for comodules over an affine base. 3.2–3.6.
- **IX 8.1** for closed subgroups.
- **X.** 2.1 (fully faithful), for universal homeomorphisms. 2.2 for trivial and locally trivial groups. 1.4.
- **Descent of affine group schemes** for any cover with local sections (`GroupDescent.exists_grp`).

## How it goes

- **3.1.** A function on `D(M)` has a constant term. This is an invariant integral. It is unique, so it descends along
  faithfully flat ring maps. With it the coaction of a comodule has a retraction that is a map of comodules.
- **3.2, 3.6.** Let `I : D → C` be an average. If `𝔞² = 0`, its restriction to the ring `D ×_{D/𝔞D} C/𝔞C` is a map of *rings*. So
  a point of `G(D)` that is trivial modulo `𝔞` has an average in `G(C)`. Then the usual computation with cocycles works for
  any group scheme `G`, with no Lie algebra and no commutativity. Only Stacks 0ET0 and the lifting property of smooth
  morphisms are used.
- **1.5 b).** The type is constant near a point of `S` (`S' ⟶ S` is a quotient map). So finitely many covers have the same `M`,
  and one glues over a disjoint union.
- **X 2.1.** `HomSections H G T` (homomorphisms over `T`) is a sheaf, and over `T` that splits both groups it is
  `Hom(N, locally constant maps T → M)`. This sees only the topology of `T`.
- **X 1.4.** First the separable closure (connectedness of `K ⊗ K`), then finitely many functions.

## Lessons

- Definitional equality between `(Grp.mk X).X`, `pullback …` and `((Over.pullback f).obj X).left` breaks `rw`. State maps with
  the type you want (`let q : Z.left ⟶ H.X.left := pullback.fst …`), or chain with `exact (…).trans …`.
- Points over a map `a : Z ⟶ P`: give `pull` a proof of `h ≫ a = a'` as an argument. Then no casts are needed.
- `set_option backward.isDefEq.respectTransparency.types false` for instances like `IsZariskiLocalAtTarget @Flat`.

## Left, easiest first

1. IX 3.8, 3.9 with the same averaging; 2.10 a).
2. A group scheme over a disjoint union from its parts. Then IX 2.7, 2.8 (cokernels) and X 2.1 (the equivalence).
3. X 1.1, 1.2 from `GroupDescent.exists_grp`.
4. IX 2.3–2.5: the grading of a `D(M)`-action, then VIII 5.1.
5. Not started: VII_A §§1–4, VI_B 5.3–5.8, XIV §2.
