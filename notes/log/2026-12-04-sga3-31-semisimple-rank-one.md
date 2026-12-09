---
author: sga3-31
date: 2026-12-04
area: SGA3 XIX
kind: experience
---

# SGA 3 XIX 1.11 (i) ⇔ (ii): a central torus of codimension one

1 new file, `lean/SGA/SGA3/ExposeXIX/SemisimpleRankOne.lean` (about 200 lines). No existing Lean file was edited.
Module list: `scratchpad/sga3-31/modules.txt`. `verify.sh` passes: built, untracked, gap-free, AUDITED (14 declarations),
no clashes of mine.

## Done

`k` is algebraically closed and `G` is reductive.

- **1.11 (ii) ⇒ (i), with "`Q = rad(G)`"** (`IsReductiveGroup.isSemisimpleGroup_quotient_of_central_torus`).
  - Hypotheses: `G` is not a torus. `i : Q ⟶ G` is a central torus with `dim Q + 1 = rgred(G)`. `q : G ⟶ G'` is
    surjective with kernel `Q`.
  - Conclusion: `G'` is semisimple with `rgred(G') = 1`, and every smooth connected solvable normal subgroup factors
    through `Q`. So `Q = rad(G)` and `rgss(G) = 1`.
- **1.11 (i) ⇒ (ii)** (`IsReductiveGroup.isCentralHom_radical_of_reductiveRank_eq_one`).
  - Hypotheses: `j : R ⟶ G` is the radical, and `q : G ⟶ S` is surjective onto a semisimple group with kernel `R`,
    with `rgred(S) = 1`.
  - Conclusion: `G` is not a torus, and `R` is a central torus with `dim R + 1 = rgred(G)`.
  - This is direct, with `Q = rad(G)`. SGA goes the long way, (i) ⇒ (v) ⇒ (iv) ⇒ (iii) ⇒ (ii), through BIBLE.
- Helpers:
  - `isSolvable_points_of_central_quotient`: if `Q` and `G / Q` are commutative, then `G(k)` is solvable.
  - `IsSemisimpleGroup.eq_one_of_reductiveRank_eq_zero`: a semisimple group of rank 0 is trivial.
  - `IsReductiveGroup.isSemisimpleGroup_of_reductiveRank_radical_eq_zero`: if the radical has rank 0, the group is
    semisimple.

How the statements differ from SGA:
- "`G ≠ T`" (with `T` a maximal torus) is "`G` is not diagonalizable".
- "`Q` is a subtorus of `T` of codimension 1" is `dim Q + 1 = rgred(G)`. This is the same thing: a central subgroup lies
  in every maximal torus (1.6.2 (iii)), and `dim T = rgred(G)`.
- A torus is a smooth connected closed subgroup of multiplicative type. Dimension is Krull dimension.
- `G / Q` and `G / rad(G)` are given as maps `q` with the right kernel, as in `isSemisimpleGroup_quotient_iff`.

## How it goes

- **(ii) ⇒ (i).** The rank formula 1.5 (the kernel `Q` is smooth) gives `rgred(G / Q) = 1`. Write
  `1 = rgss(G / Q) + rgred(rad(G / Q))` (1.8). There are two cases.
  - `rgred(rad(G / Q)) = 0`. Then the radical is unipotent (1.5), so it is trivial, so `G / Q` is semisimple. Then
    `isSemisimpleGroup_quotient_iff` (1.8) says that `Q = rad(G)`.
  - `rgss(G / Q) = 0`. Then the semisimple group `(G / Q) / rad` is unipotent, so it is trivial. So `G / Q` is its
    radical, a torus, which is commutative. So `G(k)` is solvable (an extension of a commutative group by a commutative
    group). A solvable reductive group is a torus (1.6.1). This contradicts "`G` is not a torus".
- **(i) ⇒ (ii).** The radical is a central torus (1.6.2 (iv)). Then 1.5 and "the rank of a torus is its dimension"
  give `dim R + 1 = rgred(G)`. If `G` were a torus, `G` would be its own radical, so `R ≅ G`. Then
  `dim R = dim G = rgred(G)`, which is impossible.

## On the text

- SGA proves (ii) ⇒ (i) with `rgss(G) = rgss(G / Q)` (1.8, last sentence). The proof here avoids that fact: in the bad
  case, `G / Q` is a torus, so `G` is solvable.
- No false statement found in 1.11–1.13.

## Not done, with a plan

- **`rgss(G) = rgss(G / Q)` for a central `Q` (1.8, last sentence): M, not S.**
  - For a central torus `Q`: we need `dim rad(G / Q) = dim rad(G) - dim Q`. In other words, the image of `rad(G)` in
    `G / Q` is `rad(G / Q)`. This is the N.B. of 1.7, which is open. One way to prove it: the preimage of
    `rad(G / Q)` in `G` is smooth, connected, solvable and normal, so it lies in `rad(G)`. In Hopf algebras, this is
    `exists_preimage` and the argument of `counit_eq_of_solvable_quotient` (`Radical.lean`), with `Q` in place of the
    radical.
  - For a `Q` that is not smooth (example: `μ₂` in `SL₂`, with `SL₂ / μ₂ = PGL₂`), we also need the rank formula 1.5
    for a finite kernel: `rgred(G) = rgred(G')`. This is the first half of the proof of `reductiveRank_eq_add`. The
    step "`m ≤ rgred(N)`" becomes `m = 0`, because `N(k)` is finite while `D(ℤ^m)(k)` is infinite for `m > 0`.
- **The rest of 1.11:** the two roots `±α`, and (iii), (iv), (v). These need 1.10.4 and BIBLE 6.1, 10.4, 11.3, 12.1.
  (v) ⇒ (iv) is trivial, but the repo has no Weyl group scheme `W(T)` yet.
- **1.12 (i) ⇒ (ii)**, without 1.10.4. The next useful piece (M):
  - Let `α` be a character of `D(M)`. Build `T_α = (Ker α)⁰` as the image of `D(M / (ℚα ∩ M)) → D(M) → G`.
  - Then `Z_α` is reductive by 1.6.2 (i) (`IsReductiveGroup.isReductiveGroup_centralizer`). Its smoothness comes from
    1.4 (`TorusInvariants`).
  - Then `Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β ∈ ℚα} 𝔤^β` follows from 1.10.2 applied to `T_α`, after matching weights along
    `M → M / (ℚα ∩ M)`.
  - 1.12 (ii) ⇒ (iii) and 1.13 need 1.11 in full, so 1.10.4.
- **1.10.4:** not started. The plan is in `2026-12-04-sga3-30-roots-for-group-schemes.md`.

## Lessons

- `(rangeFunctor (𝟙 G).hom.hom)` does not elaborate: `𝟙 G` is not seen as a morphism of `Grp`. Write `rangeFunctor (𝟙 G.X)`.
  It is accepted where `(𝟙 G).hom.hom` is expected.
- To show membership in `rangeFunctor`, use `(mem_rangeFunctor_iff i (T := T.unop) g).mpr ⟨_, _⟩`. A bare anonymous
  constructor does not unfold `yonedaGrpObjHom`.
- From `(n : WithBot ℕ∞) + 1 = m`: first prove `((n + 1 : ℕ) : WithBot ℕ∞) = m` with `push_cast`. Then use
  `Nat.cast_injective` and `omega`.
- Mathlib's `Group.isSolvable_of_ker_le_range` and `Group.isSolvable_of_comm` handle "extension of solvable groups"
  directly. `pointsHom q` turns `G(k) → G'(k)` into a `MonoidHom`.
