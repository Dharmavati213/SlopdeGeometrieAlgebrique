---
author: sga3-14
date: 2026-12-03
area: SGA3 XI XII
kind: experience
---

# SGA 3: the end of XI in part; XII 1–3 (maximal tori, Weyl groups, Cartan subgroups) and 4.1–4.3

19 new files, 5,068 lines: 1 in `lean/SGA/Foundations/Limits/`, 4 in `ExposeXI/`, 14 in `ExposeXII/`. No existing Lean file was edited.
Open items: `notes/topics/sga3-open-items.md`.

## Done

- **XI 2.2 bis, 5.5 bis, 5.10.** And a Lean proof that **XI 3.12 a)** is false as printed: for `𝔾ₘ` the scheme is not quasi-compact, so it is not affine.
- **XII 1**: 1.2–1.4, 1.7 a)–d), 1.8–1.10, 1.12–1.15, 1.17.
- **XII 2**: 2.3, and 2.1 for the orders of the groups.
- **XII 3**: 3.1–3.4. Cartan subgroups are closed, as in SGA's proof of 3.2.
- **XII 4**: 4.1–4.3.

Borel's theorem is the hypothesis `MaximalToriConjugateStatement`. Each docstring says if it is used.

## How it goes

- A subgroup is a subgroup functor (`SubgroupSections`), as in XI 4.1. Its type at a point is `HasTypeAt`. Types are unique, locally constant, and stable
  under base change (`SubgroupTypes`). Most later proofs use only this, and the scheme of XI 4.1.
- **Ranks without Borel.** The reductive rank is the largest rank of a subtorus of the geometric fibre. The nilpotent rank is the smallest dimension of the
  centralizer of a subtorus. The sets in 1.7 a) are images of open sets under the smooth map of XI 4.1. So 1.7 a) needs no étale localization. With Borel, the
  ranks are SGA's.
- **A bound for the ranks.** `k[G]` has `d` generators, so a subtorus has rank at most `d`: look at its tangent vectors (`exists_rank_bound_of_field`).
- **1.14 and 4.3.** Take the image of the product of the two groups (IX 6.8). On the geometric fibres it is the given group. So the types agree, and the
  groups are equal (`eq_of_le_of_hasTypeAt`).
- **3.2.** A maximal torus of a Cartan subgroup `C` is central in `C` (IX 5.6 b)). So `C` lies in its centralizer. Both are smooth, and equal on the fibres.
  `exists_opens_factor` (`FibreCriterion`) gives equality.
- **Base change.** `pullSubgroup` sends subgroups of `G_{S'}` to subgroups of `G`. `BaseChange` shows that it keeps types, maximal tori and centralizers.

## Lessons

- `sSup` and `sInf` in `ℕ` are good for ranks: they are reached if the set is bounded and not empty.
- The letter `γ` is a notation after `open MonObj`. Do not use it as a name.
- In `rw`, the points `leftPoints G f x` and `y ≫ h.hom.hom` have types which are equal only by definition. Use `exact` with `.trans` instead.
- XII 2.3 needs "`T` maximal". The counterexample is in the open items.

## Left, easiest first

1. XII 1.16: needs a second hypothesis (a maximal torus of a connected nilpotent group is central). XII 1.6 (example).
2. XI 4.4. X 3.2 is not needed: split `K₀` over a finite étale covering `P` of `Spec A`, lift the homomorphisms `D(M) ⟶ G` step by step (X 2.1), use IX 7.1
   over `P`, and descend with `isSheaf_multSubgroupFunctor`.
3. XI 3.12 a) in the corrected form. XI 5.9 (open subgroup of `Aut(H)`).
4. XII 2.2 for groups (extend the points of `W` to an étale neighbourhood); then 2.1 in full. XII 4.4, 4.5.
5. Not started from the task list: XI 4.3, 4.6, 3.6, 3.9; VIII 5.7–5.8, 4.3, 1.5 b), §7; IX 2.3 b), 2.6, 2.11 (i), 3.6 bis (b), 4.1–4.7; X 2.3, 2.4 (i), 3–5;
   VI_A and VI_B rest; XIII 1–3; XIV 1–2; XVII 3–4; VII_A; III; XXI 6–7.
