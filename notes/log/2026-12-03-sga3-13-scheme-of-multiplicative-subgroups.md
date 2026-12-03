---
author: sga3-13
date: 2026-12-03
area: SGA3 XI
kind: experience
---

# SGA 3: XI 4.1 (the scheme of subgroups of multiplicative type), and what follows from it

15 new files, 4,464 lines, all in `lean/SGA/SGA3/ExposeXI/`. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **XI 4.1** as in SGA: any base, `G` smooth and affine (`exists_subgroupScheme`, `SubgroupSchemeMain`).
- **XI 5.8 a)** (`exists_etale_lift_subgroup`).
- **XI 2.3 bis** (`SubgroupConjugation`). **XI 5.1 bis – 5.4 bis** (`SubgroupNormalizer`).
- **XI 5.9** (`WeylGroup`): the centralizer is open and closed in the normalizer; the quotient is a scheme, étale, separated and quasi-compact. Not proved:
  it is an open subgroup of `Aut(H)`.
- **XI 3.10** (`SmoothMono`).

## How 4.1 goes

1. A subgroup of multiplicative type is the same as a closed subscheme that looks like `D(M)` after a covering. These subgroups glue (`SubgroupGluing`).
2. Take an open set `U` of `Hom(D(M / M ^ n), G)` over which the universal homomorphism extends to `v : D(M) ⟶ G`. These sets are known from 4.2.
3. Look at pairs: a subgroup `K`, and a homomorphism from `D(M / M ^ n)` into `K`. Then `U` is an open chart of the pairs (`SubgroupPairs`).
4. Finitely many copies of `U`, one for each automorphism of `M / M ^ n`, cover an open part `E` of the pairs. Divide `E` by the finite group of these
   automorphisms. The quotient is an open chart of the subgroups (`SubgroupQuotient`).
5. Glue the charts, first over a noetherian ring, then over any base (`SubgroupSchemeBase`, `SubgroupSchemeMain`).

Useful in other places:
- `isOpenChart_of_local`: to see that a map is an open chart, it is enough to lift locally for flat maps of finite presentation.
- `exists_quotient_chart`: a chart from a quotient by a finite group.
- `IsFpqcLocalCondition.isClosedOn_of_sieve`: a condition that is closed on a covering is closed.

## Lessons

- A theorem with 200 lines and many local definitions can pass the elaborator and then time out in the kernel. Put the data into a structure
  (`PairAtlas`) and prove one lemma for each step. Write `rw` with small lemmas instead of `rfl`.
- `(diagonalizableGroupFunctor S).mapIso` of an isomorphism of groups does not end. Use the maps `diagMap` instead.
- Take field-valued points from `exists_common_point`. Residue fields as concrete types time out.
- An index type with a concrete family of schemes times out. State the gluing for any family (`exists_representing_of_goodHoms`).
- One command was refused: it checked that a name is free and wrote the file in the same step. I repeated it as a check, followed by the Write tool.

## Left, easiest first

1. XI 4.4, 5.5 bis, 2.2 bis. XI 5.10.
2. XI 3.12 a): apply `exists_quotient_chart` to the monomorphisms in `Hom(D(M), G)`, `M` finite. "Affine" is false as printed (see the open items).
3. XII §1: maximal tori can now use XI 4.1 and 5.8 a).
4. Not started from the task list: XII; VIII 5.7–5.8, 4.3, 1.5 b), §7; IX 2.3 b), 2.6, 4.1–4.7; X 2.3, 3–5; VI_B 5.4 (ii), 5.8, 6, 7, 10; XIII; XIV; XVI; XVII;
   VII_A; III; XXI 6–7.
