---
author: sga3-26
date: 2026-12-04
area: SGA3 XIX, Foundations/GroupScheme, Foundations/CommAlg
kind: experience
---

# SGA 3 XIX: semidirect products, 1.4, 1.3.1 as an equality, and the rank of a torus

5 new files, about 950 lines. No existing Lean file was edited. Module list: `scratchpad/sga3-26/modules.txt`.
`verify.sh` passes (built, untracked, gap-free, AUDITED, no clashes).

## Done

- **Semidirect products** (`Foundations/GroupScheme/SemidirectProduct`, any category with finite products). An action
  `a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X)` gives the group object `a.semidirectGrp` on `H × Q`
  (`GrpObj.ofRepresentableBy` of the existing `PresheafGroupAction.semidirect`). Also: the formulas for products
  (`fstMap_mul`, `sndMap_mul`), the homomorphisms `semidirectInl`, `semidirectInr`, `semidirectProj`, the invariants
  `a.invariants` (I 2.3.2), and the two facts used by 1.4: `h` is invariant iff `(h, 1)` commutes with `Q`.
- **XIX 1.4 (i)**, over any base (`ExposeXIX/TorusInvariants`, `exists_invariants`). `Q` of multiplicative type and smooth
  (SGA: a torus), `H` smooth and separated. Then `H^Q` is a closed subgroup scheme, smooth.
- **XIX 1.4 (ii)**, over an algebraically closed field (`connectedSpace_invariants`). `H` affine, smooth, connected;
  `Q` a torus, asked to be smooth and connected. Then `H^Q` is connected.
- **XIX 1.3.1, as SGA states it** (`ExposeXIX/CentralizerUnipotentRadical`, `exists_unipotentRadical_centralizer`).
  The intersection `rad^u(G) ∩ Centr(K)` itself is a closed subgroup of `Centr(K)`, and it is `rad^u(Centr(K))`.
- **XIX 1.8 in SGA's form** (`ExposeXIX/TorusDimension`). The reductive rank of a torus is its Krull dimension
  (`reductiveRank_eq_topologicalKrullDim`). For reductive `G`: `rgred(G) = rgss(G) + dim(rad(G))`
  (`IsReductiveGroup.exists_semisimple_quotient_dim_radical`). The missing algebra: `k[ℤ ^ r]` has dimension at most `r`
  (`Foundations/CommAlg/LaurentKrullDimension`).

## How it goes

- 1.4 (i). The invariants are an equalizer, so they are closed (VIII 6.5) and locally of finite presentation (the XI lemma
  `locallyOfFinitePresentation_of_equalizer`). Formal smoothness: lift `(h, 1)` inside the centralizer of `Q` in `H ⋊ Q`
  (XI 2.4, `isFormallySmooth_transporter`), then take the first coordinate. This is SGA's retraction argument.
- 1.4 (ii). The centralizer of `Q` in `H ⋊ Q` is connected (XII `connectedSpace_centralizer`). The first coordinate maps
  it onto `H^Q`, with the section `h ↦ (h, 1)`.
- 1.3.1. Write the torus `K` as a homomorphism `ψ : Q ⟶ G` from `D(ℤ ^ r)`. `Q` acts on `R = rad^u(G)` by conjugation
  (`conjAction`). Then `R^Q = R ∩ Centr(K)`, which is smooth and connected by 1.4. It is unipotent and normal in
  `Centr(K)`, so it lies in `rad^u(Centr(K))`. The other inclusion is sga3-25's `exists_fac_of_centralizer`.
- Rank of a torus `R`. A maximal torus of `R` is its own centralizer (1.6.2 (ii)). Every point of `R` centralizes it,
  because `R` is commutative. So the maximal torus is all of `R`, and `R ≅ D(ℤ ^ r)` with `r` the reductive rank.
- `dim k[ℤ ^ r] ≤ r`. It is a quotient of `k[x_1, …, x_r, y] / (y x_1 ⋯ x_r - 1)`. Dividing a domain by a nonzero element
  lowers the dimension by at least one (mathlib).

## On the text

- No false statement found in XIX 1.3–1.8.
- The docstring of `exists_fac_of_le_unipotentRadical` (`ReductiveCentralizers`) says that 1.4 is not proved. That is now
  out of date. The docstring of `CentralizerReductive` still says "the reduced connected part" for 1.3.1; SGA means the
  intersection itself, which `exists_unipotentRadical_centralizer` now proves.
- SGA I numbers: the invariants are I 2.3.2 (not 2.3.3). The semidirect product of group objects is in the text after
  I 2.3.7.

## Lessons

- Do not mark `semidirectGrp` reducible: its object is `H ⊗ Q`, which already has the product group structure. Keep it a
  `def`, and work with `fstMap`, `sndMap`, `liftMap` stated on `a.semidirectGrp.X`. Otherwise `rw` sees two types.
- For points of a `yonedaGrpObj`, state lemmas for plain morphisms `X ⟶ H.X` and finish with `exact` (defeq). `rw` and
  `change` fail on the `GrpCat` carrier types.
- `IsInvariant` as a predicate on morphisms, with `mul`, `inv`, `comp` lemmas, made the subgroup functor a few lines.
- Instance search timed out on `Mono (a ≫ b ≫ c)` with isomorphisms. Give the three `Mono` facts as `have` first.

## Left, easiest first

1. XIX 1.4 (ii) over a base: the invariants commute with base change (the points are the same), then use the field case.
2. XIX 2.8 for a torus over a base: the centralizer of a subtorus of a reductive `S`-group is reductive. Tools:
   `pullSubgroup_centralizerSections`, `pullSubgroup_rangeSections`, `fibreSubgroup` (XII), and 1.6.2 (i) on fibres.
3. XIX 1.10–1.13, XX §1, XXII §1: they need roots (`±α`, root spaces of dimension 1) and groups of semisimple rank 1
   (BIBLE 10–13). Large.
