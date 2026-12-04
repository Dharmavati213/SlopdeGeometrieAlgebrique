---
author: sga3-27
date: 2026-12-04
area: SGA3 XIX, IX, Foundations/CommAlg
kind: experience
---

# SGA 3 XIX: 1.4 over a base, tori are smooth and connected, 2.8 for a torus, weight spaces

4 new files, about 440 lines. No existing Lean file was edited. Module list: `scratchpad/sga3-27/modules.txt`.
`verify.sh` passes: built, untracked, gap-free, AUDITED (31 declarations), no clashes.

## Done

- **A torus is smooth** (`ExposeXIX/TorusFibres`, `IsTorus.smooth`), over any base. Smoothness is local for the fpqc topology,
  and `D(ℤ ^ r)` is smooth.
- **A torus is connected over every field** (`IsTorus.connectedSpace_pullback`): for every field `k` and every `Spec k ⟶ S`, the
  base change is connected. So the fibres are connected (`IsTorus.connectedSpace_fibre`), and so is a torus over a field
  (`IsTorus.connectedSpace_left`).
- **XIX 1.4 over a field, without extra conditions** (`connectedSpace_invariants_of_isTorus`). sga3-26's version asked for a smooth
  connected torus.
- **XIX 1.4 (i) and (ii) over any base, as SGA states them** (`ExposeXIX/InvariantsBaseChange`):
  - `exists_invariants_of_isTorus`: `H^Q` is a smooth closed subgroup; if `H` is affine with connected fibres, so is `H^Q`;
  - `hasConnectedGeometricFibres_invariants`: the geometric fibres are connected too.
  - The tool: the base change of an action (`actionBaseChange`). The invariants commute with base change (`rangeFunctor_baseChange`).
- **XIX 2.8 for a torus** (`ExposeXIX/TorusCentralizerBase`, `IsReductive.exists_centralizer`). Let `G` be a reductive `S`-group and `K`
  a subtorus. The centralizer of `K` is a closed subgroup scheme, and it is reductive.
- **Weight spaces** (`Foundations/CommAlg/ComoduleWeights`), for a comodule over `R[Γ]` and any ring `R`:
  - each weight space is a direct summand;
  - so it is projective, or finite, when the module is;
  - a finite module has only finitely many weights.
  This is the module part of the lemma in XIX 3.1.

## How it goes

- Torus connected over `k`. The torus has type `ℤ ^ r` at the image point: it is `D_K(ℤ ^ r)` over some field `K`. Take a field `L`
  over both `k` and `K` (a point of `Spec K ×_S Spec k`). Then `Q_L ≅ D_L(ℤ ^ r)` is connected, because `L[ℤ ^ r]` is a domain. And
  `Q_L` maps onto `Q_k`.
- 1.4 over a base. A point of `H_{S'}` over an `S'`-scheme `X` is a point of `H` over `X`. Let `Q_{S'}` act through this
  identification. A point is invariant under `Q_{S'}` iff it is invariant under `Q`. The hard direction turns an `S`-scheme `W` over `X`
  into an `S'`-scheme. This is the trick inside XII `pullSubgroup_centralizerSections`. Then apply the field case on each geometric fibre.
- 2.8. Take the centralizer from XI 5.3 (`exists_centralizerScheme`). On a geometric fibre `q`, push the torus to `G_Ω`
  (`pushSubgroup`). Check equalities of subgroups after `pullSubgroup` (it is injective). Then 1.6.2 (i) over `Ω` finishes.

## On the text

- No false statement found in XIX 1.4, 2.8 or the lemma in 3.1.
- I 4.7.3 over `Spec R` was already in the repo (`Comodule.gradingEquiv`, `isInternal_weight`). I 4.7.2 (an action on `W(M)` is a
  comodule) is `AffOver.comoduleEquiv`.

## Lessons

- `((GroupScheme.baseChange f).obj H).X` and `(Over.pullback f).obj H.X` are equal by definition, but `rw` does not see it. A lemma
  that mentions `h ≫ x` must say which one it means: write `(h ≫ x : T' ⟶ ((GroupScheme.baseChange f).obj A).X)`. Otherwise `rw`
  reports "motive is not type correct" or finds no match.
- `MorphismProperty.of_isPullback (sq : IsPullback f' g' g f) (hg : P g)` proves `P g'`, the second map. For a base change of a
  morphism `t`, pass `isPullback_pullback_map_left q t.hom.hom` itself, not `.flip`.

## Left, easiest first

1. XIX 3.1 lemma as functors: `W(F)^α = W(F^α)` over `Spec R`, from `AffOver.comoduleEquiv` and `Comodule.weight`. Then any base, by
   fpqc descent. S–M.
2. XIX 2.8 for a maximal torus: `Centr(T) = T` over a base. Both are smooth, with equal geometric fibres (1.6.2 (ii)). This needs a
   fibrewise criterion for isomorphisms of flat groups. S–M.
3. XIX 1.10: the adjoint action of `T` on `Lie(G)` as a comodule; then 1.10.1 and 1.10.2 (II 5.2.3). M. The `±α` symmetry and
   `Card(R) = dim G - rgred G` (1.10.4) need BIBLE 12–13. L.
4. XIX 1.11–1.13, XX §1, XXII §1: groups of semisimple rank one. L each. Not started.
