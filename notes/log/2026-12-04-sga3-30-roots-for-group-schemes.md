---
author: sga3-30
date: 2026-12-04
area: SGA3 XIX, Foundations/GroupScheme
kind: experience
---

# SGA 3 XIX 1.10 for XIX's group schemes, and `dim G - rgred G = Σ dim 𝔤^α`

4 new files, about 930 lines. No existing Lean file was edited. Module list: `scratchpad/sga3-30/modules.txt`.
`verify.sh` passes: built, untracked, gap-free, AUDITED (77 declarations), no clashes of mine.

## Done

1. **XIX 1.10.1–1.10.2 for `G : Grp (Over (Spec R))`** (`ExposeXIX/RootDecomposition`).
   - `weightSubgroup j α` is SGA's `𝔤^α`, defined from `G` and a homomorphism `j : D(M) ⟶ G` only: `X` with
     `Ad(j(t)) X = α(t) X` for every point `t` of `D(M)`, after every base change. No Hopf algebra is chosen.
   - `mem_weightSubgroup_iff`: under `Lie(G) ≃ Der_R(C, R)` (`lieTransport`, from `G ≅ Spec C`), `𝔤^α` is the Hopf weight space
     of sga3-29.
   - 1.10.1 (`isInternal_weightSubgroup_and_finite`): affine `G` of finite type over a noetherian ring.
   - 1.10.2 (`mem_weightSubgroup_one_iff`): any `G`, any subgroup `K : SubgroupSections` whose points are those of `j(D(M))`.
   - `exists_rootDecomposition`: both, for a torus `K` of an affine group of finite type over an algebraically closed field.
2. **`dim Lie(G) = dim G`** for a smooth connected affine group over a field.
   - Algebra (`Foundations/GroupScheme/LieDimension`, `HopfTangent.finrank_pointDerivations_eq_ringKrullDim`): a smooth Hopf
     algebra `C` over a field that is a domain has `dim Der(C, k) = dim C`.
   - Group form: `topologicalKrullDim_eq_finrank` (`ExposeXIX/RootSpaceDimension`).
3. **`dim G = dim 𝔤^0 + Σ_{α ∈ R} dim 𝔤^α`** for any `j : D(M) ⟶ G`, `G` smooth connected affine over any field
   (`topologicalKrullDim_eq_finrank_add_sum`).
4. **`dim 𝔤^0 = rgred G`** for reductive `G` and a maximal torus (`exists_finrank_weightSpace_one`, `ExposeXIX/RootSpaceZero`).
   So `dim G - rgred G = Σ_{α ∈ R} dim 𝔤^α` (`topologicalKrullDim_eq_reductiveRank_add_sum`).

How the statements differ from SGA:
- SGA takes a smooth connected group over an algebraically closed field, not necessarily affine. Here `G` is affine.
- 1.10.1 and 1.10.2 need neither smoothness nor connectedness, and `T = D(M)` is any diagonalizable group mapping to `G`.
- `𝔤^α` is an additive subgroup of `Lie(G)(Spec R)`. Its dimension is measured as the dimension of the matching Hopf weight space
  (the two correspond under `lieTransport`, which is additive and bijective).
- `dim G` is `topologicalKrullDim G.X.left`, as in `TorusDimension`.

## How it goes

- **Transport.** `lieTransport eG` is `Lie.mapEquiv` along `G ≅ Spec C`, then `lieEquiv`, then `pointDerivationsBase`. The adjoint
  action and the restriction along `Z ⟶ Spec R` become `D ↦ g * D * g⁻¹` and `D ↦ res ∘ D` (`lieEquiv_conj`,
  `lieEquiv_dualRestrict`). Then the proof of sga3-29's 1.10.2 works again: test on the universal point of `D(M)`.
- **1.10.2** is II 5.2.3 (ii) (`LieCentralizer.mem_centralizer_iff`) after matching XII's `centralizerSections` with the
  `SubgroupFunctor` centralizer (`mem_centralizerSections_iff`).
- **`dim Der(C, k) = dim C`.** Let `I` be the augmentation ideal and `L = C_I`.
  - `I/I² → 𝔪/𝔪²` is bijective (`toLocalCotangent_bijective`). Onto: `a/s ≡ ε(s)⁻¹ a` modulo `𝔪²`. One to one: `I²` is primary,
    because its radical `I` is maximal.
  - `L` is regular (Stacks: a smooth algebra over a field is regular), so `dim 𝔪/𝔪² = dim L`.
  - `dim L = dim C` (Stacks 00P0, a domain of finite type over a field).
  - `Der(C, k)` is the dual of `I/I²` (`pointDerivationsEquivCotangent`).
- **`dim 𝔤^0 = rgred G`.** XII's `exists_torusSections_mono` gives `j : D(ℤ ^ r) ⟶ G`, one to one on points, with image `K`.
  - `D ↦ D ∘ ψ` maps `Lie(D(ℤ ^ r))` into `Der(C, k)`. On Lie algebras this is `Lie.mapHom j` (`lieEquiv_mapHom`).
  - It is one to one because `j` is.
  - Its image is `𝔤^0`: `𝔤^0 = Lie(Centr K)` (1.10.2), and `Centr K = K` (1.6.2 (ii), `IsReductiveGroup.centralizer_eq`). A point of
    `K` over the dual numbers comes from `D(ℤ ^ r)`, and it lies over `1` because `j` is one to one.
  - `dim Lie(D(ℤ ^ r)) = r` by item 2 and `ringKrullDim_torusChar`. And `r = rgred G` by `hasRankAt_of_maximal`.

## On the text

- XIX 1.10.2 cites II 5.2.3 (i). The statement used is II 5.2.3 (ii). Checked against `translation/SGA3/ExposeII/en-07.tex`:
  (i) is about normalizers, (ii) about centralizers. This is a wrong cross-reference, not a false statement. It is in the
  open-items row.
- No false statement found in XIX 1.10.

## Not done, with a plan

**1.10.4 (`R = -R`, `dim 𝔤^α = 1`, so `Card R = dim G - rgred G`): well over 1500 lines, so only a plan.**
- What mathlib has:
  - `RootPairing` and `RootSystem` (abstract).
  - `LieModule.genWeightSpace` and `LieAlgebra.IsKilling` with `Weights/RootSystem`: the root system of a Lie algebra with
    nondegenerate Killing form, over a field of characteristic 0.
  - This does not help in characteristic `p`, where `Lie(G)` of a reductive group need not be semisimple
    (example: `Lie(SL₂)` in characteristic 2 is nilpotent). Even in characteristic 0 it needs "`Lie(G)` is semisimple for
    semisimple `G`", which is not in the repo.
- What the repo has of BIBLE:
  - Lie–Kolchin and Borel's fixed point theorem for closed sets of a projective space (`SolvableGroups`).
  - Nothing of BIBLE 10–13: no Borel subgroups as group schemes, no `G/B`, no singular tori.
- Route, with sizes:
  - (a) Borel subgroups exist, and `G/B` is a projective variety (needs quotients `G/H` for non-normal `H`, beyond VI_A's affine
    quotients). L–XL, 2000+.
  - (b) Semisimple rank 1: `G/B ≅ P¹`, then `G → PGL₂`, so `dim G = rgred G + 2` and the two roots are `±α` (BIBLE 11–13). XL.
  - (c) The general case, through singular tori `Q = (Ker α)⁰`:
    - `Centr(Q)` is reductive (1.6.2 (i), done);
    - its Lie algebra is the sum of `𝔤^β` over the `β` trivial on `Q` (1.10.2 for `Q`, done in this form);
    - `Centr(Q)/Q` has semisimple rank 1.
    M, about 500 lines once (a) and (b) are there.

**1.11–1.13 and XX §1: not started.**
- 1.11 (v) ⇒ (iv) is trivial.
- 1.11 (ii) ⇒ (i) and "`Q = rad(G)`" need only 1.7 and 1.8 (done) and `rgss(G) = rgss(G/Q)` for central `Q` (open, S). Next step,
  S–M.
- (iv) ⇒ (iii) needs BIBLE 6.1. (iii) ⇒ (ii) needs 1.10.4 and BIBLE 10.4.
- 1.12, 1.13 and XX §1 need 1.11.

## Lessons

- `show (yonedaGrpObj X).obj (op Z) from x` (with `x : Z ⟶ X`) makes terms whose type is right only after unfolding. `rw` then
  fails with "motive is not type correct". Use small defs `asPoint` / `ofPoint` to move between `Z ⟶ X` and points.
- `Lie.mapEquiv (yonedaGrp.mapIso e)` does not find `ConditionE`: its type mentions `yonedaGrp.obj G`. Give the iso the type
  `yonedaGrpObj G.X ≅ yonedaGrpObj _` (`yonedaIsoSpec`).
- A `rfl` through `Lie.mapHom pointsIso.hom (Lie.mapHom (yonedaGrp.map v) Y)` timed out. Split it into rfl lemmas
  (`ringMap_pointsIso`, `ofPoint_yonedaMap`) and `erw`.
- `exists_finrank_weightSpace_one` needs `maxHeartbeats 1000000`.
- `IsLocalization.mk'_surjective` gives `∃ x : R × M`. Destructure it as `⟨⟨a, s⟩, h⟩`.
- `Submodule.IsPrimary.mem_or_mem` gives the radical of `colon I Set.univ`. Rewrite with `Submodule.colon_univ`.
- Stacks names: `Stacks.RingTheory.SmoothDescent.isRegularRing_of_smooth`, `IsRegularRing.isRegularLocalRing_of_isLocalization`,
  and `ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg` (root namespace).
