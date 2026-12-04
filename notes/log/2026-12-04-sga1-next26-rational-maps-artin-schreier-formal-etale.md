---
author: sga1-next26
date: 2026-12-04
area: SGA 1 X.3.3 (text), X.1.10, I.8.4 (remark), XI.3, XII.5.0
kind: handoff
---

# SGA 1: X.3.3 counterexample, X.1.10 exact rule, remark after I.8.4

3 new Lean files, 695 lines, 91 declarations. All three build and pass `verify.sh` (AUDITED; 207
clashes, the same count as before my files). Module list: `scratchpad/sga1-next26/modules.txt`.

## Proved

| Item | Main theorem | File |
| --- | --- | --- |
| X.3.3 (text), "`π₁` is a functor": false | `exists_ringKrullDim_le_one_not_mem_domain_comp` | `ExposeX/RationalMapComposition` |
| X.1.10, the exact rule | `nonempty_algEquiv_artinSchreierCovering_iff` | `ExposeX/ArtinSchreierIsomorphism` |
| I.8.4, remark after it | `FormalEtale.isEquivalence_toZero` | `ExposeI/FormalEtale` |

How the Lean statements differ from SGA:

- **X.3.3 (text).** SGA says that the regular schemes, with the dominant rational maps defined
  outside codimension 2, form a category. These maps do not compose. The Lean counterexample
  works over any field `k` and uses mathlib's `RationalMap.comp` and `RationalMap.domain`:
  - `f : 𝔸² ⟶ 𝔸²`, `(x, y) ↦ (x, xy)`, is dominant;
  - `g : 𝔸² ⇢ 𝔸² ∖ {0}` is the identity. It is dominant and defined outside the origin, where the
    local ring has dimension `≥ 2`;
  - both schemes are integral and regular;
  - `g ∘ f` is defined exactly on `D(x)` (`domain_comp_toPuncturedPlane`), so it is not defined at
    the generic point of `x = 0`, where the local ring has dimension `≤ 1`.

  "Codimension" means the dimension of the local ring, as in `RationalMapFunctor`. The general
  lemma is `domain_comp_openPartialMap`: for `X` reduced, `Y` separated and `f` dominant, the map
  `X ⇢ V` made of `f` and the identity of an open `V` is defined exactly on `f⁻¹(V)`.
- **X.1.10.** Over any field `k` of characteristic `p` (SGA: algebraically closed),
  `x^p - x = c t` and `x^p - x = c' t` are isomorphic over `k[t]` if and only if `c' = j c` for some
  `j ≠ 0` with `j^p = j`. So "pairwise non-isomorphic" holds for `p = 2`
  (`artinSchreierCovering_pairwise_of_two`) and fails for every odd `p`.
- **I.8.4, remark.** The formal scheme is any sequence of surjective closed immersions
  `X₀ ⟶ X₁ ⟶ ⋯` (SGA: the `Xₙ` of a locally noetherian formal scheme). An étale formal scheme is a
  compatible system of étale `Xₙ`-schemes, as in SGA's discussion after I.8.4. No other
  difference.

## How the proofs go

- **X.3.3.** If a representative `h` of `g ∘ f` is defined at `x`, then `h` and `f` agree on a
  dense open set. `X` is reduced and `𝔸²` is separated, so `h = f` on the whole domain of `h`
  (`ext_of_isDominant_of_isSeparated`). So `f(x)` lies in `V`. Three facts about the plane:
  - `f` maps the prime `(x)` to the origin: `constantCoeff ∘ f = constantCoeff`;
  - `(x)` has height `≤ 1` (Krull's principal ideal theorem);
  - the origin has height `≥ 2`: `0 < (x) < (x, y)`.

  `f` is dominant because its ring map is injective: it is `mapDomain` of the injective map
  `(a, b) ↦ (a + b, b)` on exponents.
- **X.1.10.** For `c ≠ 0`, the covering is the line `k[x]`, with `t = c⁻¹ (x^p - x)`
  (`coveringEquivLine`). An isomorphism then gives `y ∈ k[x]` with `y^p - y = (c/c') (x^p - x)`.
  Degrees show `y = α x + β`. The coefficients of `x` and `x^p` then give `α = c/c'` and
  `α^p = α` (`pow_eq_self_of_sub_eq`). If exactly one of `c`, `c'` is `0`, one side is a domain and
  the other is not.
- **I.8.4, remark.** Formal: `TowerLimit.isEquivalence_π_zero`, and every step of the tower is an
  equivalence by I.8.3 (`etaleBaseChange_isEquivalence`).

## What was hard

- `AddMonoidAlgebra` is now a structure (`ofCoeff`/`coeff`), not `Finsupp`. Use
  `AddMonoidAlgebra.mapDomain`, `mapDomain_single`, `mapDomain_injective`, not the `Finsupp` ones.
- `Scheme.Hom` applies to points directly (`f x`). `Scheme.Hom.comp_apply` rewrites `(f ≫ g) x`.
  But a term made by `congr($h x)` does not match it; rewrite the goal with `← comp_apply` instead.
- `PartialMap.comp`'s domain is `f.domain.ι ''ᵁ …`. A `rw` on its `hom` breaks the dependent type.
  Use `change` to the explicit form, then `morphismRestrict_ι` and `Scheme.Hom.isoImage_inv_ι_assoc`
  (by `exact`, because `toPartialMap.domain` is `⊤` only up to unfolding).
- In `AdjoinRoot`, `set f := …` makes terms that `AdjoinRoot.liftAlgHom_root` no longer matches.
  Use separate lemmas with the full terms (`scaleHom`, `scaleHom_root`).
- `SGA.SGA1.ExposeX.lineMap` already exists (`ProjectiveLinePoints`); mine is now
  `artinSchreierLineMap`.

## Not done, with plans

- **XI.3** (not started; the plan of sga1-next25 still holds). Each remaining piece needs a new
  construction:
  - **Serre's surface.** Stacks now has much of what the blow-up needs, in
    `StacksFrontier/AlgebraicGeometry/Blowup/`: `RegularSurfaceBlowupGlobal`, `IsoOffCentre`,
    `Proper`, `ExceptionalProjectiveLine`, `isRegular_blowUp_maximalIdeal`. Order:
    1. the point `a` on `V = F/G` (the image of `x = y = 0`) and local parameters `u, v` at `a`,
       with `f = unit · (u/v)ⁿ`;
    2. the blow-up `X₁ ⟶ V` at `a`, and `f` as a morphism `X₁ ⟶ ℙ¹`, from the two charts;
    3. `π₁(X₁) = π₁(V)` by birational invariance (`BirationalInvariance`, X.3.4);
    4. Zariski's example for `X₁ ⟶ ℙ¹`, from `zariskiExample`.

    About 1200 lines.
  - **The projective cone.** Glue the blow-up of the affine cone (`ConeBlowup`) with
    `Proj S[t] ∖ {vertex}` along `Spec S ∖ {vertex}`. The retraction to `V` is `coneRetraction` on
    the first piece and the projection `Proj S[t] ∖ {vertex} ⟶ Proj S` on the second. About 500
    lines. The affine version already gives the counterexample with `f` proper.
- **XII.5.0** (not started). The repo has no irreducible components of analytic spaces and no
  theorem of Remmert on images of finite maps. About 1200 lines, as sga1-next25 says.
- **IV (text at 6.11), the flattening stratification.** Noetherian induction on closed subsets.
  For each closed set, take an irreducible component with its reduced structure, and use
  `exists_nonempty_forall_flatAt` for the pulled-back module. This needs `FlatAt` for the
  inverse image of a module along an immersion. About 300 lines.
- **XI.6.11, the dual.** Not attempted (more than 3000 lines). The plan in the sga1-next25 log
  still holds.

## The "still weaker" table

The table "What is weaker than SGA in I–XII" (in the sga1-next25 log) has no change from my
work. X.1.10 and the remark after I.8.4 were open-items rows, not table entries. In
`notes/topics/sga1-open-items.md`:

- I deleted the I.8.4 row;
- I marked X.1.10 as done (false as printed, exact rule proved);
- I added the Lean counterexample to the X.3.3 row.

I edited no `docs/` file, no barrel and no tracked Lean file. I requested no Stacks module.
