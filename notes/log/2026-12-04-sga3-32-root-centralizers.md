---
author: sga3-32
date: 2026-12-04
area: SGA3 XIX
kind: experience
---

# SGA 3 XIX 1.12 without BIBLE: the tori `T_α`, the groups `Z_α`, and `rgss(Z_α) = 1`

3 new files, about 630 lines, all build. No existing Lean file was edited. Module list: `scratchpad/sga3-32/modules.txt`.
`verify.sh` passes: built, untracked, gap-free, AUDITED (35 declarations), and none of my names clash.

## Done

1. **`ExposeXIX/WeightRestriction`**. This works over any noetherian ring, for any `j : D(M) ⟶ G` and any `π : M →* M'`.
   - `weightSubgroup_le_comp`: `𝔤^β ⊆ 𝔤'^{π β}`, where `𝔤'` is the decomposition for `D(π) ≫ j`.
   - `weightSubgroup_comp_eq`: `𝔤'^{β'} = ⨆_{π β = β'} 𝔤^β`.
   - `mem_weightSubgroup_comp_one_iff`: `Lie(Centr(K)) = ⨆_{π β = 1} 𝔤^β`, for a subgroup `K` whose points are the image of
     `D(π) ≫ j`. This is SGA's formula for `Lie(Z_α)`, in general form.
   - A lattice lemma: `eq_of_le_of_iSup_eq_top`. If the `C i` span, the `B i` are independent, and `C i ≤ B i`, then `B = C`.
2. **`ExposeXIX/RootCentralizers`**. Here `k` is algebraically closed, and `j : D(M) ⟶ G` is one to one on points.
   - `rationalLine α` is `ℚα ∩ M`: the `β` with `β ^ n ∈ ⟨α⟩` for some `n > 0`.
   - `connectedKernel j α` is `T_α`, the image of `D(M / ℚα ∩ M) ⟶ G`. `isTorusSubgroup_connectedKernel`: it is a torus.
   - `toAlgHom_connectedKernel`: `α` is trivial on `T_α`. `connectedKernel_le`: `T_α` lies in `T`.
   - `IsReductiveGroup.exists_reductive_centralizer`: 1.6.2 (i), with the centralizer built (XI 5.3).
   - `IsReductiveGroup.connectedKernel_centralizer`: for reductive `G` and any torus `T`, `Z_α` is a reductive closed subgroup,
     and `Lie(Z_α) = 𝔤^0 ⊕ ⨁_{β ∈ R ∩ ℚα} 𝔤^β`.
3. **`ExposeXIX/RootCentralizerRank`**: `IsReductiveGroup.reductiveRank_semisimple_centralizer_eq_one`. If `T` is maximal and
   `α` is a root, then `rgss(Z_α) = 1`. Here "`T` maximal" means `r = rgred(G)`, and `rgss` is the rank of `Z_α / rad(Z_α)`,
   given as a map `q` with kernel the radical.

How the statements differ from SGA:
- `T_α` is *defined* as `D(M / ℚα ∩ M)`. SGA says "the maximal torus of `Ker α`". The two agree, but that is not proved here.
- `Lie(Z_α)` is "the point over the dual numbers centralizes `T_α`", as in 1.10.2.

## How it goes

- **The Lie algebra.** Every `𝔤^β` sits inside one `𝔤'^{β'}`. The `𝔤^β` span `𝔤`, and the `𝔤'^{β'}` are independent (both by
  1.10.1). So each `𝔤'^{β'}` is the sum of the `𝔤^β` above it. Then 1.10.2 for `D(π) ≫ j` gives `Lie(Z_α)`.
- **`T_α` is a torus.** `M / ℚα ∩ M` has no torsion, so it is `ℤ ^ s` (XII `exists_mulEquiv_torusChar`). Since `π` is onto,
  `D(π)` is one to one on points. Then `hasTypeAt_rangeSections` gives the type.
- **`rgss(Z_α) = 1`.**
  - `T` lies in `Z_α`, so `rgred(Z_α) = r`.
  - `T_α` is central in `Z_α`, smooth and connected, so it lies in the radical (1.6.2 (iv)). So `rgred(rad) ≥ s`.
  - `r ≤ s + 1`. This is linear algebra: `β ↦ (β mod ℚα, β_i)` is one to one from `ℤ ^ r` to `ℤ ^ s × ℤ`, where `α_i ≠ 0`.
  - So `rgss = r - rgred(rad) ≤ 1`, by 1.8.
  - If `rgss = 0`, then `Z_α` is commutative. Then `Lie(Z_α) ⊆ 𝔤^0`. But `0 ≠ 𝔤^α ⊆ Lie(Z_α)`, and `𝔤^α ∩ 𝔤^0 = 0`.
  - No quotient `Z_α / T_α` is needed.

## On the text

- **Wrong reference in XIX 1.12.** The proof cites II 5.2.2 for `Lie(Z_α) = 𝔤^{T_α}`. But II 5.2.2 (translation, ExposeII
  `en-07.tex`) is about invariants of products and good modules. The statement used is II 5.2.3 (ii), the same slip as in
  1.10.2. This is a wrong reference, not a false statement.
- No false statement found in 1.12.

## Not done, with a plan

- **1.12 (ii) ⇒ (i), M–L, no BIBLE.** Let `U = rad^u(G)`.
  - `Lie(U)` is stable under `Ad(T)`, so it is the sum of its pieces `Lie(U) ∩ 𝔤^β`. This needs a projection argument for the
    comodule `𝔤`.
  - `Lie(U) ∩ 𝔤^α ⊆ Lie(U ∩ Z_α) = 0`, by 1.3.1 (`CentralizerUnipotentRadical`) and `Z_α` reductive.
  - Then `dim U = dim Lie(U) = 0` (`topologicalKrullDim_eq_finrank`).
- **1.13 (i) ⇒ (ii), S–M.** We need 1.10.3 (`Centr(G) = ⋂ Ker α`) stated with `weightSubgroup`. Then use
  `IsSemisimpleGroup.isFinite_of_central`.
- **The N.B. of 1.7 and `rgss(G) = rgss(G / Q)` (task piece 2): not started.**
  - In general, the N.B. needs "a semisimple group has no characters", which is BIBLE.
  - For a central torus `Q`, two things are needed. First, the image of `rad(G)` in `G / Q`, as a closed subgroup (closed images:
    VI_A `exists_closedImage`). Second, the preimage of `rad(G / Q)`: it is solvable, because `Q` is central.
  - A finite `Q` (for example `μ₂` in `SL₂`) also needs 1.5 for a kernel that is not smooth.
- **The rest of 1.11, `Lie(Z_α) = 𝔱 ⊕ 𝔤^α ⊕ 𝔤^{-α}`, and 1.12 (ii) ⇔ (iii):** these need 1.10.4 or BIBLE.
- **1.10.4:** still only the plan in `2026-12-04-sga3-30-*`.

## Lessons

- `MonoidAlgebra.algHom_ext` in this mathlib has the `comp singleOneAlgHom` form. Use the repo's
  `ExposeXI.algHom_ext_single` instead.
- `refine eq_of_le_of_iSup_eq_top hB (fun i' ↦ …) ?_ i'` timed out until the family was given: `(C := fun i' ↦ …)`.
- `commute_comp_of_commute (commute_points_specGrp _ _) _` timed out in `whnf`. It worked after giving `H := (specGrp k _).X`
  and the points explicitly.
- Points of `Spec k` are unique: `Subsingleton.elim (α := PrimeSpectrum k) _ _`. Plain `Subsingleton.elim` finds no instance.
- `smooth_specGrp` (`ImageOfTori`) also returns `IsAffineHom`. Keep it, because VI_B `isClosedImmersion_of_mono` needs it.
- `IsDomain k[M / ℚα ∩ M]` comes from mathlib's `AffineMonoid.to_twoUniqueProds` once there is an `IsMulTorsionFree` instance
  (`isMulTorsionFree_rationalLine`).
