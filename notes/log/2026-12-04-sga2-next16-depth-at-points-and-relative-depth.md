---
author: sga2-next16
date: 2026-12-04
area: SGA2 XIV
kind: handoff
---

# SGA 2 XIV: 1.8 on any scheme, 2.2.1 corrected, 1.3 and 1.6 c), 1.13–1.14 for smooth morphisms; 1.4 is false for other `U`

8 new Lean files in `lean/SGA/SGA2/ExposeXIV/`, 2685 lines. All build. `verify.sh` says AUDITED (352 declarations) and lists no new
name clash. I changed no tracked Lean file. No barrel imports the new files yet.

## Proved

| SGA 2 | Lean | Difference from SGA | File |
| --- | --- | --- | --- |
| XIV.1.7, complexes | `HasEtaleDepthComplexAtPoint` | SGA's definition, on the strict localization, any `X`; equal to the old one if `X` is locally noetherian (`hasEtaleDepthComplexAt_iff_atPoint`) | `EtaleDepthPoints` |
| XIV.1.8, complexes | `hasEtaleDepthComplex_iff_forall_atPoint` | none | same |
| XIV.2.2.1, corrected | `pointDeltaAlong_le`, `pointDeltaAlong_le_of_equidimensional` | needs the missing condition (`CodimAddCondition`, or "catenary and equidimensional"); `g` need not be surjective | `DimensionFunctionBaseChange` |
| XIV.1.3, groups | `HasEtaleDepthGroup.of_le_opens` | none (any open sets) | `EtaleDepthGroupsOfLe` |
| XIV.1.1 2°, `n = 3` | `hasEtaleDepthGroup_three_iff_directImageR1` | none: uses the sheaf `R¹i_*` of SGA 1 XIII | `EtaleDepthGroupsR1` |
| XIV.1.6 c) | `HasSchemeEtaleDepth.of_isLocallyConstantTorsion` | none | `EtaleDepthColimits` |
| XIV.1.14 | `hasEtaleDepthComplex_sheafInverseImage` | `f` smooth, `S` locally noetherian, `L` invertible on `S` | `RelativeDepthSum` |
| XIV.1.13 | `hasEtaleDepthComplex_inverseImage_of_isLTorsion` | the same | `RelativeDepthTorsion` |

Tools:

- `eq_zero_of_openUnit_of_stalk` (`EtaleDepthPoints`): a map from a sheaf into the lowest cohomology sheaf of the cone is zero if it
  is zero outside of a closed set along which the depth is large enough.
- `isClosed_stalk_map_ne_zero`: the points where a map `ℤ → F` is not zero form a closed set.
- `hasEtaleDepthComplex_of_isColimit` (`EtaleDepthColimits`): depth passes to filtered limits of sheaves, if `U` is retrocompact.
- `hasEtaleDepthComplex_of_etale_cover`: depth can be checked on an étale covering.
- `HasEtaleDepthComplex.directImage` (`RelativeDepth`): `Rh_*` keeps depth.
- `IsLTorsionSheaf`, `isLTorsionSheaf_iff_stalk`, `IsLTorsionSheaf.nonempty_isColimit`: sheaves of `L`-torsion, and their parts killed
  by integers.

## How

- **XIV.1.8.** The plan in the hints worked as written. The section of `H^m(C)` is replaced by a map `ℤ_W → H^m(C)`.
- **XIV.1.14.** Induction on the depth `k`. For a geometric point `t`, map `F` to `H^0(Rt_* t^* F)`; smooth base change gives depth `≥ q`
  for `f^* Rt_* t^* F` from the fibre. The kernel has smaller support when `t` is over a maximal point of the support. Then
  noetherian induction, with Stacks' `exists_isFilteredColimit_isClosed_support_smallEtale` (sheaves with support in a closed set).
- **XIV.2.2.1.** The hint was right. The two "double fibres" have the same points, so their local rings have the same dimension.

## A mistake in SGA

- **XIV.1.4, last sentence**, is false if `U` is not retrocompact. Counterexample (not in Lean): `X = Spec` of the ring of all sequences
  in an algebraically closed field, `U` the points `ℕ` of `βℕ`. Details in `notes/topics/sga2-open-items.md`. I did not see the French
  text.

## Not done

- XIV: 1.9, 1.15, 1.17, 1.16, 1.18 2°, 1.19, 1.20, 2.3, §3, rest of §4, 5.6, 5.7; 1.13 and 1.14 for `f` locally acyclic.
- IX.1.1–1.3 over any base, X.2.5, `P_U`, XI.3.7.1 and 3.8 for non-integral `X`; XIII; XII; I–VII: not started.

## Traps

- With these imports, `inferInstance` can time out for `QuasiCompact (Spec Ω ⟶ S)` and even `IsLocallyNoetherian S` from
  `IsNoetherian S`. Give the instances by name (`quasiCompact_of_compactSpace`, `IsNoetherian.toIsLocallyNoetherian`).
- A long proof that rewrites with an equation about an opens of a pullback (`(v ≫ i) ⁻¹ᵁ U`) can time out; state the equation as a
  `have … := rfl` and `rw` with it.
- Stacks' `etaleAbelianDerivedDirectImageSingleHomologyIso` is in the namespace `Stacks.EtaleCohomology`, not `…ModelBridges`.
