---
author: sga1-43
date: 2026-12-07
area: SGA 3 II 5.3.3, SGA 3 XXI (root data)
kind: experience
---

# SGA 3: small open items in II and XXI

After SGA 1 XI.3's map `f` (log `2026-12-07-sga1-43-xi3-serre-map.md`), I took S-sized rows of
`notes/topics/sga3-open-items.md`. Everything below builds and uses only the three standard axioms.

| SGA | Statement | Declaration | File |
| --- | --- | --- | --- |
| II 5.3.3 | `Centr_G(K) ⊂ Centr_G(Lie(K))`, `Norm_G(K) ⊂ Norm_G(Lie(K))` for the adjoint action | `centralizer_le_centralizer_lieImage`, `normalizer_le_normalizer_lieImage` (with `LinearAction.normalizer`, `lieImage`, `mem_lieImage_iff`) | `SGA3/ExposeII/CentralizerInclusions.lean` |
| XXI 2.1.1 | `α = k β ⇒ α^* = k⁻¹ β^*`, as `a α = b β ⇒ b α^* = a β^*` | `smul_coroot_eq_of_smul_root_eq` | `SGA3/ExposeXXI/ProportionalCoroots.lean` |
| XXI 2.1.2 | rank one: types `A₁`, `A₁'` with their coroots | `range_root_coroot_of_semisimpleRank_eq_one` | same |
| XXI 2.1.7 | not reduced ⇒ `ind(R)^* ≠ ind(R^*)` | `coroot_image_indivisible_ne` | same |
| XXI 3.1.11 | `ℓ(β)` divides `a_α ℓ(α)` (stronger than SGA, for mathlib's bases) | `rootForm_dvd_coeff_mul`, from `rootForm_mul_coeff` | same |
| XXI 3.2.12, 3.2.4 | `𝒫(Δ^*) = 𝒫(Δ)^*`; `R₊^*` is a positive system of `𝓡^*` | `isPos_flip_iff`, `positive_flip`, `IsPositiveSystem.flip` | same |
| XXI 3.2.16 | simple roots added one at a time through positive roots, in `ord_Δ(α)` steps | `exists_simple_partial_sums`, `height_eq_length` | `PositiveRootReduction.lean` |
| XXI 3.2.7 | a total order on `Γ₀(R)` gives a positive system | `isPositiveSystem_of_linearOrder` | `PositiveRootReduction.lean` |
| XXI 3.3.3, 3.3.4, 3.3.9 | lower a positive root to a simple one by simple reflections, staying positive; an ordering of `Γ₀(R)` gives a positive system | `exists_reflection_height_lt`, `exists_list_reflections`, `isPositiveSystem_of_order` | `SGA3/ExposeXXI/PositiveRootReduction.lean` |
| XXI 3.1.2 | a root that is a sum of roots is reached by partial sums that are roots | `exists_partial_sums` | `PositiveRootReduction.lean` |
| XXI 3.1.8 | `Δ` is a basis of `Γ₀(R)`, `Card Δ = rgss` | `rootLatticeBasis`, `card_support_eq_semisimpleRank` | `SGA3/ExposeXXI/BaseLattice.lean` |
| XXI 3.2.10 | `α ≠ β` simple, `q α + q' β ∈ R ⇒ q q' ≥ 0` | `mul_nonneg_of_smul_root_eq` | same |
| XXI 3.4.6 | `R ∩ (ℚ·Δ') = R ∩ (ℤ·Δ')` for `Δ'` in a base | `mem_rootsOf_iff` | same |
| XXI 4.0 | the half-sums `ρ` in rank 2 (from 3.5.1 and two linear equations) | `two_rho_eq`, `two_rho_A₁A₁`, `two_rho_A₂`, `two_rho_B₂`, `two_rho_G₂` | `SGA3/ExposeXXI/RankTwoHalfSums.lean` |
| XXI 3.6.1 | the chamber of independent real linear forms is a maximal convex subset of the complement of their hyperplanes | `maximal_formChamber`, `formChamber_nonempty` | `SGA3/ExposeXXI/ChamberOfForms.lean` |
| XXI 3.6.5 (closure), 6.1.3 (chambers) | `C̄ = {fᵢ ≥ 0}`; `C' ↦ (ᵗf ⊗ ℝ)⁻¹(C')` is a bijection of Weyl chambers | `closure_formChamber`; `preimage_chamber`, `existsUnique_chamber_preimage` | `ChamberOfForms.lean`, `ChamberCorrespondence.lean` |
| XXI 6.4.2 | `W(𝓡 × 𝓡') ≃ W(𝓡) × W(𝓡')` | `reflectionGroup_prodDatum`, `reflectionGroupProdEquiv` | `SGA3/ExposeXXI/ProductWeylGroup.lean` |
| XXI 6.7.3–6.7.7 | `Aut^s(𝓡)` (by 6.7.4's criterion), Weyl group inside it, `Aut^s = W ⋊ E^s_Δ` (reduced), "fixes every root ⇒ identity", finite | `autS`, `reflection_mem_autS`, `eq_one_of_mem_autS`, `finite_autS` | `SGA3/ExposeXXI/SemisimpleAutomorphisms.lean` |
| XXI 7.2.8, 7.2.9 | `(u(α), β) = (u(β), α)`; `(u(x), y)` symmetric, positive definite on `Γ₀(R)` | `toLinearMap_longHom_comm`, `toLinearMap_longHom_symm`, `toLinearMap_longHom_self_pos` | `SGA3/ExposeXXI/LongHomForm.lean` |

## Checks

Full `lake build` succeeds (38478 jobs). `CheckSGA3Axioms.lean`: 8135 declarations, `CheckSGA1Axioms.lean`:
75320 (SGA 1 and foundations), only `propext`, `Classical.choice`, `Quot.sound`. The files added after that
run (`ChamberCorrespondence`, and the additions to `PositiveRootReduction`, `BaseLattice`, `ChamberOfForms`,
`ProportionalCoroots`) were checked with `#print axioms`, same result.

## What made these quick

- Mathlib's `RootPairing.smul_coroot_eq_of_root_eq_smul` is 2.1.1 with `a = 1`; the general case
  goes through `proportional_cases` (`PairsOfRoots`).
- Mathlib's `RootPairing.rootForm_self_smul_coroot` is SGA's 1.2.1 (10), `ℓ(α) α^* = 2 p(α)`. With
  `p` linear and `linearIndepOn_finset_iff` on the simple coroots it gives
  `ℓ(β) c_α = a_α ℓ(α)` (`rootForm_mul_coeff`), which gives both 3.1.11 and 3.2.12.
- `positive b` in `SimpleRoots` is `{i | b.IsPos i}`, so mathlib's `height` lemmas apply directly
  (`height_add_zsmul`, `height_one_of_mem_support`, `IsPos.exists_mem_support_pos_pairingIn`).

## Traps

- `Module.Free ℤ M` does not give `IsAddTorsionFree M` by instance search. Use
  `have : IsAddTorsionFree M := .of_isTorsionFree ℤ M`.
- `RootPairing.Base` is not imported by `PairsOfRoots`; import `SimpleRoots`.
- `P.RootForm` needs `[Fintype ι]` in the statement; inside proofs over `[Finite ι]` use
  `have := Fintype.ofFinite ι`.
- For `RootDatum` (over `ℤ`), `P.pairingIn ℤ i j = P.pairing i j` needs
  `algebraMap_pairingIn` and `Algebra.algebraMap_self_apply` (`pairingIn_int_eq`).
- In SGA 3 II, `lieImage K` must be written `lieImage (O := O) K`, or the `SquareZero ?O` instance
  problem is stuck.

## Left in XXI (S each, from the table)

3.1.5 as a list of equivalent conditions against mathlib's `Base`; 3.6.3–3.6.7 (walls, faces);
4.1–4.3; 6.4 for `n` factors; 6.5.5–6.5.11; 6.6.6–6.6.12;
6.7.8; 7.2.4; 7.5.2, 7.5.3; the groups `E_Δ`.
