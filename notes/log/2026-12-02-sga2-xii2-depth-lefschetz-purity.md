---
author: sga2-xii2
date: 2026-12-02
area: SGA2 XII
kind: experience
---

# SGA 2 XII: 1.4 for every n, 3.6 as stated, 2.2 and 2.4 complete over a field, purity in 4.7 and 4.8

New files only. Nothing existing was edited; nothing is in a barrel yet. All files build, and every
theorem in the table uses only `propext`, `Classical.choice`, `Quot.sound`.

## What is proved

Over a field, `X` is proper with a Stacks-ample `L` (SGA: projective). Names are in
`SGA.SGA2.ExposeXII`.

| SGA | Lean | Difference from SGA |
| --- | --- | --- |
| XII.1.4 (i) ⇔ (ii), all `n` | `depthVanishingStatement` | (i bis) and (iii) not stated |
| XII.2.3, injective for `i ≤ n` | `exists_injective_cohomologyOverFieldMap_unit` | `t` regular means: `t` vanishes at no associated point of `F` |
| XII.2.2, injective for `i ≤ n` | `injective_zeroSchemeComparison` | only the composite `Hⁱ(X,F) → lim Hⁱ(X_m,F_m)`; `i < n` was already there |
| XII.2.4, non-resp. | `faithfulCompletionStatement` | `t` need not be regular |
| XII.3.6 | `picardLefschetz_zeroScheme` | none besides "proper"; `t` regular is assumed as in SGA |
| XII.3.6, depth on `X₀` | `three_le_depth_of_layerCohomologyVanishes` | none besides "proper" |
| `𝒪_{X₀}(-n-1)` is the layer `ℐⁿ⁺¹/ℐⁿ⁺²` | `layerCohomologyVanishes_zeroScheme_iff` | on cohomology |
| XII.4.9 b) | `picardRestrictionsBijective_zeroScheme_of_vanishing`, `exists_forall_layerCohomologyVanishes_zeroScheme` | over a field |
| XII.4.2 | `depth_le_depth_quotient_pow`, `two_le_depth_of_isNormallyFlat` | only these two depth bounds |
| XII.4.5, full faithfulness | `sectionsComplete_of_isNormallyFlat` | depth `≥ 2` is enough; existence half not proved |
| XII.4.6 a) | `isConnected_puncturedSpectrum_of_isNormallyFlat`, `surjective_map_puncturedι` | depth `≥ 2` is enough |
| XII.4.7, pure | `isPure_of_isNormallyFlat` | depth `≥ 2` is enough; parafactorial half not proved |
| XII.4.8, pure | `isPure_stalk_of_flat` | depth `≥ 2` is enough; parafactorial half not proved |

Files in `lean/SGA/SGA2/ExposeXII/`: `DepthVanishingAll`, `DepthVanishingIff`, `LayerCohomology`,
`SectionDepth`, `PicardThickening`, `FaithfulCompletion`, `ComparisonInjective`,
`PuncturedSpectrumComplete`, `NormalFlatnessDepth`, `PurityAscent`, `FlatPurityAscent`,
`NormalFlatnessFundamentalGroup`. In `lean/SGA/Foundations/`: `Dimension/DepthTensorDrop`,
`Cohomology/SectionSupportedAtPoint`.

## Two proofs that are shorter than SGA's

- XII.1.4 needs no duality. (ii) ⇒ (i): Stacks 0FD8 (the case `n = 1`) runs in every degree by
  induction on `n`. (i) ⇒ (ii): if `depth F_x = 0`, every twist has a nonzero section supported at
  `x`; otherwise cut by a section through `x` and use induction.
- XII.4.5 (full faithfulness) needs no Rees algebra and no Exposé IX. The depth gives
  `Γ(U_n, 𝒪) = A/Jⁿ⁺¹`, so the limit is `A`, and it is a retract of `Γ(U, 𝒪)`. Stacks 0EKP does the
  rest. This also gives purity (4.7) without the existence half of 4.5.

## About the statement files

- `ProjectivePicardLefschetzStatement` (in `Picard.lean`) does not assume `t` regular, so it is
  stronger than SGA's XII.3.6. It is not proved. `picardLefschetz_zeroScheme` is SGA's version.
- No SGA statement here turned out to be false. Slip in the text, proof of XII.4.1: "and equally at
  the points of `U₀`" should read "and equally at the points not in `U₀`".

## Traps

- With concrete sheaves such as `ι_*𝒪`, Lean times out when it compares the two copies of the
  category of modules. State lemmas for an arbitrary morphism `u : 𝒪_X ⟶ G`, then specialize.
- Prove "epi" and "equal" for module maps on affine opens (`modules_epi_of_surjective_affine`,
  `modules_hom_ext_affine` in `LayerCohomology`).

## What is left

- XII.4.7 and 4.8, parafactorial, and 4.6 b): needs `H¹(U₀, Jⁿ/Jⁿ⁺¹) = 0` as
  `LayerCohomologyVanishes` on the punctured spectrum (the graded piece is free, so this is
  `H²_𝔪(A/J) = 0`), and `nonempty_iso_of_lef` for one open only. About 300 lines.
- XII.4.5, existence half: with the graded `H¹` finite over `gr_J(A)`, Stacks' adic-limit lemmas
  (0DXC and after) should give it. About 400 lines.
- XII.1.1–1.3: Cohen–Macaulay and equidimensional `ℙʳ_k`, or XII.1.3 through local duality.
- XII.3.1 over a field (0EL5), XII.3.7, XI.3.7.1, XI.3.15: not started.
