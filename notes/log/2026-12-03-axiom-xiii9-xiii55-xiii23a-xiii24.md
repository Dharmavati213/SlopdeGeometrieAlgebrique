---
author: axiom-xiii9
date: 2026-12-03
area: SGA1 XIII §2, §5, Foundations/CommAlg
kind: handoff
---

# XIII 5.5 (existence) over every base, 2.3 a), 2.4 1) for sheaves of sets, 5.6 for coverings

16 new files, about 4900 lines. No existing file was edited and no barrel imports them yet. I found no
false statement in these items.

## Proved, for every base `S`

1. **5.5 (existence)**: `relativeAbhyankarStatement` (`RelativeAbhyankarGeneral`).
2. **2.3 a)**: `tameRamificationAtMaximalPointsStatement` (`TameMaximalPoints`).
3. **2.4 1) for sheaves of sets**, both cases: `tameBaseChangeStatement` (`TameBaseChange`).
4. **5.6 for coverings**: `isTamelyRamifiedCovering_iff_exists_kummer` (`TameStrictlyLocal`). A covering of
   `Ū` is tame if and only if it is trivial over some Kummer covering. The group is not computed.

## How it works

- 5.5. `ModelsEventuallyTame` is bypassed, not proved. It asks for tameness over local rings `Λ` whose
  coordinates have nothing to do with the model, and I do not know whether that holds.
  `ModelIsTameOver` asks it only for the local rings of the model, and that is enough.
- Tameness can be checked after **any** extension of the ground field, `k → K` with `K` perfect
  (`isTameAtLocalRing_localization_of_groundField`). So there is no limit argument. Steps: `k` to its
  perfect closure in `K` is radicial (known); then `K` over the perfect closure is separable, and
  tameness descends along a residue extension which is separable but not algebraic
  (`IsTameAlgebra.of_baseChange_of_formallySmooth`, new).
- The local ring of `A ⊗_O K` at a point minimal over `aⱼ` is a discrete valuation ring. This uses only that
  it is weakly étale over `K[t,u]_(tⱼ)`: an ideal `J ≠ D` with `D/J` flat over the base is zero
  (`Algebra.WeaklyEtale.ideal_eq_bot_of_flat`).
- `HasModel` hides the coordinates `h_k`. Trick: make the `h_k` units (replace `h_k` by `h_k + 1`), then
  treat them like the `tᵢ`. The old theorems then keep track of them (`exists_model_of_hasModel_sum`).
- 2.3 a). 5.5 makes `V` trivial after adjoining roots. Over `K ⊇ Ω` algebraically closed, adjoining
  `nᵢ`-th roots gives a degree prime to `p` (`exists_splitting_kummer`). So the covering is tame
  (`isTameAlgebra_of_hasSections_kummer`).
- 2.4 1) b). If `V` is trivial over a connected covering `K` of `P`, and `K ×_P P'` is connected, then
  `V(P) = V(P')` (`existsUnique_section_of_connected_cover`). Here `K` is the Kummer covering.

## Not done

1. 5.6: the group `π₁^tame(Ū) ≅ ∏ ℤ_ℓ(1)^{I(x)}`. About 400 lines: the Kummer covering is Galois with group
   `∏ μ_{nᵢ}`; then use `tameKernel` (`CurveFundamentalGroup`) and `isTamelyRamifiedCovering_iff_exists_kummer`.
2. 5.7, second assertion: torsors under `ḡ^*G`. For `G` finite constant it follows from 5.6 (about 150
   lines). For `G` constructible it needs SGA 4 IX 2.14, which SGA 1 may not import.
3. 2.4 1) for groups, 2.4 2), 2.5–2.11, 1.4 in dimension 1 for groups.
4. No other row of `sga1-open-items.md` was started.

## Lean lessons

- Some Stacks module declares a root type `X`: write `Polynomial.X` in full.
- With `Algebra P A` in scope, `A ⊗[O] K` and `FractionRing E` already are `P`-algebras. A second
  instance by hand breaks `IsScalarTower`.
- State lemmas about the spectrum of a strict localization for `A : CommRingCat`, not for a type `A`.
- Give a proof about several tensor products as separate lemmas over abstract rings; one long proof
  times out at the end.
