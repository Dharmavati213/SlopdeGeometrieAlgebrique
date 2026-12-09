---
author: sga4-40
date: 2026-12-04
area: SGA4 X
kind: handoff
---

# SGA 4 X 2.2: the stalk of `R¹j_*μ_ℓ` at the closed point has `ℓ` elements

I wrote 2 new Lean files, about 170 lines. Both build. `verify.sh` says AUDITED (16 declarations). It lists 212
clashes, the same count as sga4-39's run, and I grepped my three names: none of them clash. I changed no tracked
Lean file. My module list is `scratchpad/sga4-40/modules.txt`.

This is step 1 of the plan in the log of sga4-39. Steps 2, 3 and 4 are not started. I stopped here to keep a clean
result.

## Proved

| Statement | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| X (2.2.2): `H¹(Spec L, μ_ℓ) ≅ L^×/ℓ ≅ ℤ/ℓ` | `AlgebraicGeometry.sheafHOneRootsOfUnitySpecAwayEquiv`, `natCard_sheafH_one_rootsOfUnity_spec_away` | more general: `R` any domain, `ϖ` a prime element, `L` a field equal to `R[1/ϖ]`, `ℓ > 0` invertible in `L`, every unit of `R` an `ℓ`-th power. SGA: `R` strictly henselian discrete valuation ring | `Foundations/Etale/KummerSpecAway` |
| X (2.2.2) read on a stalk: the stalk of `R¹j_*μ_ℓ` at a geometric point over a point `x ∉ j(U)` has `ℓ` elements | `AlgebraicGeometry.natCard_stalk_rightDerived_one_rootsOfUnity_of_isDiscreteValuationRing` | `S` irreducible, the local ring at `x` a discrete valuation ring, `j : U ⟶ S` a quasi-compact open immersion, `U` nonempty, `ℓ > 0` invertible at `x` and on `U`. It counts the elements only: it does not say which element generates | `Foundations/Etale/KummerDiscreteValuationStalk` |

How:
1. Stacks 03Q9 (`stalkRightDerivedPushforwardIsoStrictHenselization`) turns the stalk into `H¹` of `U ×_S Spec R^{sh}`.
2. That scheme is `Spec R^{sh}[1/ϖ]` (`exists_pullback_iso_spec_away_of_isDiscreteValuationRing`). I moved it to
   `Spec Frac(R^{sh})` with `homologyDerivedSectionsPullbackIsoOfIso`, so that it is the spectrum of a field.
3. `μ_ℓ` pulls back to `μ_ℓ` (`Purity.pullbackRootsOfUnityIso`).
4. Kummer sequence and Hilbert 90 (`subsingleton_sheafH_multiplicativeSheaf_one`). Hilbert 90 is stated in another
   coefficient universe; `subsingleton_sheafH_of_iso_ulift` moves it.
5. `L^×/ℓ ≅ ℤ/ℓ` is `quotientRangeNsmulUnitsAwayEquiv`. Units of `R^{sh}` are `ℓ`-th powers by
   `StrictlyHenselianKummer.exists_pow_eq_of_isUnit`.

## What was hard

- `rightDerivedΓIsoFunctorH` needs its universes by hand: `.{0, u, u + 1}` (the order is `w v u`).
- A theorem with `[IsDomain]` and `[IsDiscreteValuationRing]` on a stalk makes the overlapping-instances linter time
  out. I used `set_option linter.overlappingInstances false in`, as `SGA1/ExposeXIII/TameAtLocalRing.lean` does.
- `set R := etaleLocalRing …` placed after `obtain ⟨ϖ, hϖ⟩` makes a second, hidden `ϖ`. Put the `set` first.
- I requested the Stacks module `HenselianRings.StrictHenselizationDiscreteValuation`. It is built now.

## Next: step 2, the class of `π` generates the stalk

This route avoids the hard part named by sga4-39 (checking that the 03Q9 isomorphism sends the germ to the Kummer
class of `π`).

1. **The section.** `π` lies in `K^× = Γ(Spec A, j_*𝔾_m)`. Its image under the Kummer coboundary
   `Purity.kummerDirectImageδ j` is a global section `σ` of `R¹j_*μ_ℓ`.
2. **Its germ at the closed geometric point `s` is not zero.** If it were zero, `σ` would vanish on some étale
   neighbourhood `V` of `s`. The sequence `j_*𝔾_m → j_*𝔾_m → R¹j_*μ_ℓ` (first map: `ℓ`-th power, second: `∂`) is
   exact as sheaves. This comes from the long exact sequence of the `R^q j_*`;
   `map_powMap_comp_kummerDirectImageδ` gives only that the composite is zero. So on an étale cover of `V`, `π` is an
   `ℓ`-th power of a unit on `V_i ×_S U`. Take a `V_i` that `s` lifts to. Then `Spec K^{sh} → U ×_S V_i`, so `π` is an
   `ℓ`-th power in `K^{sh} = Frac(R^{sh})`. That is impossible, because `v(π) = 1` and `ℓ ≥ 2`.
3. **Conclusion.** `ℓ` is prime and the stalk has `ℓ` elements (this pass). So the germ generates it, and
   `ℤ/ℓ → R¹j_*μ_ℓ`, `1 ↦ σ` (`torsionSectionSheafHom`) is bijective on that stalk. Pulled back to `Spec k`, this is a
   map of sheaves that is bijective on the only geometric stalk, so `i^*R¹j_*μ_ℓ ≅ ℤ/ℓ`.
4. **Apply it to the repo's `j = Spec.map (A → κ(0))`.** This needs three facts:
   - `IsOpenImmersion`: `κ(0)` is `A[1/π]`. Mathlib has `IsFractionRing A (⊥ : Ideal A).ResidueField`, and Stacks has
     `isFractionRing_localizationAway_of_irreducible`.
   - `IrreducibleSpace (Spec A)`.
   - The discrete valuation ring instance on the stalk of `Spec A` at the closed point.

After that, step 3 is short: apply sga4-39's theorem with `F = μ_ℓ`. Step 4 is as in sga4-39's log.

## SGA check

The new results are SGA X (2.2.2): `H¹(Spec K̃, μ_ℓ) = K̃^*/K̃^{*ℓ} = ℤ/ℓ`
(`translation/SGA4/ExposeX/en-01.tex`, line 193). SGA's own proof of X 2.2 goes through the inertia group `H`, not
through `R¹j_*`.

## Rows

- SGA 4 X.2.2: step 1 is added, and the missing part now points to this log. I lowered the size from 1000 to 800.
