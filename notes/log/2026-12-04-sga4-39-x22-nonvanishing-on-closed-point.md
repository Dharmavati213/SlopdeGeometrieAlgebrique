---
author: sga4-39
date: 2026-12-04
area: SGA4 X, SGA2 XIV
kind: handoff
---

# SGA 4 X 2.2: the missing nonvanishing can be read on the closed point; a plan for the rest

I wrote 1 new Lean file, 67 lines. It builds. `verify.sh` says AUDITED (1 declaration), and no clash is mine (the
212 listed clashes are old). I changed no tracked Lean file. My module list is `scratchpad/sga4-39/modules.txt`.
I ran out of context before X 2.2 was finished, so X 2.1 (positive transcendence degree) and XVI 3.5 existence were
not started.

## Proved

| Statement | Lean | How it differs from SGA | File |
| --- | --- | --- | --- |
| X 2.2 `≥`, up to one nonvanishing on `Spec k`: if `cd_ℓ k = c` and some `F` on `Spec K`, killed by `ℓ^m`, has `H^c(Spec k, i^*R¹j_*F) ≠ 0`, then `cd_ℓ K ≥ c + 1` | `le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one` | the nonvanishing is a hypothesis; `A` any noetherian henselian local domain of dimension `≤ 1`; `ℓ` invertible in `A` | `SGA4/ExposeX/HenselianLowerBoundClosedPoint` |

How: `R¹j_*F` is killed by `ℓ^m`, so it is a torsion sheaf. Gabber's theorem (Stacks
`etaleCohomologyRestrictionMap_bijective_of_henselianPair`, with `henselianPair_maximalIdeal`) says that restriction
to the closed point is bijective on its cohomology. Then apply `le_etaleCohomologicalDimensionAt_of_nontrivial_rightDerived_one`
(sga2-next22). This is step 1 of sga2-next22's plan for step 4.

## What Stacks already has for the rest

I found these while planning. None of them was used yet.

- **The class of a divisor.** `Stacks.EtaleCohomology.Purity.kummerDivisorSection` (`Purity/KummerDivisorSection`) is a
  global section `s` of `R¹j_*μ_N`, for any closed immersion `Z ⟶ U` with local equations and `j` the open
  complement. On `Spec A` take the local equation `π`. The map `ℤ/N ⟶ R¹j_*μ_N`, `1 ↦ s`, is
  `torsionSectionSheafHom` (`Purity/KummerGeneratorSheaf`).
- **That `s` generates the stalks.** Stacks proves this only for an étale divisor of a smooth relative curve over a
  field: `isIsoStalksOver_torsionSectionSheafHom_kummerDivisorSection_standard` (`Purity/KummerDivisorSectionGeneratorStalks`).
  `natCard_stalk_rightDerived_one_rootsOfUnity` (`Purity/AffineLineStalkCount`) counts the stalk for `𝔾_m ⊆ 𝔸¹_k`.
- **The stalk as cohomology, as an isomorphism** (not only as a vanishing criterion):
  `Stacks.EtaleCohomology.stalkHigherDirectImageIsoStrictHenselization` (Stacks 03Q9,
  `Colimits/DerivedPushforwardStalkStrictHenselization`).
- **The base change is a field.** `AlgebraicGeometry.exists_pullback_iso_spec_away_of_isDiscreteValuationRing` and
  `isFractionRing_localizationAway_of_irreducible` (`Trace/PuncturedDiscreteValuationSpectrum`):
  `Spec K ×_X Spec 𝒪^{sh} = Spec 𝒪^{sh}[1/ϖ]`, the fraction field of the strict henselization. The strict henselization is a
  discrete valuation ring: `isDomain_and_isDiscreteValuationRing_etaleLocalRing` (`HenselianRings/StrictHenselizationDiscreteValuation`).
  The `j_*` case is done in `exists_directImageStalkIso_localizationAway` (`ProperBaseChange/StrictHenselizationPuncturedStalk`); copy it for `R^q`.

## Plan for the rest of step 4 (A a henselian discrete valuation ring, `ℓ` prime and invertible)

1. The stalk of `R¹j_*μ_ℓ` at the closed geometric point has `ℓ` elements. It is `H¹(K^{sh}, μ_ℓ)` (03Q9 and the base
   change above). By Kummer theory and Hilbert 90 this is `K^{sh*}/ℓ`. That group is `ℤ/ℓ`: units of a strictly henselian
   ring are `ℓ`-th powers, and the valuation gives the rest. About 300 lines.
2. The germ of `s` there is not zero. Then `ℤ/ℓ ⟶ R¹j_*μ_ℓ` is bijective on that stalk (both sides have `ℓ` elements). So
   `i^*R¹j_*μ_ℓ ≅ ℤ/ℓ` on `Spec k` (a map of sheaves on `Spec k` that is bijective on the one geometric stalk is an
   isomorphism). This is the hard step: it needs the 03Q9 iso to send the germ of `s` to the Kummer class of `π`.
   One could also adapt Stacks' proof for smooth curves.
3. With `F = μ_ℓ` (killed by `ℓ`) and my theorem: if `H^c(k, ℤ/ℓ) ≠ 0`, then `cd_ℓ K ≥ c + 1`.
4. Choose a finite separable `L/k` with `H^c(L, ℤ/ℓ) ≠ 0`: `SGA.Foundations.TopDegree.exists_nontrivial_sheafH_constantSheaf`
   when `c ≥ 1`, and `nontrivial_sheafH_zero_constantSheaf` when `c = 0`. Lift `L` to the finite étale local `A`-algebra
   `A_L`. It is a henselian discrete valuation ring with residue field `L`, and its fraction field is finite separable over
   `K`. We have `cd_ℓ L = c` and `cd_ℓ Frac(A_L) = cd_ℓ K` (both by `etaleCohomologicalDimensionAt_spec_eq_of_isSeparable`;
   if `cd_ℓ K = ∞` there is nothing to prove). Apply step 3 to `A_L`.

Step 4 needs no compatibility of sheaves with base change: only `ℤ/ℓ` on `Spec L` is moved. That is why it is better to
show that `i^*R¹j_*μ_ℓ` is constant (step 2) than to show only that it is nonzero.

## Not done

- X 2.2 step 4 itself (steps 1, 2 and 4 of the plan above); X 2.2 when `cd_ℓ k = ∞`.
- X 2.1 for positive transcendence degree. It waits for X 2.2 `≥`. I looked for a shortcut through Stacks' purity
  on `𝔸¹_F` (which is proved). It gives `H^{c+1}(𝔾_{m,F}, μ_ℓ) ≠ 0`, but that is about a scheme, not about the field
  `F(x)`. Moving it to the field needs base change of `R¹j_*` along a limit of étale maps, so I dropped it.
- XVI 3.5 existence: not started. sga4-38's plan (steps (b), (a), (c)) is unchanged.

## Rows

- SGA 4 X.2.2: my theorem is added. The missing part now names the plan above. The size (1000) is unchanged.
- SGA 2 XIV 3.2, 3.3: the first part of step 4 is noted.
- I checked X 2.1 and X 2.2 against `translation/SGA4/ExposeX/en-01.tex`. SGA's X 2.2 (i) asks only `ℓ ≠ char k`. It does
  not ask `cd_ℓ k < ∞`, so the case `cd_ℓ k = ∞` belongs to (i). The row already says so.
