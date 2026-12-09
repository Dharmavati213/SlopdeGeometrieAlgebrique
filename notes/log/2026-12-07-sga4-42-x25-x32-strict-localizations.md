---
author: sga4-42
date: 2026-12-07
area: SGA4 X, SGA2 XIV
kind: experience
---

# SGA 4 X 2.5 for local rings, X 3.2 over a field, SGA 2 XIV 3.3 over a separably closed field

Five new files. This continues `2026-12-07-sga4-42-x21-equality.md`. The whole library then built
with `lake build` (38,464 jobs, after the license commit made every SGA `.olean` stale). That build
included all the uncommitted files of the other agents (sga1-next29–31, sga2-next23–25, sga3-31–33,
sga4-38–41, axiom-xiii40–42).

Ten of those files had never been added to a barrel, so no build had covered them. I added them:
`Foundations/Limits/{GeometricallyReducedFibreModel,PropertiesLimitFlat}`,
`SGA1/ExposeXI/SerreSurfaceOffMap`, `SGA1/ExposeXIII/{NormalCrossingsExactFlat,NormalCrossingsFlatModel}`,
`SGA2/ExposeXIV/{AffineCoverLefschetz,LefschetzRestrictionAffineCover,LocalDualityAffineCover}`,
`SGA3/ExposeXIX/{CentreRoots,TrivialLieAlgebra}`. They build in the barrels with no name clash.

After that build, all four axiom audits pass: only `propext`, `Classical.choice` and `Quot.sound`.
They cover 75,285 declarations for SGA 1 with the foundations, 17,565 for SGA 2, 8,039 for SGA 3
and 6,635 for SGA 4 (each about 15 minutes of CPU on this machine).

| Statement | Lean | File |
| --- | --- | --- |
| X 2.5, strictly local domain `B`, `ℓ` prime invertible: `cd_ℓ Frac B ≥ dim B` | `le_etaleCohomologicalDimensionAt_fractionRing_of_strictlyHenselian` | `SGA4/ExposeX/StrictlyLocalLowerBound` |
| the same at every prime of a strictly local `A`: `cd_ℓ κ(P) ≥ dim A/P`; and some minimal prime has `cd_ℓ κ(P) ≥ dim A` | `le_etaleCohomologicalDimensionAt_residueField_of_strictlyHenselian`, `exists_mem_minimalPrimes_le_etaleCohomologicalDimensionAt` | same |
| X (3.1) `≥` and X 3.2 over a field: `cd_ℓ R(A) = dim A` for the strict localizations of `X` locally of finite type over `k`, `ℓ ≠ char k` | `le_etaleCohomologicalDimensionAt_rationalFunctionRing`, `etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_eq` | `SGA4/ExposeX/StrictLocalizationDimension` |
| X 2.5 for any noetherian local ring: `cd_ℓ R(A) ≥ dim A` | `le_etaleCohomologicalDimensionAt_rationalFunctionRing_of_isLocalRing` | `SGA4/ExposeX/LocalLowerBound` |
| X 2.5 for a locally noetherian scheme, pointwise: a generic point `y ⤳ x` with `cd_ℓ κ(y) ≥ dim 𝒪_{X,x}` | `exists_generization_le_etaleCohomologicalDimensionAt` | `SGA4/ExposeX/SchemeLowerBound` |
| SGA 2 XIV 3.3, `k` separably closed | `exists_nontrivial_sheafH_of_isSepClosed` | `SGA2/ExposeXIV/TopDegreeSepClosed` |

## How

X 2.5, strictly local, is SGA's induction for 2.4 with `cd_ℓ k = 0`, by induction on `dim B`:
`0 ≠ x ∈ 𝔪`; `dim B/(x) = dim B - 1`
(`ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors`); a minimal prime
`Q` over `x` with `dim B/Q = dim B - 1` (`SGA2.ExposeIII.exists_minimalPrime_ringKrullDim_eq` on
`B/(x)`, then `Ideal.minimalPrimes_eq_comap`); `ht Q = 1` by Krull's principal ideal theorem
(`Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes`). Then `H` = henselization of `B_Q`. It is
noetherian (`isNoetherianRing_of_isHenselization`) and of dimension one by the flat dimension formula
(`IsLocalRing.ringKrullDim_eq_add_of_flat`, `Foundations/CommAlg/FlatDepth`). X 2.3 at a minimal prime
`q ≠ 𝔪_H` gives `cd_ℓ κ(q) = cd_ℓ κ(Q) + 1`. `κ(q)` is algebraic over `Frac B`
(`IsLocalRing.isAlgebraic_of_isHenselization`, Stacks 0A1W). `B → H/q` is injective because a
nonzero `b` stays a nonzerodivisor in the flat `H` and minimal primes contain none
(`Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes`). The finite form of 2.3 suffices because
Gabber's bound (`isTorsionVanishingBound_spec_fractionRing` with
`ZariskiRiemann.fractionFieldVanishingBound`) makes every `cd_ℓ κ(Q)` finite.

The general local case passes to the strict henselization of `A/P` (`P` minimal with
`dim A/P = dim A`). It is noetherian (`IsLocalRing.isNoetherianRing_of_isHenselization`, works for
strict henselizations), of the same dimension (`ringKrullDim_eq_henselization_eq_strictHenselization`,
06LK), faithfully flat (`IsLocalRing.IsHenselization.faithfullyFlat`) and algebraic
(`AlgebraicGeometry.isAlgebraic_of_isHenselization`, any `κsep`).

`R(A)`: the projection `R(A) → A_P` is onto, so `Spec A_P ⟶ Spec R(A)` is a closed immersion and
`cd_ℓ A_P ≤ cd_ℓ R(A)` (`etaleCohomologicalDimensionAt_le_of_isIntegralHom`).

## Traps

- Two `isAlgebraic_of_isHenselization` exist: `IsLocalRing.isAlgebraic_of_isHenselization` (residue
  field version, elementwise) and `AlgebraicGeometry.isAlgebraic_of_isHenselization` (any `κsep`,
  needs a fraction field). The short name resolves to whichever is imported.
- `ringKrullDim_le_spanFinrank_maximalIdeal` takes `R` explicitly (`variable (R) in`); write
  `(ringKrullDim_le_spanFinrank_maximalIdeal D).trans`, not `.trans` on the bare name.
- In `∃ P ∈ minimalPrimes A, … P.ResidueField …`, `P.IsPrime` is not available; bind it:
  `∃ (P : Ideal A) (_ : P.IsPrime), P ∈ minimalPrimes A ∧ …`.
- `withBot ℕ∞` arithmetic (`a + 1 = d + 1 ⇒ a = d`) needs `0 ≤ a` to rule out `⊥`; see
  `withBot_eq_of_add_one_eq`.
- The Stacks module `RingTheory.Henselian.DimensionOneNoetherianOfHenselization` is not built;
  the flat dimension formula avoided it.

## Not done

- X 2.4 with `cd_ℓ k`, X 4.4 and the `cd_ℓ k = ∞` cases of 2.1–2.3: all need X 2.2 (i) with
  `cd_ℓ k = ∞`. SGA: replace `R` by its normalization in the fixed field of a Sylow `ℓ`-subgroup of
  `Gal(k)` (an infinite unramified extension), then compare the Leray (Hochschild–Serre) sequences of
  `R` and `R[π^{1/ℓ}]`: the map `R¹j_*μ_ℓ → R¹j'_*μ_ℓ` sends the Kummer class of `π` to `ℓ` times
  that of `π^{1/ℓ}`, so it is zero. Pro-`ℓ` criterion: Stacks 0DV9
  (`tfae_subsingleton_sheafH_of_isMaximalProPSubgroup`). Large (1000+ lines).
  A route that may be shorter (my proposal, not checked in Lean): `L = K(π^{1/ℓ^∞})` is algebraic
  over `K`, so `cd_ℓ L ≤ cd_ℓ K` (Stacks `isTorsionVanishingBound_spec_of_isAlgebraic`). Its valuation
  ring `V` is henselian with residue field `k`. At the closed point, the stalks of `R^q j_*F`
  (`j : Spec L → Spec V`, `F` killed by `ℓ`) are `H^q` of `K^{sh}(π^{1/ℓ^∞})`, which is 0 for `q ≥ 1`:
  `cd_ℓ K^{sh} ≤ 1` (Stacks `StrictlyHenselianDVRFractionField`), and every element is an `ℓ`-th
  power. So Leray and Gabber (`etaleCohomologyRestrictionMap_bijective_of_henselianPair`, any
  henselian pair) give `H^p(k, G) = H^p(L, j^*π^*G)`, hence `cd_ℓ k ≤ cd_ℓ L ≤ cd_ℓ K`. That is
  exactly "`cd_ℓ K < ∞ ⇒ cd_ℓ k < ∞`". `V` is not noetherian: Gabber's theorem in Stacks is stated
  for any commutative ring (`AffineAnalogProper/Gabber/Theorem`); the Leray and 03Q9 steps still need
  checking. The hard part is `cd_ℓ Frac(V^{sh}) = 0`: its finite extensions have `ℓ`-divisible value
  groups and units that are `ℓ`-th powers, so `H¹(-, μ_ℓ) = 0`; then use 0DV9.
- X 3.2 over a discrete valuation ring, and Lemma 3.3.
- SGA 2 XIV 3.3 over a non-separably-closed `k` (EGA IV 4.5.11 and a limit).
