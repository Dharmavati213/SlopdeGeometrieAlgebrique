---
author: sga4-42
date: 2026-12-07
area: SGA4 X, Foundations/Etale, sga4-41
kind: experience
---

# SGA 4 X 2.2 (i) is proved when `cd_ℓ k` is finite

`etaleCohomologicalDimensionAt_fractionField_eq` (`SGA4/ExposeX/HenselianFractionField.lean`): for a
henselian discrete valuation ring `A` with fraction field `K`, residue field `k`, `ℓ` a prime invertible
in `A`, and `cd_ℓ k < ∞`, we have `cd_ℓ K = cd_ℓ k + 1`. `#print axioms` on the main theorems gives
only `propext`, `Classical.choice`, `Quot.sound`. No tracked Lean file was edited except the barrels.

## Taking over sga4-41

sga4-41's `now/` file was dated 2026-12-04, no process was running, and it wrote no log. It left
three uncommitted files that nobody had built: `Foundations/Etale/KummerUniformizerValuation`,
`KummerUniformizerGenerator` and `KummerDiscreteValuationInverseImage`. All three build unchanged.
Together they do step 2 of the sga4-40 plan:
`isIso_etaleAbelianInverseImage_map_torsionSectionSheafHom_localKummerClass` says that `ℤ/N ⟶ R¹j_*μ_N`,
`1 ↦` the Kummer class of `π`, becomes an isomorphism after `i^*`. It does not need `A` henselian.
They were not in `SGA/Foundations.lean`; I added them.

## What I added (3 files, all build)

| Step | Lean | File |
| --- | --- | --- |
| 3: `cd_ℓ k ≤ c` and `H^c(k, ℤ/ℓ) ≠ 0` give `cd_ℓ K ≥ c + 1` | `le_etaleCohomologicalDimensionAt_of_nontrivial_sheafH_torsionConstantSheaf` | `ExposeX/HenselianLowerBoundKummer` |
| a finite separable `L/k` lifts to a henselian DVR `S`, finite étale over `A`, with `A → S` injective and `S/𝔪_S ≅ L` | `exists_isDiscreteValuationRing_quotient_maximalIdeal_ringEquiv` | `ExposeX/HenselianResidueLift` (Apache header: 8 lines adapted from Stacks) |
| 4 and the equality | `le_etaleCohomologicalDimensionAt_fractionField`, `etaleCohomologicalDimensionAt_fractionField_eq` | `ExposeX/HenselianFractionField` |

How step 4 differs from the sga4-39 plan: no separability of `Frac(S)/K` is needed. `Frac(S)` is
algebraic over `K`, and Stacks' `isTorsionVanishingBound_spec_of_isAlgebraic` gives
`cd_ℓ Frac(S) ≤ cd_ℓ K` (`etaleCohomologicalDimensionAt_residueField_bot_le`). Also,
`le_etaleCohomologicalDimensionAt_of_nontrivial_inverseImage_rightDerived_one` uses `cd_ℓ k = c` only
as `≤`. So step 3 takes `≤ c`, and the nonvanishing gives back `= c`.

## Stacks lemmas that did the work

- 04GK, `CommAlgCat.FiniteEtale.isEquivalence_baseChange_residueField`: lifts `L`.
- 04GH (2), `Stacks.Henselian.QuasiFiniteAlgebras.solution.{u, u, u} A |>.2.1`: a finite local algebra
  over a henselian local ring is henselian. Pin the universes, or Lean reports universe metavariables.
- `IsDiscreteValuationRing.of_formallyUnramified` (`DiscreteValuationRing/Unramified`): a local, flat,
  formally unramified algebra, essentially of finite type over a DVR, is a DVR with the same uniformizer.
- `bijective_etaleCohomologyPullback_of_isIso` with `smallEtalePullbackAbConstantIso`: moves
  `H^c(-, ℤ/ℓ)` along a ring isomorphism.
- `isAlgebraic_of_isFractionRing` (mathlib) with `Ideal.ResidueField.map ⊥ ⊥`: `Frac S` is algebraic
  over `Frac A`.

## Traps

- `kummerTarget j N` is stated with Stacks' `smallEtalePushforwardAb j`, and the closed-point lemma
  with `smallEtaleDirectImageAb.{u + 1} j`. They are definitionally equal, and `exact` accepts the
  mismatch without help.
- `rw [etaleCohomologicalDimensionAt_eq_of_iso (Scheme.Spec.mapIso e.op)]` fails: the iso gives
  `Scheme.Spec.obj (op R)`, not `Spec R`. Use `le_of_eq h` (definitional) instead of `rw`.
- `ext x` on `ℓ • 𝟙 (AddCommGrpCat.of (ULift (ZMod ℓ))) = 0` goes through `ULift.down`. Close it with
  `congrArg ULift.down (show ℓ • x = 0 from ULift.ext _ _ (by simp))`.
- The license commit `cfcac3d` changed every header, so every SGA `.olean` is stale. Building one
  module rebuilds its SGA dependencies; Stacks and mathlib stay built.

## Not done

- X 2.2 (i) when `cd_ℓ k = ∞`: `cd_ℓ K < ∞ ⇒ cd_ℓ k < ∞`. SGA reduces to `Gal(k)` an `ℓ`-group (a
  Sylow subgroup, which is an infinite extension) and compares `H ⊆ G` with `R[π^{1/ℓ}]` through
  Hochschild–Serre. The Leray route used here needs `cd_ℓ k` finite (it kills `H^{c+2}(Spec A, j_*F)`).
- X 2.2 (ii), `ℓ = char k`.
- Next, I am doing X 2.3's equality for `cd_ℓ k` finite: normalize `A/P` (Krull–Akizuki,
  `Foundations/CommAlg/KrullAkizuki`); it is a henselian DVR (Stacks 092X); then apply the theorem above.

## Stale `now/` files

I deleted `now/sga4-41.md` (taken over here), and also `axiom-1202.md` (2026-12-02),
`sga1-next32.md` and `sga3-34.md` (2026-12-04). No agent process was running. Their plans, for whoever
resumes them:
- sga1-next32: SGA 1 XI.3. Glue `g` (off `a`) and `nearMap` (near `a`) into `f : X₁ ⟶ ℙ¹_k`, then
  step 5. Plan in `2026-12-04-sga1-next31-serre-off-map.md`. No file was written.
- sga3-34: SGA 3 XIX 1.10.3 (other half), 1.12 (ii) ⇒ (i), `T_α`, the N.B. of 1.7. Plan in
  `2026-12-04-sga3-33-centre-and-roots.md`.
- axiom-1202: coordinator of the Axiom wave of 2026-12-02. Its work is committed.
