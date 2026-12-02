---
author: axiom-xiv120
date: 2026-12-02
area: SGA2 XIV, SGA1 XIII §5, Foundations
kind: experience
---

# SGA 2 XIV 1.20 (finite étale form) over a normal base, and XIII.5.5 reduced to codimension one

All new declarations build; axioms propext, choice, Quot.sound. Nothing is in a barrel yet.

## Proved

`lean/SGA/Foundations/Etale/PurityRegularMorphism.lean` (new, imports only Stacks):
- `AlgebraicGeometry.essSurj_finiteEtaleBaseChange_of_flat_of_isGeometricallyRegular`: XIV 1.20
  in the form XIII.5.5 uses. `f : X ⟶ S`, `X` noetherian, `U ⊆ X` open. At each `x ∉ U`: `𝒪_{S,f x}`
  normal, `𝒪_{S,f x} → 𝒪_{X,x}` flat with geometrically regular closed fibre, fibre dimension `≥ 1`
  (`≥ 2` if `dim 𝒪_{S,f x} = 0`). Conclusion: `FÉt_X → FÉt_U` essentially surjective. It covers
  all covers, not only those of degree prime to `p`.
- Local cases, through `hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed`:
  - `dim A ≤ 1`: `A` is regular (Serre 031S), so `B` is regular (031E) and 0BMA applies.
  - `dim A ≥ 2`: `depth ≥ 2`, then 07NQ (instance transport needed), 00ON and 0EYC.
  - `hasPurity_atPrime_of_flat_of_isGeometricallyRegular` is the same at a prime `P` of an
    `O`-algebra.
- `Algebra.etale_of_hasPurity_of_isNormalRing`: purity in ring form. It goes through Stacks 0BM9
  (`NormalPurity.globalSections_isEquivalence_normalFiniteEtaleAwayAlgebra`) and 0BLK, with
  `etale_specMap_restrict_puncturedSpectrum_of_isEtaleAt`.
- `Algebra.etale_of_forall_height_le_one_of_hasPurity`: the 0BMB induction with purity as input.

`lean/SGA/SGA1/ExposeXIII/RelativeAbhyankarNormal.lean` (new):
- `etale_integralClosure_of_forall_isEtaleAt_of_hasPurity` and
  `exists_etale_of_forall_isEtaleAt_of_hasPurity`: the 5.2 purity step for a noetherian normal
  domain with purity at the height `≥ 2` primes of `V(t)`.
- `exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_hasPurity` and `..._of_flat`: XIII.5.5 in
  ring form over a normal `A`.
- `exists_etale_kummerAlgebra_of_ringChar_eq_of_flat`: the same with the `nᵢ` found, in equal
  characteristic.

Edited `ExposeXIII/AbhyankarPurity.lean`. The codim-1 input now holds for a noetherian normal
domain with `(fᵢ)` distinct nonzero primes and `A'` a domain:
`isEtaleAt_integralClosure_of_isTamelyRamifiedAlong_of_isPrime`. Its proof used regularity only in
five lines. The old theorem is a corollary with an unchanged signature, and its dependents build.
I also edited the docstring of `ExposeXIII/RelativeAbhyankar.lean`.

## What is missing for `RelativeAbhyankarOver S` with `S` normal

1. `A' = 𝒪^{sh}_{X,x̄}[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` must be a normal domain, flat with geometrically regular
   closed fibres over `𝒪_{S,s}` at its primes in `V(∏ fᵢ)` of height `≥ 2`, with fibre dimension
   `≥ 1` there. Route: `O → K₀ = 𝒪_{X,x}[T]/(T^n - f)` is formally smooth, which is XIII.5.4 over a
   general base and needs `(fᵢ) : X → 𝔸^I_S` smooth at `x` (a Jacobian or fibrewise-flatness
   argument). `𝒪_{X,x} → 𝒪^{sh}` is formally étale (Stacks `Algebra.FormallyEtale.colimit`, after
   matching the repo's `DirectLimit`). Then base change, localization and discrete FS ⇒ adic FS
   ⇒ 07NQ. Estimate 800–1000 lines.
2. `𝒪^{sh}` must be a normal domain with the `(fᵢ)` distinct primes: a colimit of normal rings
   (Stacks has the lemma) plus quotients of the strict henselization.
3. Tameness on `A_(fᵢ)` from the geometric fibres over the maximal points: abh4's item 1 (char `p`).
   In residue characteristic `0` it is automatic, but `isTamelyRamifiedAlong_of_charZero` still
   asks a regular `A`. Generalizing it is short (`isDiscreteValuationRing_localization_span_singleton`).
4. Mixed characteristic: the `nᵢ` prime to `p` (TAME-8).
5. The conversion to `ExposeV.FEt` at a geometric point: copy the second half of
   `exists_fEt_kummerAlgebra_of_isTamelyRamifiedAlong`.

`TameRamificationAtMaximalPointsStatement` and `TameBaseChangeStatement` quantify over every `S`, so
they do not follow.

## Lessons

- 07NQ's TFAE puts `f.toAlgebra` on `B`. To use it with an existing `[Algebra A B]`, prove
  `∀ I J, I = J → P J → P I`, then apply it to `Algebra.algebra_ext`. `rw`/`▸` fail because the
  `IsLocalHom` instance depends on the algebra.
- In `theorem Algebra.foo`, `Etale` resolves to `Algebra.Etale`; write `AlgebraicGeometry.Etale`.
- `Stacks.Divisors.puncturedSpectrum` is `export Stacks (puncturedSpectrum)`: the same constant.
