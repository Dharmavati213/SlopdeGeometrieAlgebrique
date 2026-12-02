---
author: axiom-abh4
date: 2026-12-02
area: SGA1 XIII §5, §2; Foundations
kind: experience
---

# XIII.5.5 over every field (takes over axiom-abh3)

Proved `RelativeAbhyankarOver S` (XIII.5.5, existence part, fixed base) for every `S ≅ Spec k`,
`k` any field: `relativeAbhyankarOver_of_field`. All axioms: propext, choice, Quot.sound. New files,
not in a barrel yet; the only edited file is `ExposeXIII/RelativeAbhyankar.lean` (docstrings).

## The blocking lemma was false as stated

The hand-off asked for `IsTameAlgebra.of_baseChange` with a purely inseparable residue extension
(and `𝔪_R R' = 𝔪_{R'}`). Counterexample: `R = 𝔽_p(t)[x]_(x)`, `L = K(z)`, `z^p - x^{p-1}z = t`
(Artin–Schreier, `w = z/x`). `L/K` has `e = 1`, residue field `𝔽_p(t^{1/p})`, inertia `ℤ/p`: wild.
With `R' =` normalization of `R` in `L`: `𝔪_R R' = 𝔪_{R'}`, residue extension purely inseparable,
and `K' ⊗_K L = L ⊗_K L ≅ L^p` is étale over `R'`. Here `K'/K` is separable. What the geometric
fibre gives is a purely inseparable `K'/K`, and then descent holds with no DVR hypothesis on `R'`.

## What was proved

- `ExposeXIII/TameRamificationRadicial.lean`: `IsTameExtension.of_isPurelyInseparable`,
  `IsTameAlgebra.of_algEquiv_tensorProduct_of_isPurelyInseparable`,
  `IsTameAlgebra.of_isPurelyInseparable`. `R → R'` integral local, `K'/K` purely inseparable.
  Proof: inside `Ā = AlgebraicClosure F'`, `M` = normal closure of `L/K` (`≅ N` by
  `IsNormalClosure.equiv`), `N' = galoisClosure K' F' = K'·M`, so `N'/M` is purely inseparable
  (`exists_pow_mem_of_mem_adjoin`). Every `τ ∈ Gal(N/K)` lifts: `AlgEquiv.liftNormal` to `Ā`, which
  fixes `K'` (`Subsingleton (K' →ₐ[K] Ā)`). For `x ∈ R'_{N'}`, `x^{q^n} ∈ R_N` and
  `(σx - x)^{q^n} = τ(x^{q^n}) - x^{q^n}`, so `I_P ⊆ ρ(I_{P'})`, `|I_P|` divides `|I_{P'}|`
  (`Subgroup.card_map_dvd`).
- `ExposeXIII/RelativeAbhyankarRadicial.lean`:
  `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_radicial` generalizes the Fibre transfer
  lemma from `𝒪_{Z,y} ≅ A_p` to `𝒪_{Z,y}` a domain, flat and radicial over `A_p`. Also
  `etale_and_finite_fractionRing_tensorProduct` (extracted from the char-0 file).
- `ExposeXIII/RelativeAbhyankarImperfect.lean`:
  - `E` = separable closure of `k` in `A` (`separableClosure k (integralClosure k A)`), separably
    closed by Hensel (`isSepClosed_separableClosure_integralClosure`); `Ω = AlgebraicClosure E`.
  - `diagonalIdeal ι ⊆ A ⊗_k Ω`, spanned by `ι λ ⊗ 1 - 1 ⊗ λ`, is never identified with a kernel.
    Each element is fixed by an idempotent of the ideal (Kähler ideal of `k⟮λ⟯`), and `A ⊗_k Ω` is
    radicial over `A` modulo it. These give the prime over `(a_j)`, its uniqueness under
    specialization, and that the local ring is injective, radicial and a domain (if `A ⊗_k Ω` is
    reduced) over `A_p`.
  - `isGeometricallyReduced_stalk_of_smooth` (Stacks' `geometricallyReduced_of_smooth` plus
    `geometricallyReduced_spec_iff`, `of_isLocalization'`).
  - The main theorem.
- `Foundations/Fields/GeometricallyReducedStrictHenselization.lean`:
  `IsLocalRing.StrictHenselization.isGeometricallyReduced`. Each étale neighbourhood ring stays
  reduced after `⊗_k L` (Stacks `Algebra.isReduced_of_smooth`). The colimit commutes with `⊗_k L`,
  computed in the coordinates of `Algebra.TensorProduct.basis`, plus `of_eq_zero_iff`.

## Lean lessons

- `obtain ⟨_, ⟨W, hW, rfl⟩, …⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open …` gives
  `W : TopologicalSpace.Opens ↥X`. Then `W.ι` does not elaborate and `IsOpenImmersion
  (X.homOfLE _)` is not found. Restate it as `∃ W : X.Opens, …`.
- `FractionRing D` already carries `Algebra R (FractionRing D)` once `Algebra R D` exists, through
  `OreLocalization`. Do not add your own; use the `IsScalarTower` instances.
- `have : Algebra … := ‹…›` hides the data, as axiom-abh3 already noted; use `let`.
- `StandardEtalePair.Ring` has no `Algebra k` instance for `k → R`; add one locally
  (`noncomputable abbrev`, `attribute [local instance]`).
- `cancelBaseChange R S T A B` needs `Algebra S T`; take `T = S`.

## What is missing, and what I'd try next

1. **Regular bases of characteristic `p`** (e.g. `𝔸¹_k`). The local ring of the geometric
   generic fibre at the point over `(fⱼ)` is a localization of `A_(fⱼ) ⊗_{κ(η)} Ω`. That is
   ind-étale (`⊗ κ(η)^{sep}`), then radicial, over `A_(fⱼ)`, and `A_(fⱼ)` is not henselian.
   Two descents are needed:
   - `A_(fⱼ) → R₁` (ind-étale, separable residue extension): `IsTameAlgebra.of_baseChange`, once
     `R₁` is shown to be a DVR with uniformizer `fⱼ`;
   - `R₁ → R'` (radicial): `IsTameAlgebra.of_isPurelyInseparable`.
   Also needed: `(fⱼ) ∩ 𝒪_{S,s} = 0` (flatness of `A/fⱼ`), the factorization of the fibre product
   through `Spec 𝒪_{S,s}`, and geometric reducedness of the generic fibre. Estimate: 1000+ lines.
2. **Mixed characteristic** (XIII.5.2, TAME-8): not touched.
3. **Non-regular `S`**: needs SGA 2 XIV 1.20, as before.
