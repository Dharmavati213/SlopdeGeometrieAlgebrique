/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIX.RegularQuotient
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.PrincipalNonzerodivisor
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.Algebraization
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.OpenCohomologyFiniteness
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.SpecialFibreLocallyFreeFiniteness

/-!
# SGA 2, Exposé IX, §2: the existence theorem

SGA 2 IX.2.2: let `A` be a noetherian ring, complete and separated for the `t`-adic topology and a
quotient of a regular ring, `T ⊆ X' = Spec A` closed, `X = X' ∖ T`, `X̂` the completion of `X`
along `Y = V(t) ∩ X`, and `𝔉` a coherent `𝒪_X̂`-module with `F₀ = 𝔉/t𝔉`. If `t` is `𝔉`-regular
and `depth (F₀)_x ≥ 2` for every `x ∈ T'` (the points with `codim({x}‾ ∩ T, {x}‾) = 1`), then
`𝔉 ≅ F̂` for a coherent `𝒪_X`-module `F`. IX.2.3 is the case `A` local, `T = {𝔪}`.

## Vocabulary

Following the Stacks Project in Lean, `X = U` is the open complement of `V(𝔞)` in an
`AlgebraizationSituation` `S` (ideals `I ⊆ 𝔞` of `A`, [Stacks, Tag 0EHC]), with `I = (t)`; so
`T = V(𝔞)` is contained in `V(t)`. A coherent `𝒪_X̂`-module is a coherent adic system
`(F_n)_n` on `U` along `I 𝒪_U` (`Stacks.Coherent.CoherentAdicSystems`, term `n` = `𝔉/t^{n+1}𝔉`,
`F₀ = systemObj S F 0`), and "`t` is `𝔉`-regular" is the exactness of
`0 → F_{n} →ᵗ F_{n+1} → F₀ → 0` for all `n`
(`Stacks.Algebraization.HasPrincipalShortExactSequences`), which is injectivity of `t` on
`lim F_n = 𝔉`. "`F̂ ≅ 𝔉`" is membership in the essential image of
the completion functor along the ideal of `Y` in `U` (`completionFunctor`).

## Main results

* `essImage_completionFunctor_of_le_depth`: IX.2.2 for `T ⊆ V(t)`;
* `essImage_completionFunctor_of_isLocalRing`: IX.2.3;
* `PrincipalExistenceTheoremStatement`: IX.2.1 in the special case used by IX.2.2 (statement).

## The proof

As in SGA, the finiteness theorem gives coherence of `R^i j_* F₀` for `i ≤ 1` (SGA 2 VIII.2.3,
(ii) ⇒ (iv), `SGA.SGA2.ExposeVIII.forall_isCoherent_rightDerived_of_le_depth_of_opens`), hence
finiteness of `H⁰(U, F₀)` and `H¹(U, F₀)`
(`Stacks.Algebraization.finite_openCohomology_iff_isCoherent`); these and the exact sequences are
the hypotheses of the essential-surjectivity half of [Stacks, Tag 0EKZ]
(`Stacks.Algebraization.isCompletionNearClosed_of_principal_shortExactSequences`), which produces
a coherent module near `Y`, extended to `U` by [Stacks, Tag 0EIL]
(`Stacks.Algebraization.isCompletion_iff_nearClosed`). SGA instead applies IX.2.1 to `f̂_* 𝔉`.

## Not formalized

* IX.2.2 for a closed `T` not contained in `V(t)`: `X̂` only depends on `T ∩ V(t)`, and the
  condition on `T'` only involves points of `Y`, so this case reduces to `T ∩ V(t)`; the
  identification of the two formal completions is not formalized.
* IX.2.1 (coherence of `Rⁿf̂_* 𝔉` for an adic morphism of formal schemes): the cohomology of
  formal schemes is not available; `PrincipalExistenceTheoremStatement` records it for the
  completion of an open of `Spec A` along a principal ideal, with `t` regular.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open Stacks.Algebraization

namespace SGA.SGA2.ExposeIX

variable (S : AlgebraizationSituation.{u})

/-- **SGA 2 IX.2.1** (statement only), in the case used for IX.2.2: the formal scheme is the
completion `X̂` of `U = Spec A ∖ V(𝔞)` along `U ∩ V(t)`, over `X̂' = Spf A` for the `t`-adic
topology, and `t` is `𝔉`-regular. Then `Kⁱ = ⊕_k Hⁱ(U, tᵏ𝔉/t^{k+1}𝔉) ≅ Hⁱ(U, F₀) ⊗ (A/t)[T]`,
so SGA's hypothesis "`Kⁱ` of finite type for `i = n − 1, n, n + 1`" is the finiteness of
`Hⁱ(U, F₀)`. The conclusions recorded are: `lim_k Hⁿ(U, F_k)` is a finite `A`-module (SGA's (i)
and (ii): `Rⁿf̂_* 𝔉` is coherent and `ψ_n : Hⁿ(X̂, 𝔉) → lim_k Hⁿ(U, F_k)` is an isomorphism; the
cohomology of `X̂` itself is not formalized), and (iii): the system `k ↦ Hⁿ(U, F_k)` satisfies the
uniform Mittag-Leffler condition.

Compared with SGA: a special case (SGA: any adic morphism of noetherian formal schemes), and the
`I`-goodness of the filtration in (ii) is not stated. -/
def PrincipalExistenceTheoremStatement : Prop :=
  ∀ (S : AlgebraizationSituation.{u}) (t : S.A), S.I = Ideal.span {t} →
    IsAdicComplete (Ideal.span {t}) S.A →
    ∀ F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S),
      HasPrincipalShortExactSequences S F t → ∀ n : ℕ,
      (∀ i : ℕ, n ≤ i + 1 → i ≤ n + 1 →
        Module.Finite S.A ((openCohomologyFunctor S i).obj (systemObj S F 0))) →
      Module.Finite S.A (limit (F.obj ⋙ openCohomologyFunctor S n) : ModuleCat S.A) ∧
        ∃ c : ℕ, ∀ p p' : ℕ, ∀ h : p + c ≤ p',
          LinearMap.range ((openCohomologyFunctor S n).map
              (F.obj.map (homOfLE ((Nat.le_add_right p c).trans h)).op)).hom =
            LinearMap.range ((openCohomologyFunctor S n).map
              (F.obj.map (homOfLE (Nat.le_add_right p c)).op)).hom

/-- The terms of a coherent adic system are coherent. -/
private lemma isCoherent_systemObj (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))
    (n : ℕ) : SheafOfModules.IsCoherent (systemObj S F n) :=
  F.property.1 n

/-- **SGA 2 IX.2.2**, for `T = V(𝔞) ⊆ V(t)`. Let `A` be a noetherian ring, `t`-adically complete
and a quotient of a regular ring, `𝔞 ∋ t` an ideal, `U = Spec A ∖ V(𝔞)`, and `𝔉 = (F_n)` a
coherent adic system on `U` along `t 𝒪_U` (a coherent module on the completion `X̂` of `U` along
`U ∩ V(t)`). Suppose that
1. `t` is `𝔉`-regular: the sequences `0 → F_n →ᵗ F_{n+1} → F₀ → 0` are exact;
2. `depth (F₀)_y ≥ 2` at every `y ∈ U` with `codim({y}‾ ∩ V(𝔞), {y}‾) = 1` (SGA's `T'`).
Then `𝔉` is the completion of a coherent `𝒪_U`-module.

Compared with SGA: `T` is assumed contained in `V(t)` (see the module docstring). -/
theorem essImage_completionFunctor_of_le_depth (t : S.A) (hI : S.I = Ideal.span {t})
    [IsAdicComplete (Ideal.span {t}) S.A]
    (hreg : ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularRing R) (π : R →+* S.A),
      Function.Surjective π)
    (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))
    (ht : HasPrincipalShortExactSequences S F t)
    (hdepth : ∀ y : S.U.toScheme, codimInClosure (S.U : Set S.X)ᶜ (S.U.ι y) = 1 →
      (2 : ℕ∞) ≤ Module.depth (S.U.toScheme.presheaf.stalk y)
        (maximalIdeal (S.U.toScheme.presheaf.stalk y)) ((systemObj S F 0).presheaf.stalk y)) :
    (completionFunctor S.U.toScheme (S.Yι.ker.comap S.U.ι)).essImage (kerComapSystem S F) := by
  obtain ⟨R, _, _, π, hπ⟩ := hreg
  have hX : S.X.IsLocallyImmersibleInRegular := isLocallyImmersibleInRegular_spec π hπ
  have := isCoherent_systemObj S F 0
  have hR := SGA.SGA2.ExposeVIII.forall_isCoherent_rightDerived_of_le_depth_of_opens S.U
    (systemObj S F 0) 2 hX hdepth
  have : SheafOfModules.IsQuasicoherent (systemObj S F 0) :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have hfin : ∀ p < 2, Module.Finite S.A ((openCohomologyFunctor S p).obj (systemObj S F 0)) :=
    fun p hp ↦ (finite_openCohomology_iff_isCoherent S _ p).2 (hR p hp)
  exact (isCompletion_iff_nearClosed S _).2
    (isCompletionNearClosed_of_principal_shortExactSequences S F t hI ‹_› ht
      ((finite_globalSections_iff_finite_openCohomology_zero S F).1 (hfin 0 (by norm_num)))
      (hfin 1 (by norm_num)))

/-- **SGA 2 IX.2.3.** Let `A` be a noetherian local ring, `t`-adically complete for some `t` and a
quotient of a regular ring, `U = Spec A ∖ {𝔪}` (`𝔞 = 𝔪`), and `𝔉 = (F_n)` a coherent module on
the completion of `U` along `U ∩ V(t)`. Suppose that
1. `t` is `𝔉`-regular;
2. `depth (F₀)_𝔭 ≥ 2` for every prime `𝔭` with `dim A/𝔭 = 1` (SGA's `T'`).
Then `𝔉` is the completion of a coherent `𝒪_U`-module.

SGA also assumes `t ∈ 𝔪`, which follows from `t`-adic completeness. -/
theorem essImage_completionFunctor_of_isLocalRing [IsLocalRing S.A]
    (ha : S.a = maximalIdeal S.A) (t : S.A) (hI : S.I = Ideal.span {t})
    [IsAdicComplete (Ideal.span {t}) S.A]
    (hreg : ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularRing R) (π : R →+* S.A),
      Function.Surjective π)
    (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))
    (ht : HasPrincipalShortExactSequences S F t)
    (hdepth : ∀ y : S.U.toScheme, ringKrullDim (S.A ⧸ (S.U.ι y : PrimeSpectrum S.A).asIdeal) = 1 →
      (2 : ℕ∞) ≤ Module.depth (S.U.toScheme.presheaf.stalk y)
        (maximalIdeal (S.U.toScheme.presheaf.stalk y)) ((systemObj S F 0).presheaf.stalk y)) :
    (completionFunctor S.U.toScheme (S.Yι.ker.comap S.U.ι)).essImage (kerComapSystem S F) := by
  refine essImage_completionFunctor_of_le_depth S t hI hreg F ht fun y hy ↦ hdepth y ?_
  have h := codimInClosure_eq_ringKrullDim S.A (mem_compl_U_iff S ha) (S.U.ι y)
  rw [hy] at h
  exact h.symm

end SGA.SGA2.ExposeIX
