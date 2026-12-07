/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.SectionDepth

/-!
# SGA 2, Exposé XII, 4.9 b): the Picard group of `X` and of a thickened hyperplane section

Let `X` be proper over a field `k`, `L` ample, `t ∈ Γ(X, L)`, `X₀ = V(t)` and `X_m = V(t^{m+1})`.

* `picardRestrictionsBijective_zeroScheme_of_vanishing`: XII.4.9 b), first assertion;
* `exists_forall_layerCohomologyVanishes_zeroScheme`: XII.4.9 b), second assertion: a suitable `m`
  exists when `depth 𝒪_{X₀,x} ≥ 3` at the closed points of `X₀`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX SGA.SGA2.ExposeXI
open Stacks.Algebraization (sheafDepthAt)

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (t : Γ(L, ⊤))
  (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

include f in
/-- **XII.4.9 b), first assertion, over a field**: let `X` be proper over a field `k`, `L` ample,
`t ∈ Γ(X, L)`, `X₀ = V(t)`, and suppose `depth 𝒪_{X,x} ≥ 3` at the closed points of `X` and
`𝒪_{X,x}` parafactorial at the closed points off `X₀`. If `Hⁱ(X₀, 𝒪_{X₀}(-n)) = 0` for `n > m` and
`i = 1, 2`, then `Pic(X) → Pic(U) → Pic(X_p)` are bijective for every open `U ⊇ X₀` and every
`p ≥ m`; in particular `Pic(X) → Pic(X_m)` is bijective.

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective); `t` need not be regular: the
vanishing is written with the layers `ℐⁿ⁺¹/ℐⁿ⁺²`, which are `𝒪_{X₀}(-n-1)` when `t` is regular
(`layerCohomologyVanishes_zeroScheme_iff`). SGA's "for example regular, or complete intersections of
dimension `≥ 4`" is XI.3.13 (`isParafactorial_of_isRegularLocalRing`,
`isParafactorial_of_isCompleteIntersectionRing`). -/
theorem picardRestrictionsBijective_zeroScheme_of_vanishing (hL : Stacks.Ample.IsAmple X L)
    (h3 : ∀ x : X, IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) (m : ℕ)
    (hvan : ∀ n ≥ m, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2)
    (hpara : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      IsParafactorial (X.presheaf.stalk x)) :
    haveI := isNoetherian_of_isProper_of_isAmple k f L hL
    PicardRestrictionsBijective (zeroScheme X L t) m := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  refine picardLefschetzStatement X (zeroScheme X L t) m
    (leff_zeroScheme_of_two_le_depth_of_three_le_depth k f L hL t
      (fun x hx ↦ le_trans (by norm_num) (h3 x hx)) fun x _ hx ↦ h3 x hx)
    hvan fun U hU x hx ↦ hpara x (fun hY ↦ hx (hU hY)) ?_
  exact closure_eq_iff_isClosed.mp
    (Stacks.Algebraization.closure_singleton_eq_of_notMem_of_support_zeroScheme_subset
      k f L hL t hU hx)

include f in
/-- **XII.4.9 b), second assertion, over a field**: let `X` be proper over a field `k`, `L` ample,
and `t ∈ Γ(X, L)` regular with zero scheme `X₀`. If `𝒪_{X₀}` has depth `≥ 3` at the closed points of
`X₀` (`𝒪_{X₀}` is read on `X` as `ι_* 𝒪_{X₀}`), there is an `m` with `Hⁱ(X₀, 𝒪_{X₀}(-n)) = 0` for
`n > m` and `i = 1, 2`.

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective). -/
theorem exists_forall_layerCohomologyVanishes_zeroScheme (hL : Stacks.Ample.IsAmple X L)
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom L t))
    (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      3 ≤ sheafDepthAt (quotientModule (zeroScheme X L t)) x) :
    ∃ m : ℕ, ∀ n ≥ m, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  set G := quotientModule (zeroScheme X L t) with hG
  have : SheafOfModules.IsCoherent G :=
    ClosedImmersionCoherentImage.isCoherent_pushforward_unit
      (zeroScheme X L t ^ 1).subschemeι
  obtain ⟨m₀, h⟩ := exists_isZero_cohomologyOverField_twist_of_lt_sheafDepthAt L k f hL 2 G
    fun y hy ↦ by
      by_cases hyY : y ∈ (zeroScheme X L t).support
      · exact lt_of_lt_of_le (by norm_num) (h3 y hyY hy)
      · obtain ⟨w, hw⟩ := exists_isUnit_unitStalkEquiv_kernelι (zeroScheme X L t) hyY
        rw [sheafDepthAt_eq_top_of_epi (unitMap (zeroScheme X L t ^ 1).subschemeι) (epi_unitMap _)
          w hw]
        exact ENat.natCast_lt_top 2
  refine ⟨(-m₀).toNat, fun n hn ↦ ?_⟩
  have hle : -((n + 1 : ℕ) : ℤ) ≤ m₀ := by
    have := Int.self_le_toNat (-m₀)
    push_cast
    omega
  exact ⟨(layerCohomologyVanishes_zeroScheme_iff L t k f ht n 1).mpr (h _ hle 1 (by norm_num)),
    (layerCohomologyVanishes_zeroScheme_iff L t k f ht n 2).mpr (h _ hle 2 le_rfl)⟩

end SGA.SGA2.ExposeXII
