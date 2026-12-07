/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.PicardLefschetz
import SGA.SGA2.ExposeXII.Picard

/-!
# SGA 2, Exposé XII, 3.6: the Lefschetz theorem for the Picard group over a field

`SGA.SGA2.ExposeXII.Picard` states XII.3.6 (`ProjectivePicardLefschetzStatement`) and derives its
last assertion from XI.3.12, which is now proved (`SGA.SGA2.ExposeXI.picardLefschetzStatement`).
Here
`X` is proper over a field `k`, `L` is an ample invertible module, `t ∈ Γ(X, L)`, `X₀ = V(t)` with
ideal `ℐ`, and `depth 𝒪_{X,x} ≥ 2` at the closed points of `X`.

* `injective_schemePullbackClass_zeroScheme`: XII.3.6, first assertion: if
  `H¹(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for all `n ≥ 0`, `Pic(U) → Pic(X₀)` is injective for every open `U ⊇ X₀`.
* `exists_schemePullbackClass_zeroScheme_eq`: XII.3.6, second assertion, with
  `depth 𝒪_{X,x} ≥ 3` assumed at the closed points of `X₀`: if moreover `H²(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0`,
  every class of `Pic(X₀)` comes from some `Pic(U)`.
* `picardRestrictionsBijective_zeroScheme`, `bijective_schemePullbackClass_zeroScheme`: XII.3.6,
  last assertion, with the same depth assumption: if the local rings at the closed points off
  `X₀` are
  parafactorial, `Pic(X) → Pic(U) → Pic(X₀)` are bijective; and for local rings regular of
  dimension `≥ 2` or complete intersections of dimension `≥ 4`
  (`picardRestrictionsBijective_zeroScheme_of_isRegularLocalRing_or`).

Compared with SGA: `X` is proper (SGA: projective); `t` need not be regular; SGA's `𝒪_{X₀}(-n-1)` is
written `ℐⁿ⁺¹/ℐⁿ⁺²`. Not formalized: SGA deduces `depth 𝒪_{X,x} ≥ 3` on `X₀` from the vanishing of
the cohomology (XII.1.4, (i) ⇒ (ii), for `X₀` and `n = 1`, when `t` is regular); here it is a
hypothesis of the last two assertions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX SGA.SGA2.ExposeXI

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤))

include f hL

/-- **XII.3.6, first assertion**: let `X` be proper over a field, `L` ample, `t ∈ Γ(X, L)`,
`X₀ = V(t)` with ideal `ℐ`, `depth 𝒪_{X,x} ≥ 2` at the closed points of `X`, and suppose that
`H¹(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for all `n ≥ 0`. Then `Pic(U) → Pic(X₀)` is injective for every open
`U ⊇ X₀` (and so is `Pic(X) → Pic(X₀)`, for `U = X`).

Compared with SGA: `X` is proper (SGA: projective), `t` need not be regular and `𝒪_{X₀}(-n-1)` is
`ℐⁿ⁺¹/ℐⁿ⁺²`. -/
theorem injective_schemePullbackClass_zeroScheme
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1) (U : X.Opens)
    (hU : ((zeroScheme X L t).support : Set X) ⊆ U) :
    Function.Injective
      (Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) 0 U hU)) := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact injective_schemePullbackClass_thickeningToOpen
    (lef_zeroScheme_of_two_le_depth k f L hL t h2) 0 (fun m _ ↦ hvan m) U hU

/-- **XII.3.6, second assertion**, with the depth on `X₀` assumed: let `X` be proper over a field,
`L` ample, `t ∈ Γ(X, L)`, `X₀ = V(t)` with ideal `ℐ`, `depth 𝒪_{X,x} ≥ 2` at the closed points of
`X` and `≥ 3` at those of `X₀`, and `H^i(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for `i = 1, 2` and all `n ≥ 0`. Then
every
class of `Pic(X₀)` comes from `Pic(U)` for some open `U ⊇ X₀`; with
`injective_schemePullbackClass_zeroScheme`, `lim_U Pic(U) → Pic(X₀)` is bijective.

Compared with SGA: the depth `≥ 3` on `X₀` is assumed (SGA deduces it from the vanishing of the
cohomology). -/
theorem exists_schemePullbackClass_zeroScheme_eq
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2)
    (c : (zeroScheme X L t ^ (0 + 1)).subscheme.picardGroup) :
    ∃ (U : X.Opens) (hU : ((zeroScheme X L t).support : Set X) ⊆ U)
      (c' : U.toScheme.picardGroup),
      Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) 0 U hU) c' = c := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  exact (restrictionPicardStatement X (zeroScheme X L t) 0).2
    (leff_zeroScheme_of_two_le_depth_of_three_le_depth k f L hL t h2 h3) (fun n _ ↦ hvan n) 0
    le_rfl c

/-- **XII.3.6, last assertion**, with the depth on `X₀` assumed: if moreover `𝒪_{X,x}` is
parafactorial at every closed point `x ∉ X₀`, then `Pic(X) → Pic(U) → Pic(X₀)` are bijective for
every open `U ⊇ X₀` (and so are the restrictions to every infinitesimal neighbourhood `X_n`).

Compared with SGA: the depth `≥ 3` on `X₀` is assumed. -/
theorem picardRestrictionsBijective_zeroScheme
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2)
    (hpara : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      IsParafactorial (X.presheaf.stalk x)) :
    haveI := isNoetherian_of_isProper_of_isAmple k f L hL
    PicardRestrictionsBijective (zeroScheme X L t) 0 :=
  projectivePicardLefschetz_of_picardLefschetzStatement k f L hL t picardLefschetzStatement h2 h3
    hvan hpara

/-- XII.3.6, last assertion, "for example": the case where the local rings of `X` at the closed
points off `X₀` are regular of dimension `≥ 2` or complete intersections of dimension `≥ 4`
(XI.3.13). SGA notes that its hypotheses force the dimension to be `≥ 4`. -/
theorem picardRestrictionsBijective_zeroScheme_of_isRegularLocalRing_or
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2)
    (hloc : haveI := isNoetherian_of_isProper_of_isAmple k f L hL
      ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      (IsRegularLocalRing (X.presheaf.stalk x) ∧ 2 ≤ ringKrullDim (X.presheaf.stalk x)) ∨
      (LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x) ∧
        4 ≤ ringKrullDim (X.presheaf.stalk x))) :
    haveI := isNoetherian_of_isProper_of_isAmple k f L hL
    PicardRestrictionsBijective (zeroScheme X L t) 0 := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  refine picardRestrictionsBijective_zeroScheme k f L hL t h2 h3 hvan fun x hx hcl ↦ ?_
  rcases hloc x hx hcl with ⟨hreg, hdim⟩ | ⟨hci, hdim⟩
  · exact isParafactorial_of_isRegularLocalRing _ hdim
  · exact isParafactorial_of_isCompleteIntersectionRing _ hci hdim

/-- **XII.3.6, last assertion** for `Pic(X) → Pic(X₀)`, with the depth on `X₀` assumed (`X₀ = V(ℐ)`
is written `V(ℐ¹)`). -/
theorem bijective_schemePullbackClass_zeroScheme
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hvan : ∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
      LayerCohomologyVanishes (zeroScheme X L t) n 2)
    (hpara : ∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      IsParafactorial (X.presheaf.stalk x)) :
    Function.Bijective
      (Stacks.Picard.schemePullbackClass (zeroScheme X L t ^ (0 + 1)).subschemeι) :=
  (picardRestrictionsBijective_zeroScheme k f L hL t h2 h3 hvan hpara 0 le_rfl ⊤
    fun _ _ ↦ trivial).2.2

end SGA.SGA2.ExposeXII
