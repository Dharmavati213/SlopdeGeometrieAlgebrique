/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.FormalPicard
import SGA.SGA2.ExposeXII.Existence

/-!
# SGA 2, Exposé XII, 3.6: the Lefschetz theorem for the Picard group over a field

SGA 2 XII.3.6: let `X` be projective over a field, `𝒪_X(1)` ample, `t` an `𝒪_X`-regular section,
`X₀ = V(t)`, `depth 𝒪_{X,x} ≥ 2` at the closed points of `X`, and `H¹(X₀, 𝒪_{X₀}(-n)) = 0` for
`n > 0` (resp. also `H²`). Then `Pic(U) → Pic(X₀)` is injective for every open `U ⊇ X₀` (resp.
`lim_U Pic(U) → Pic(X₀)` is bijective); in the resp. case, if moreover the local rings of the
closed points off `X₀` are parafactorial, `Pic(X) → Pic(X₀)` is bijective. SGA's proof: XI.3.12
and XI.3.13, with `Leff(X, X₀)` from XII.3.4.

Here: the statement `ProjectivePicardLefschetzStatement`, and the last assertion derived from
SGA 2 XI.3.12 (`SGA.SGA2.ExposeXI.PicardLefschetzStatement`, a statement in the repository) and
XII.3.4 over a field (`projectivePicardLefschetz_of_picardLefschetzStatement`), with
`depth 𝒪_{X,x} ≥ 3` at the closed points of `X₀` assumed (SGA deduces it from the vanishing of
`H¹` and `H²` through XII.1.4, which is proved here only for `n ≤ 1`).

SGA's `𝒪_{X₀}(-n)` (`n > 0`) is written `ℐ^{n}/ℐ^{n+1}`, `ℐ` the ideal of `X₀` (they agree when `t`
is regular: `ℐ ≅ 𝒪_X(-1)`); its cohomology is `SGA.SGA2.ExposeXI.LayerCohomologyVanishes`. `Pic`
is `Stacks.Picard.schemePullbackClass` on Picard groups; `X₀ = V(ℐ)` appears as the first
infinitesimal neighbourhood `V(ℐ¹)`. XII.3.7 (complete intersections in `ℙʳ_k`) and XII.4.9 b)
are not formalized.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX SGA.SGA2.ExposeXI

/-- XII.3.6 (statement only): let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module, `t ∈ Γ(X, L)`, `X₀ = V(t)` with ideal `ℐ`, and suppose `depth 𝒪_{X,x} ≥ 2` at every
closed point of `X`.
(i) If `H¹(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for all `n ≥ 0`, then `Pic(U) → Pic(X₀)` is injective for every
open `U ⊇ X₀`.
(ii) If moreover `H²(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for all `n ≥ 0`, then every class in `Pic(X₀)` comes from
`Pic(U)` for some open `U ⊇ X₀` (with (i): `lim_U Pic(U) → Pic(X₀)` is bijective); and if the local
ring of `X` at every closed point off `X₀` is parafactorial (XI.3.2), `Pic(X) → Pic(X₀)` is
bijective.

Compared with SGA: `X` is proper (SGA: projective), `t` need not be regular, and SGA's
`𝒪_{X₀}(-n-1)` is `ℐⁿ⁺¹/ℐⁿ⁺²` (see the module docstring). -/
def ProjectivePicardLefschetzStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsNoetherian X] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L],
    Stacks.Ample.IsAmple X L → ∀ t : Γ(L, ⊤),
    (∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) →
    ((∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1) →
      ∀ (U : X.Opens) (hU : ((zeroScheme X L t).support : Set X) ⊆ U),
        Function.Injective
          (Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) 0 U hU))) ∧
    ((∀ n : ℕ, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧
        LayerCohomologyVanishes (zeroScheme X L t) n 2) →
      (∀ c : (zeroScheme X L t ^ (0 + 1)).subscheme.picardGroup, ∃ (U : X.Opens)
          (hU : ((zeroScheme X L t).support : Set X) ⊆ U) (c' : U.toScheme.picardGroup),
          Stacks.Picard.schemePullbackClass (thickeningToOpen (zeroScheme X L t) 0 U hU) c' = c) ∧
      ((∀ x : X, x ∉ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
          IsParafactorial (X.presheaf.stalk x)) →
        Function.Bijective
          (Stacks.Picard.schemePullbackClass (zeroScheme X L t ^ (0 + 1)).subschemeι)))

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤))

include f hL in
/-- XII.3.6, last assertion, from SGA 2 XI.3.12 (`PicardLefschetzStatement`): let `X` be proper
over a field `k`, `L` an ample invertible `𝒪_X`-module, `t ∈ Γ(X, L)` and `X₀ = V(t)` with ideal
`ℐ`. Suppose `depth 𝒪_{X,x} ≥ 2` at every closed point of `X` and `≥ 3` at every closed point of
`X₀`, `H^i(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for `i = 1, 2` and all `n ≥ 0`, and `𝒪_{X,x}` parafactorial at
every closed point `x ∉ X₀`. Then, granting XI.3.12, `Pic(X) → Pic(U) → Pic(X₀)` are bijective for
every open `U ⊇ X₀` (and so are the restrictions to every infinitesimal neighbourhood `X_n`).

Compared with SGA: the depth `≥ 3` on `X₀` is assumed (SGA deduces it from the vanishing of
`H¹`, `H²` by XII.1.4); `X` is proper (SGA: projective); `t` need not be regular. -/
theorem projectivePicardLefschetz_of_picardLefschetzStatement
    (hXI : PicardLefschetzStatement.{u})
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
    PicardRestrictionsBijective (zeroScheme X L t) 0 := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  refine hXI X (zeroScheme X L t) 0
    (leff_zeroScheme_of_two_le_depth_of_three_le_depth k f L hL t h2 h3)
    (fun n _ => hvan n) fun U hU x hx => hpara x (fun hY => hx (hU hY)) ?_
  exact closure_eq_iff_isClosed.mp
    (Stacks.Algebraization.closure_singleton_eq_of_notMem_of_support_zeroScheme_subset
      k f L hL t hU hx)

end SGA.SGA2.ExposeXII
