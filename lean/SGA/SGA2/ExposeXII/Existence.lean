/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Comparison

/-!
# SGA 2, Exposé XII, §3: the existence theorem and `Leff` over a field

SGA 2 XII.3.1 (existence): for `f : X → S` projective, `X₀ = V(t)` an ample divisor and `F̂` a
coherent module on the formal completion `X̂`, flat over `S`, with `t_s` regular on `F̂_s` and
`F_{0s}` of depth `≥ 2` at closed points, `F̂` is the completion of a coherent module on `X`.
XII.3.4: if moreover `X_s` has depth `≥ 2` at its closed points and `X_{0s}` depth `≥ 2` at its
closed points, `(X, X₀)` satisfies `Leff` (X.2).

Over a field, `Leff(X, X₀)` under SGA's hypotheses is SGA 2 X.2.2 (ii)
(`SGA.SGA2.ExposeX.projectiveLefschetzStatement`); it is restated here as XII.3.4
(`leff_zeroScheme_of_two_le_depth_of_three_le_depth`). XII.3.1 itself (coherent, not only locally
free, `F̂`) and the relative statements over `S` are not formalized; over a field the Stacks
Project has the existence theorem in the form [Stacks, Tag 0EL5]
(`Stacks.Algebraization.isCompletionOfCoherent_of_two_lt_depth_add_dim`), with a hypothesis on the
depth of the completed stalks of `F̂` which SGA's (b), (c) imply (not formalized).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤))

include f hL in
/-- XII.3.4 over a field (SGA 2 X.2.2 (ii)): let `X` be proper over a field `k`, `L` an ample
invertible `𝒪_X`-module, `t ∈ Γ(X, L)` and `X₀ = V(t)`. If `depth 𝒪_{X,x} ≥ 2` at every closed
point of `X` and `depth 𝒪_{X,x} ≥ 3` at every closed point of `X₀`, the pair `(X, X₀)` satisfies
`Leff`: a) for every open `U ⊇ X₀`, `F ↦ F̂` is fully faithful on locally free coherent
`𝒪_U`-modules; b) every locally free coherent module on `X̂` is `F̂` for some locally free coherent
`F` on some open `U ⊇ X₀`.

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective and flat); `t` need not be
regular; SGA's hypothesis "`X₀` of depth `≥ 2` at its closed points" is read on `X` ("`X` of depth
`≥ 3` at the closed points of `X₀`", which SGA states as equivalent for `t` regular). -/
theorem leff_zeroScheme_of_two_le_depth_of_three_le_depth
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (h3 : ∀ x : X, x ∈ (zeroScheme X L t).support → IsClosed ({x} : Set X) →
      3 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) :
    letI : IsLocallyNoetherian X :=
      (isNoetherian_of_isProper_of_isAmple k f L hL).toIsLocallyNoetherian
    Leff X (zeroScheme X L t) := by
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  refine ⟨lef_zeroScheme_of_two_le_depth k f L hL t h2, fun F hF => ?_⟩
  refine isNeighbourhoodCompletionFiniteLocallyFree_zeroScheme k f L hL t
    (fun x _ ⟨q, hq, hxq⟩ => ?_) F hF
  have key := le_depth_add_dimClosureAt_of_isClosed f 3 (zeroScheme X L t).support.isClosed
    ⟨q, hq, specializes_iff_mem_closure.mp hxq⟩ fun y hy hycl => h3 y hy hycl
  exact lt_of_lt_of_le (by exact_mod_cast (show (2 : ℕ) < 3 by norm_num)) key

end SGA.SGA2.ExposeXII
