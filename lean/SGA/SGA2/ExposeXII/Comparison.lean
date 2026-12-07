/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.Depth
import StacksFrontier.AlgebraicGeometry.FormalGeometry.ZeroSchemeOpenNeighbourhood
import StacksFrontier.RingTheory.Flat.RegularSequenceOverBase

/-!
# SGA 2, Exposé XII, §2: the comparison theorem over a field

SGA 2 XII.2.1–2.2 (Grauert's comparison theorem): let `f : X → S` be projective, `𝒪_X(1)` ample,
`Y = V(t)` the zero scheme of a section, `X_m` its infinitesimal neighbourhoods, `F` coherent and
flat over `S` with `depth F_s > n` on the fibres and `t` `F`-regular. Then
`Rⁱf_*F → Rⁱf̂_*F̂` is an isomorphism for `i < n` and a monomorphism for `i = n`, and
`Rⁱf̂_*F̂ → lim_m Rⁱf_*F_m` is an isomorphism for `i ≤ n`. XII.2.4: under fibrewise depth `≥ 1`
(resp. `≥ 2`) at closed points, `F ↦ F̂` from locally free modules on any open `U ⊇ Y` to the formal
completion is faithful (resp. fully faithful, i.e. `Lef(X, Y)`). XII.2.5: a closed `Z` disjoint
from `Y` inherits the depth bound at its points.

Over a field (`S = Spec k`) this file proves:

* XII.2.2, `i < n`, for the composite `Hⁱ(X, F) → lim Hⁱ(X_m, F_m)`
  (`isIso_zeroSchemeComparison_of_lt_sheafDepthAt`): [Stacks, Tag 0EL1] with `σ = n`, SGA's
  depth hypothesis at closed points giving `depth F_x + dim {x}‾ > n` everywhere
  (`SGA.SGA2.ExposeXII.lt_sheafDepthAt_add_of_lt_sheafDepthAt`);
* XII.2.4, resp. case (`lef_zeroScheme_of_two_le_depth`, SGA 2 X.2.2 (i));
* XII.2.5 (`le_sheafDepthAt_of_disjoint`): the points of a closed `Z` disjoint from `Y` are
  closed points of `X` (`Z` is proper and affine over `k`);
* XII.2.4, non-resp. case, as a statement (`FaithfulCompletionStatement`);
* XII.2.6, the parenthesis "`t_s` regular on the fibres ⇒ `t` regular", in local form
  (`isSMulRegular_and_flat_of_isSMulRegular_fibre`, SGA 1 IV.5.7 as [Stacks, Tag 046Z]).

The cohomology of the formal completion `Hⁱ(X̂, F̂)` is not formalized: the two halves of
XII.2.2 are stated through their composite with `lim_m Hⁱ(X_m, F_m)`. The relative statements
over a base `S`, the monomorphism at `i = n`, and the faithfulness under depth `≥ 1` (XII.2.4,
non-resp.) are not formalized. Cohomology is that of the Stacks Project in Lean
(`Stacks.Algebraization.Hgroup`), and ample invertible modules, zero schemes and the infinitesimal
neighbourhoods `X_m` are those of the Stacks Project (`zeroScheme`,
`Stacks.Algebraization.zeroSchemeTowerIdeal`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX
open Stacks.Algebraization (sheafDepthAt)
open Stacks.FundamentalGroup (Neighborhood)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤))

include f hL in
/-- A scheme proper over a field with an ample invertible module is noetherian. -/
theorem isNoetherian_of_isProper_of_isAmple : IsNoetherian X :=
  Stacks.FundamentalGroup.isNoetherian_of_isProper_of_isAmple k f L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mpr hL)

include f hL in
/-- The zero scheme of a section of an ample invertible module on a scheme proper over a field is
noetherian. -/
theorem isNoetherian_zeroScheme : IsNoetherian (zeroScheme X L t).subscheme := by
  have := isNoetherian_of_isProper_of_isAmple k f L hL
  have : CompactSpace (zeroScheme X L t).subscheme :=
    (zeroScheme X L t).subschemeι.isClosedEmbedding.compactSpace
  have : IsLocallyNoetherian (zeroScheme X L t).subscheme :=
    isLocallyNoetherian_of_isClosedImmersion (zeroScheme X L t).subschemeι
  exact ⟨⟩

include f hL in
/-- XII.2.2 over a field, for `i < n`: let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module, `t ∈ Γ(X, L)` with zero scheme `Y`, `X_m` the infinitesimal neighbourhoods of `Y`
and `F` a coherent `𝒪_X`-module with `depth F_x > n` at every closed point `x` of `X`. Then
`Hⁱ(X, F) → lim_m Hⁱ(X_m, F|_{X_m})` is an isomorphism for every `i < n` ([Stacks, Tag 0EL1]).

Compared with SGA: `S = Spec k`; SGA's two maps `Hⁱ(X, F) → Hⁱ(X̂, F̂) → lim Hⁱ(X_m, F_m)` are
stated through their composite (the cohomology of `X̂` is not formalized); the monomorphism at
`i = n` is not proved; `t` need not be `F`-regular; `X` is proper (SGA: projective). SGA's depth
hypothesis is read at the closed points, as in XII.1.5 and XII.2.4, on which its proof rests. -/
theorem isIso_zeroSchemeComparison_of_lt_sheafDepthAt (F : X.Modules)
    [SheafOfModules.IsCoherent F] (n : ℕ)
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → (n : ℕ∞) < sheafDepthAt F x)
    (i : ℕ) (hi : i < n) :
    haveI : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
    IsIso (Stacks.Algebraization.zeroSchemeComparison X L t F i) := by
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact Stacks.Algebraization.isIso_zeroSchemeComparison_of_isProper k f L hL t F n
    (fun x _ => lt_sheafDepthAt_add_of_lt_sheafDepthAt f F n hdepth x) i (by exact_mod_cast hi)

include f hL in
/-- XII.2.4, resp. case, over a field (SGA 2 X.2.2 (i)): let `X` be proper over a field `k`, `L` an
ample invertible `𝒪_X`-module, `t ∈ Γ(X, L)` and `Y = V(t)`. If `depth 𝒪_{X,x} ≥ 2` at every
closed point of `X`, then for every open `U ⊇ Y` the functor `F ↦ F̂` on locally free coherent
`𝒪_U`-modules is fully faithful, i.e. `Lef(X, Y)` holds.

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective and flat) and `t` need not be
regular. -/
theorem lef_zeroScheme_of_two_le_depth
    (h2 : ∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) :
    Lef X (zeroScheme X L t) := by
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact lef_zeroScheme k f L hL t (depthAddDimGtOneOutsideSupport_of_isClosed f _ h2)

include f hL in
/-- XII.2.5 over a field: let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module, `t ∈ Γ(X, L)`, `Y = V(t)` and `F` an `𝒪_X`-module with `depth F_x ≥ n` at every
closed point `x`. Then `depth F_z ≥ n` at every point `z` of every closed subset `Z` of `X` not
meeting `Y`: such a `Z` is proper and affine over `k`, hence finite, so `z` is a closed point.

Compared with SGA: `S = Spec k` (over a general `S`, SGA's proof adds the inequality (16),
`SGA.SGA2.ExposeXII.depth_quotient_le_depth_of_flat`, and `Z` finite over `S`); `X` is proper
(SGA: projective). -/
theorem le_sheafDepthAt_of_disjoint (F : X.Modules) (n : ℕ∞)
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → n ≤ sheafDepthAt F x)
    {Z : Set X} (hZ : IsClosed Z) (hZY : Disjoint Z (zeroScheme X L t).support)
    {z : X} (hz : z ∈ Z) : n ≤ sheafDepthAt F z := by
  let V : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hV : ((zeroScheme X L t).support : Set X) ⊆ V := fun y hy hyZ =>
    Set.disjoint_left.mp hZY hyZ hy
  have hcl := Stacks.Algebraization.closure_singleton_eq_of_notMem_of_support_zeroScheme_subset
    k f L hL t hV (x := z) (fun h => h hz)
  exact hdepth z (closure_eq_iff_isClosed.mp hcl)

/-- XII.2.4, non-resp. case, over a field (statement only): let `X` be proper over a field `k`, `L`
an ample invertible `𝒪_X`-module, `t ∈ Γ(X, L)`, `Y = V(t)` and `Y_n` the infinitesimal
neighbourhoods of `Y`. If `depth 𝒪_{X,x} ≥ 1` at every closed point of `X`, then for every open
`U ⊇ Y` the functor `F ↦ F̂` on locally free coherent `𝒪_U`-modules is faithful: for every finite
locally free `E` on `U`, two sections of `E` with the same restrictions to all the `Y_n` are
equal (faithfulness on `ℋom(F, G)`, which is finite locally free, is this injectivity).

Compared with SGA: `S = Spec k`; `X` is proper (SGA: projective and flat) and `t` need not be
regular. The resp. case is `lef_zeroScheme_of_two_le_depth`. -/
def FaithfulCompletionStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L], Stacks.Ample.IsAmple X L →
    ∀ t : Γ(L, ⊤),
    (∀ x : X, IsClosed ({x} : Set X) →
      1 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) →
    ∀ (U : Neighborhood X (zeroScheme X L t))
      (E : (Neighborhood.open X (zeroScheme X L t) U).toScheme.Modules),
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E →
      ∀ s s' : Γ(E, ⊤), (∀ n : ℕ,
        AlgebraicGeometry.pullbackGlobalSections
            (Stacks.Algebraization.nthInfinitesimalNeighbourhoodι
              (Neighborhood.toSchemeHom X (zeroScheme X L t) U) n) E s =
          AlgebraicGeometry.pullbackGlobalSections
            (Stacks.Algebraization.nthInfinitesimalNeighbourhoodι
              (Neighborhood.toSchemeHom X (zeroScheme X L t) U) n) E s') → s = s'

/-- XII.2.6, the parenthesis, in local form (SGA 1 IV.5.7, [Stacks, Tag 046Z]): let `A → B` be a
local homomorphism of local rings with `B` essentially of finite presentation over `A`, `M` a
finitely presented `B`-module flat over `A` and `t ∈ B` regular on the fibre `M/𝔪_A M`. Then `t` is
`M`-regular and `M/tM` is flat over `A`. At a point `x` of `X` over `s ∈ S`, with
`A = 𝒪_{S,s}`, `B = 𝒪_{X,x}` and `M = 𝒪_{X,x}` (`X` flat over `S`), this is SGA's "`t_s` regular on
`X_s` for every `s` implies `t` regular on `X`" (and `X₀` flat over `S`).

Compared with SGA: stated for the local rings; the assertion of XII.2.6 that the hypotheses of
§2 are stable under base change is not formalized. -/
theorem isSMulRegular_and_flat_of_isSMulRegular_fibre {A B M : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Module.FinitePresentation B M]
    [Module.Flat A M] (hB : (algebraMap A B).EssentiallyOfFinitePresentation) {t : B}
    (ht : IsSMulRegular (M ⧸ (Ideal.map (algebraMap A B) (maximalIdeal A) • (⊤ : Submodule B M)))
      t) :
    IsSMulRegular M t ∧ Module.Flat A (M ⧸ (Ideal.span {t} • (⊤ : Submodule B M))) :=
  Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal hB ht

end SGA.SGA2.ExposeXII
