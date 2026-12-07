/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.RestrictionFullyFaithful
import SGA.SGA1.ExposeI.Permanence
import SGA.Foundations.Dimension.PointClosure
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LefschetzZeroSchemePurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularPurity

/-!
# SGA 1, Exposé X, 2.10, 2.11 and 2.13: every section of an ample sheaf

SGA 1 X.2.10–2.11: let `X` be proper over an algebraically closed field `k`, irreducible and
normal, `g : X ⟶ ℙʳ_k` a morphism with `dim g(X) ≥ 2`, `H` a hyperplane and `Y = X ×_{ℙʳ} H`.
Then `Y` is connected, `π₁(Y) → π₁(X)` is surjective, and for every connected étale covering `X'`
of `X` the covering `Y' = X' ×_X Y` of `Y` is connected. The remark X.2.13 announces the Lefschetz
theorem: if moreover `dim g(X) ≥ 3`, `g` is an immersion and `X` is regular, `π₁(Y) → π₁(X)` is an
isomorphism.

`SGA.SGA1.ExposeX.TopologicallyFiniteBertini` has X.2.10 for *one* (generic) hyperplane, over an
extension of `k`. Here the three statements are proved for *every* `Y` of the following kind: `Y`
is the zero scheme `Z(s)` of a global section `s` of an ample invertible sheaf `L` on `X`. This is
SGA's situation when `g` is finite (for instance an immersion, as in X.2.13, or the finite
morphism to which SGA reduces X.2.9): then `L = g^*𝒪(1)` is ample, and `X ×_{ℙʳ} H` is the zero
scheme of the section `g^*ℓ`, `ℓ` an equation of `H`. Two things are not formalized: this
identification of `X ×_{ℙʳ} H` with a zero scheme, and X.2.10–2.11 for a `g` which is not finite
(SGA's proof by Bertini and Zariski's connectedness theorem covers it). In the other direction the
field `k` is arbitrary here, and `X` need not be projective.

Invertible sheaves, ampleness and zero schemes are those of the Stacks Project in Lean
(`Stacks.Ample.IsInvertibleModule`, `Stacks.Ample.IsAmple` [Stacks, Tag 01PS],
`AlgebraicGeometry.zeroScheme` [Stacks, Tag 02OQ]); they are not compared here with the line
bundles of `SGA.Foundations.Ample` (`Scheme.LineBundle.IsAmple`).

The proofs are transfers from the Stacks Project in Lean: full faithfulness of
`X' ↦ X' ×_X Y` is [Stacks, Tag 0ELC] and the equivalence is [Stacks, Tag 0ELE] (which uses the
purity theorem of Zariski–Nagata, X.3.4, at the closed points off `Y`, here in the form
`AlgebraicGeometry.hasPurity_of_isRegularLocalRing`); their hypotheses on
`depth 𝒪_{X,x} + dim {x}‾` hold for a normal `X` of dimension `≥ 2`, respectively a regular `X`
of dimension `≥ 3`
(`depthAddDimGtOneOutsideSupport_of_isNormalScheme`,
`depthAddDimGtTwoOutsideSupport_of_isRegularLocalRing`). The statements on connectedness and on
`π₁` then follow from V.6.9–6.10 (`SGA.SGA1.ExposeX.RestrictionFullyFaithful`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open SGA.SGA1.ExposeV

section Depth

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType f]

include f in
/-- The hypothesis of [Stacks, Tag 0ELC] for a normal integral scheme `X` of dimension `≥ 2`,
locally of finite type over a field: `depth 𝒪_{X,x} + dim {x}‾ > 1` at every point (Serre's
condition (S₂) and the dimension formula). -/
theorem depthAddDimGtOneOutsideSupport_of_isNormalScheme [IsIntegral X]
    (hX : ExposeI.IsNormalScheme X) (h2 : 2 ≤ topologicalKrullDim X) (Y : X.IdealSheafData) :
    Stacks.FundamentalGroup.DepthAddDimGtOneOutsideSupport X Y := by
  intro x _
  have : IsNoetherianRing (CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormal X := ⟨fun x ↦ (hX x).1, fun x ↦ (hX x).2⟩
  have hS2 := ((isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one X).mp
    inferInstance).1 x
  have hdim := h2.trans
    (topologicalKrullDim_le_ringKrullDim_stalk_add_topologicalKrullDim_closure f x)
  have hc : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({x} : Set X)) :=
    le_trans (WithBot.coe_le_coe.mpr (zero_le (a := (f.residueFieldTrdeg x).toENat)))
      (toENat_residueFieldTrdeg_le_topologicalKrullDim_closure (Field.toIsField k) f x)
  -- `2 ≤ depth + dim`, in `WithBot ℕ∞`
  have key : ((2 : ℕ) : WithBot ℕ∞) ≤
      (Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) : WithBot ℕ∞) + Stacks.Algebraization.dimClosureAt X x := by
    change ((2 : ℕ) : WithBot ℕ∞) ≤ _ + topologicalKrullDim (closure ({x} : Set X))
    rcases le_total ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) with h | h
    · rw [min_eq_left h] at hS2
      exact hS2.trans (le_add_of_nonneg_right hc)
    · rw [min_eq_right h] at hS2
      exact le_trans (by exact_mod_cast hdim) (add_le_add_left hS2 _)
  -- the same inequality in the extended integers
  have hm := Stacks.Algebraization.krullDimToEInt_mono key
  rw [Stacks.Algebraization.krullDimToEInt_add, Stacks.Algebraization.krullDimToEInt_coe] at hm
  refine lt_of_lt_of_le ?_ hm
  change ((1 : ℤ) : EInt) < ((2 : ℤ) : EInt)
  exact WithBotTop.coe_lt_coe.mpr (by norm_num)

include f in
/-- At a point `x` of an integral scheme `X` locally of finite type over a field, all of whose
local rings are regular: `dim X ≤ depth 𝒪_{X,x} + dim {x}‾` (a regular local ring is
Cohen–Macaulay). -/
private lemma topologicalKrullDim_le_depth_add_dimClosureAt [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (x : X) :
    topologicalKrullDim X ≤
      (Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) : WithBot ℕ∞) + Stacks.Algebraization.dimClosureAt X x := by
  have := hX x
  have hcm : (Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) :=
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (X.presheaf.stalk x)).2
  rw [hcm]
  exact topologicalKrullDim_le_ringKrullDim_stalk_add_topologicalKrullDim_closure f x

include f in
/-- The hypothesis of [Stacks, Tag 0ELE] for a regular integral scheme `X` of dimension `≥ 3`,
locally of finite type over a field: `depth 𝒪_{X,x} + dim {x}‾ > 2` at every point. -/
theorem depthAddDimGtTwoOutsideSupport_of_isRegularLocalRing [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X)
    (Y : X.IdealSheafData) :
    Stacks.FundamentalGroup.DepthAddDimGtTwoOutsideSupport X Y := by
  intro x _
  have key : ((3 : ℕ) : WithBot ℕ∞) ≤
      (Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) : WithBot ℕ∞) + Stacks.Algebraization.dimClosureAt X x :=
    le_trans (by exact_mod_cast h3) (topologicalKrullDim_le_depth_add_dimClosureAt f hX x)
  have hm := Stacks.Algebraization.krullDimToEInt_mono key
  rw [Stacks.Algebraization.krullDimToEInt_add, Stacks.Algebraization.krullDimToEInt_coe] at hm
  refine lt_of_lt_of_le ?_ hm
  change ((2 : ℤ) : EInt) < ((3 : ℤ) : EInt)
  exact WithBotTop.coe_lt_coe.mpr (by norm_num)

include f in
/-- The local ring of an integral scheme `X` of dimension `≥ 3`, locally of finite type
over a field, at a closed point has dimension at least `2` (in fact `dim X`). -/
private lemma two_le_ringKrullDim_stalk_of_isClosed [IsIntegral X] (h3 : 3 ≤ topologicalKrullDim X)
    {x : X} (hx : IsClosed ({x} : Set X)) : 2 ≤ ringKrullDim (X.presheaf.stalk x) := by
  have h := h3.trans
    (topologicalKrullDim_le_ringKrullDim_stalk_add_topologicalKrullDim_closure f x)
  rw [hx.closure_eq] at h
  have h0 : topologicalKrullDim ({x} : Set X) ≤ 0 :=
    topologicalKrullDim_zero_of_discreteTopology ({x} : Set X)
  have h4 : (3 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
    simpa using h.trans (add_le_add_right h0 _)
  exact le_trans (by norm_num) h4

end Depth

section Lefschetz

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
  (hL : Stacks.Ample.IsAmple X L) (s : Γ(L, ⊤))

include f hL in
/-- X.2.10–2.11, the key assertion ([Stacks, Tag 0ELC]): let `X` be a normal integral scheme of
dimension `≥ 2`, proper over a field `k`, `L` an ample invertible sheaf on `X`, `s` a global
section of `L` and `Y = Z(s)` its zero scheme. Then the inverse image functor `X' ↦ X' ×_X Y` from
the étale coverings of `X` to those of `Y` is fully faithful.

Compared with SGA: `Y = X ×_{ℙʳ} H` for a morphism `g : X ⟶ ℙʳ_k` and a hyperplane `H` is of this
form when `g` is finite (see the module docstring). -/
theorem fullyFaithful_pullback_zeroScheme [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) :
    Nonempty (FEt.pullback (zeroScheme X L s).subschemeι).FullyFaithful :=
  Stacks.FundamentalGroup.fullyFaithful_finiteEtaleBaseChange_zeroScheme_of_depthAddDim k f L hL s
    (depthAddDimGtOneOutsideSupport_of_isNormalScheme f hX h2 _)

include f hL in
/-- X.2.10, first assertion, for every section `s` of an ample invertible sheaf `L` on a normal
integral scheme `X` of dimension `≥ 2`, proper over a field: the zero scheme `Y = Z(s)` is
connected. SGA: `Y = X ×_{ℙʳ} H` for `g : X ⟶ ℙʳ_k` with `dim g(X) ≥ 2`, which is this situation
when `g` is finite. -/
theorem connectedSpace_zeroScheme [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) : ConnectedSpace (zeroScheme X L s).subscheme := by
  obtain ⟨h⟩ := fullyFaithful_pullback_zeroScheme k f L hL s hX h2
  have := h.full
  have := h.faithful
  exact connectedSpace_of_full_of_faithful_pullback (zeroScheme X L s).subschemeι

include f hL in
/-- X.2.11, for every section `s` of an ample invertible sheaf `L` on a normal integral scheme `X`
of dimension `≥ 2`, proper over a field, with zero scheme `Y = Z(s)`: for every connected étale
covering `X'` of `X`, the induced covering `Y' = X' ×_X Y` of `Y` is connected. SGA:
`Y = X ×_{ℙʳ} H` for `g : X ⟶ ℙʳ_k` with `dim g(X) ≥ 2`, which is this situation when `g` is
finite. -/
theorem connectedSpace_pullback_zeroScheme [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) (X' : FEt X) [ConnectedSpace X'.left] :
    ConnectedSpace ↥(pullback X'.hom (zeroScheme X L s).subschemeι) := by
  obtain ⟨h⟩ := fullyFaithful_pullback_zeroScheme k f L hL s hX h2
  have := h.full
  have := connectedSpace_zeroScheme k f L hL s hX h2
  exact connectedSpace_pullback_of_full (zeroScheme X L s).subschemeι X'

include f hL in
/-- X.2.10, second assertion, for every section `s` of an ample invertible sheaf `L` on a normal
integral scheme `X` of dimension `≥ 2`, proper over a field, with zero scheme `i : Y = Z(s) ⟶ X`:
for every geometric point `y` of `Y`, the homomorphism `π₁(Y, y) → π₁(X, i(y))` is surjective.
SGA: `Y = X ×_{ℙʳ} H` for `g : X ⟶ ℙʳ_k` with `dim g(X) ≥ 2`, which is this situation when `g` is
finite. -/
theorem surjective_map_zeroScheme [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ (zeroScheme X L s).subscheme) :
    Function.Surjective (etaleFundamentalGroup.map Ω (zeroScheme X L s).subschemeι y) := by
  obtain ⟨h⟩ := fullyFaithful_pullback_zeroScheme k f L hL s hX h2
  have := h.full
  have := connectedSpace_zeroScheme k f L hL s hX h2
  exact surjective_map_of_full (zeroScheme X L s).subschemeι Ω y

include f hL in
/-- X.2.13 (the Lefschetz theorem; [Stacks, Tag 0ELE]), on étale coverings: let `X` be an integral
scheme of dimension `≥ 3`, proper over a field `k`, all of whose local rings are regular, `L` an
ample invertible sheaf on `X`, `s` a global section of `L` and `Y = Z(s)`. Then `X' ↦ X' ×_X Y`
is an equivalence from the étale coverings of `X` to those of `Y`.

Compared with SGA: `Y = X ×_{ℙʳ} H` for an immersion `g : X ⟶ ℙʳ_k` and a hyperplane `H` is of
this form, with `L = g^*𝒪(1)` (see the module docstring); `k` is any field. -/
theorem isEquivalence_pullback_zeroScheme [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X) :
    (FEt.pullback (zeroScheme X L s).subschemeι).IsEquivalence :=
  Stacks.FundamentalGroup.isEquivalence_finiteEtaleBaseChange_zeroScheme_of_hasPurity_of_depth
    k f L hL s (depthAddDimGtTwoOutsideSupport_of_isRegularLocalRing f hX h3 _)
    fun x _ hx ↦
      have := hX x
      hasPurity_of_isRegularLocalRing _ (two_le_ringKrullDim_stalk_of_isClosed f h3 hx)

include f hL in
/-- X.2.13, connectedness: under the hypotheses of `isEquivalence_pullback_zeroScheme`, `Y = Z(s)`
is connected. -/
theorem connectedSpace_zeroScheme_of_isRegularLocalRing [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X) :
    ConnectedSpace (zeroScheme X L s).subscheme := by
  have := isEquivalence_pullback_zeroScheme k f L hL s hX h3
  exact connectedSpace_of_full_of_faithful_pullback (zeroScheme X L s).subschemeι

include f hL in
/-- X.2.13 (the Lefschetz theorem; [Stacks, Tag 0ELE]): let `X` be an integral scheme of dimension
`≥ 3`, proper over a field `k`, all of whose local rings are regular, `L` an ample invertible
sheaf on `X`, `s` a global section of `L` and `i : Y = Z(s) ⟶ X` its zero scheme. Then for every
geometric point `y` of `Y`, `π₁(Y, y) → π₁(X, i(y))` is an isomorphism.

Compared with SGA: `Y = X ×_{ℙʳ} H` for an immersion `g : X ⟶ ℙʳ_k` and a hyperplane `H` is of
this form, with `L = g^*𝒪(1)` (see the module docstring); `k` is any field. -/
theorem bijective_map_zeroScheme [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X)
    (Ω : Type u) [Field Ω] (y : Spec (.of Ω) ⟶ (zeroScheme X L s).subscheme) :
    Function.Bijective (etaleFundamentalGroup.map Ω (zeroScheme X L s).subschemeι y) := by
  have := isEquivalence_pullback_zeroScheme k f L hL s hX h3
  exact bijective_map_of_isEquivalence (zeroScheme X L s).subschemeι Ω y

end Lefschetz

end SGA.SGA1.ExposeX
