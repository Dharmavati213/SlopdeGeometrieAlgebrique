/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.ProjectiveLefschetz
import SGA.Foundations.Dimension.CodimDepth
import StacksFrontier.AlgebraicGeometry.FormalGeometry.LefschetzZeroSchemeComparison
import StacksFrontier.RingTheory.Depth.FlatLocalHom

/-!
# SGA 2, Exposé XII: depth at closed points and the Stacks hypotheses `depth + dim > σ`

The statements of SGA 2 XII put depth conditions at the *closed* points of a projective scheme
`X` over a field ("`F` is of depth `> n` at the closed points of `X`"), while the Lefschetz
theorems of the Stacks Project ([Stacks, Tag 0EL1], [Stacks, Tag 0EL2], …) ask
`depth(F_x) + dim {x}‾ > σ` at every point `x` off the hyperplane section. This file turns the
first into the second, for a coherent module `F` on a scheme `X` locally of finite type over a
field:

* `sheafDepthAt_add_dimClosureAt_le_of_specializes`: along a generization `x ⤳ y`,
  `depth F_y + dim {y}‾ ≤ depth F_x + dim {x}‾` ([Stacks, Tag 0FCC] and the dimension formula);
* `le_sheafDepthAt_add_dimClosureAt_of_isClosed`: if `depth F_y ≥ n` at the closed points `y` of
  a closed set `Z`, then `depth F_x + dim {x}‾ ≥ n` at every `x` whose closure meets `Z`;
* `lt_sheafDepthAt_add_of_lt_sheafDepthAt`: the same in the extended integers of [Stacks, Tag 0EL1].

It also proves the inequality (16) of XII.2.5, `depth F_x ≥ depth F_{s,x}` for `F` flat over the
base (`depth_quotient_le_depth_of_flat`, from [Stacks, Tag 0338]). These are the module analogues
of `SGA.SGA2.ExposeX.depth_add_dimClosureAt_le_of_specializes` (for `𝒪_X`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (dimClosureAt enatToEInt krullDimToEInt sheafDepthAt)

section Specializes

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

include f in
/-- On a scheme locally of finite type over a field, `depth F_x + dim {x}‾` does not drop along a
generization `x ⤳ y`, for `F` coherent: `depth F_y + dim {y}‾ ≤ depth F_x + dim {x}‾`. This is
[Stacks, Tag 0FCC] for the stalk `F_x`, a localization of `F_y` at the prime `𝔭` of `x`, with
`dim 𝒪_{X,y}/𝔭 + dim {y}‾ = dim {x}‾`. -/
theorem sheafDepthAt_add_dimClosureAt_le_of_specializes (F : X.Modules)
    [hF : SheafOfModules.IsCoherent F] {x y : X} (h : x ⤳ y) :
    (sheafDepthAt F y : WithBot ℕ∞) + dimClosureAt X y ≤
      (sheafDepthAt F x : WithBot ℕ∞) + dimClosureAt X x := by
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := Stacks.ModuleStalkSpecialization.stalkModule F y
  let := Stacks.ModuleStalkSpecialization.stalkModule F x
  let := Stacks.ModuleStalkSpecialization.stalkSpecializesModule F h
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  have hfin : Module.Finite (X.presheaf.stalk y) (F.presheaf.stalk y) :=
    Scheme.Modules.finite_stalk_of_isCoherent F y
  have htower : IsScalarTower (X.presheaf.stalk y) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hloc := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have hmod := Stacks.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes F h
  set P := (maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y) with hP
  have key := Module.depth_le_depth_localized_add_ringKrullDim_quotient
    (F.presheaf.stalk y) P (X.presheaf.stalk x) (F.presheaf.stalk x)
    (Stacks.ModuleStalkSpecialization.stalkSpecializesₗ F h)
  have hPx : X.fromSpecStalk y ⟨P, inferInstance⟩ = x := by
    have e := congrArg (fun g : Spec (X.presheaf.stalk x) ⟶ X => g.base (closedPoint _))
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
    simp only [Scheme.Hom.comp_base, Scheme.fromSpecStalk_closedPoint] at e
    exact Eq.trans rfl e
  have hdim := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k f y ⟨P, inferInstance⟩
  rw [hPx] at hdim
  calc _ ≤ ((sheafDepthAt F x : WithBot ℕ∞) + ringKrullDim (X.presheaf.stalk y ⧸ P)) +
          dimClosureAt X y := add_le_add key le_rfl
    _ = _ := by rw [add_assoc, ← hdim]

variable [CompactSpace X]

include f in
/-- If `depth F_y ≥ n` at every closed point `y` of a closed set `Z`, then
`depth F_x + dim {x}‾ ≥ n` at every `x` whose closure meets `Z` (`X` quasi-compact, locally of
finite type over a field, `F` coherent). -/
theorem le_sheafDepthAt_add_dimClosureAt_of_isClosed (F : X.Modules)
    [SheafOfModules.IsCoherent F] (n : ℕ) {x : X} {Z : Set X} (hZ : IsClosed Z)
    (hxZ : (Z ∩ closure ({x} : Set X)).Nonempty)
    (h : ∀ y ∈ Z, IsClosed ({y} : Set X) → (n : ℕ∞) ≤ sheafDepthAt F y) :
    ((n : ℕ) : WithBot ℕ∞) ≤ (sheafDepthAt F x : WithBot ℕ∞) + dimClosureAt X x := by
  obtain ⟨y, hy, hycl⟩ := (hZ.inter isClosed_closure).exists_closed_singleton hxZ
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy.2
  have hmono := sheafDepthAt_add_dimClosureAt_le_of_specializes f F hxy
  rw [Stacks.Algebraization.dimClosureAt_eq_zero_of_closure_singleton_eq hycl.closure_eq,
    add_zero] at hmono
  exact le_trans (by exact_mod_cast h y hy.1 hycl) hmono

include f in
/-- SGA's "depth `> n` at the closed points" gives the hypothesis of [Stacks, Tag 0EL1] with
`σ = n`: `depth F_x + dim {x}‾ > n` at every point. -/
theorem lt_sheafDepthAt_add_of_lt_sheafDepthAt (F : X.Modules)
    [SheafOfModules.IsCoherent F] (n : ℕ)
    (h : ∀ y : X, IsClosed ({y} : Set X) → (n : ℕ∞) < sheafDepthAt F y) (x : X) :
    enatToEInt (sheafDepthAt F x) + krullDimToEInt (dimClosureAt X x) > ((n : ℤ) : EInt) := by
  have key := le_sheafDepthAt_add_dimClosureAt_of_isClosed f F (n + 1) isClosed_univ
    ⟨x, trivial, subset_closure rfl⟩ fun y _ hy => Order.add_one_le_of_lt (h y hy)
  have hm := Stacks.Algebraization.krullDimToEInt_mono key
  rw [Stacks.Algebraization.krullDimToEInt_add, Stacks.Algebraization.krullDimToEInt_coe] at hm
  refine lt_of_lt_of_le ?_ hm
  change ((n : ℤ) : EInt) < (((n + 1 : ℕ) : ℤ) : EInt)
  exact WithBotTop.coe_lt_coe.mpr (by omega)

end Specializes

section Flat

/-- XII (16): let `A → B` be a flat local homomorphism of noetherian local rings and `N` a finite
`B`-module flat over `A`. Then `depth_B (N / 𝔪_A N) ≤ depth_B N`: the depth of the fibre module
`F_{s,x}` bounds the depth of `F_x` ([Stacks, Tag 0338] with `M = A`). -/
theorem depth_quotient_le_depth_of_flat {A B N : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] [Module.Finite B N] [Module.Flat A N] :
    Module.depth B (maximalIdeal B)
        (N ⧸ ((maximalIdeal A).map (algebraMap A B) • (⊤ : Submodule B N))) ≤
      Module.depth B (maximalIdeal B) N := by
  have key := Module.depth_tensorProduct_of_flat (R := A) (S := B) (M := A) (N := N)
  rw [Module.depth_eq_depth_of_linearEquiv _
    (TensorProduct.AlgebraTensorModule.rid A B N)] at key
  rw [key]
  exact le_add_self

end Flat

end SGA.SGA2.ExposeXII
