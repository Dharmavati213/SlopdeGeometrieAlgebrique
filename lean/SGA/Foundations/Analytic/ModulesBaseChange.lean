/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesCohomology

/-!
# The base change morphism of a commutative square of locally ringed spaces

For a commutative square of morphisms of locally ringed spaces
```
X' --i'--> P'
|φX        |φP
v          v
X  --i-->  P
```
(`w : i' ≫ φP = φX ≫ i`) and an `𝒪_X`-module `F`, the *base change morphism*
`φP^* (i_* F) ⟶ i'_* (φX^* F)` (`LocallyRingedSpace.Modules.baseChangeMap w F`) is the adjoint,
for `φP^* ⊣ φP_*`, of `i_* F ⟶ i_* φX_* φX^* F = φP_* i'_* φX^* F`, the direct image along `i` of
the unit of `φX^* ⊣ φX_*` (`unit_comp_pushforward_map_baseChangeMap`). Pushforwards compose
definitionally; `LocallyRingedSpace.Modules.pushforwardCongr` transports along `w`.

This is the morphism `(i_* F)^an ⟶ i^an_* F^an` of GAGA (Serre, *GAGA*, §3, prop. 10; SGA 1 XII.4)
for a closed immersion `i` of `ℂ`-schemes, `φX`, `φP` the canonical morphisms `X^an → X`,
`P^an → P` and `i' = i^an`.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}}

/-- Pushforwards along equal morphisms of locally ringed spaces are isomorphic. -/
def pushforwardCongr {f g : X ⟶ Y} (h : f = g) : pushforward f ≅ pushforward g := by
  subst h
  exact Iso.refl _

@[simp]
lemma pushforwardCongr_refl (f : X ⟶ Y) : pushforwardCongr (rfl : f = f) = Iso.refl _ :=
  rfl

lemma pushforwardCongr_hom_app_val_app {f g : X ⟶ Y} (h : f = g) (M : X.Modules)
    (U : (Opens Y)ᵒᵖ) (s : ((pushforward f).obj M).val.obj U) :
    ((pushforwardCongr h).hom.app M).val.app U s =
      M.val.presheaf.map (eqToHom (by subst h; rfl)) s := by
  subst h
  change s = M.val.presheaf.map (𝟙 _) s
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma pushforwardCongr_trans {f g k : X ⟶ Y} (h : f = g) (h' : g = k) :
    pushforwardCongr h ≪≫ pushforwardCongr h' = pushforwardCongr (h.trans h') := by
  subst h h'
  rfl

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'}

/-- The adjoint `i_* F ⟶ φP_* i'_* φX^* F` of the base change morphism: the direct image along `i`
of the unit `F ⟶ φX_* φX^* F`, followed by `i_* φX_* = (φX ≫ i)_* = (i' ≫ φP)_* = φP_* i'_*`. -/
def baseChangeAdjoint (w : i' ≫ φP = φX ≫ i) (F : X.Modules) :
    (pushforward i).obj F ⟶ (pushforward φP).obj ((pushforward i').obj ((pullback φX).obj F)) :=
  (pushforward i).map ((pullbackPushforwardAdjunction φX).unit.app F) ≫
    (pushforwardCongr w.symm).hom.app ((pullback φX).obj F)

/-- The base change morphism `φP^* (i_* F) ⟶ i'_* (φX^* F)` of a commutative square
`i' ≫ φP = φX ≫ i` of locally ringed spaces: the adjoint of `baseChangeAdjoint w F`. -/
def baseChangeMap (w : i' ≫ φP = φX ≫ i) (F : X.Modules) :
    (pullback φP).obj ((pushforward i).obj F) ⟶ (pushforward i').obj ((pullback φX).obj F) :=
  ((pullbackPushforwardAdjunction φP).homEquiv _ _).symm (baseChangeAdjoint w F)

/-- The defining property of the base change morphism: its adjoint is `baseChangeAdjoint w F`,
the direct image along `i` of the unit of `φX^* ⊣ φX_*`. -/
lemma unit_comp_pushforward_map_baseChangeMap (w : i' ≫ φP = φX ≫ i) (F : X.Modules) :
    (pullbackPushforwardAdjunction φP).unit.app ((pushforward i).obj F) ≫
        (pushforward φP).map (baseChangeMap w F) = baseChangeAdjoint w F :=
  ((pullbackPushforwardAdjunction φP).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

lemma homEquiv_baseChangeMap (w : i' ≫ φP = φX ≫ i) (F : X.Modules) :
    (pullbackPushforwardAdjunction φP).homEquiv _ _ (baseChangeMap w F) =
      baseChangeAdjoint w F :=
  Equiv.apply_symm_apply _ _

/-- On sections over an open `V` of `P`, the adjoint of the base change morphism sends
`s ∈ F(i⁻¹ V)` to the image of `s` under the unit `F ⟶ φX_* φX^* F`, transported from
`φX⁻¹ (i⁻¹ V)` to `i'⁻¹ (φP⁻¹ V)`. -/
lemma baseChangeAdjoint_val_app (w : i' ≫ φP = φX ≫ i) (F : X.Modules) (V : (Opens P)ᵒᵖ)
    (s : ((pushforward i).obj F).val.obj V) :
    (baseChangeAdjoint w F).val.app V s =
      ((pullback φX).obj F).val.presheaf.map (eqToHom (by
        change op ((Opens.map (φX ≫ i).base).obj V.unop) =
          op ((Opens.map (i' ≫ φP).base).obj V.unop)
        rw [w]))
        (((pullbackPushforwardAdjunction φX).unit.app F).val.app
          (op ((Opens.map i.base).obj V.unop)) s) :=
  pushforwardCongr_hom_app_val_app w.symm _ _ _

end AlgebraicGeometry.LocallyRingedSpace.Modules
