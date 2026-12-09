/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.Grp

/-!
# SGA 4, Exposé III, 2.4: `u^*` and `u_*` on group objects

Let `u : C → D` be a cocontinuous functor. The functor `u_* : C~ → D~` is a right adjoint, so it
commutes with all projective limits; its left adjoint `u^*` commutes with finite projective limits
(III 2.3, `Functor.sheafPullbackCocontinuous`). So both extend to group objects
(`Functor.mapGrp`, with the monoidal structures given by the finite products), the extensions are
adjoint (`grpAdjunctionCocontinuous`), and they commute with the functors "underlying sheaf"
(`mapGrp_comp_forget_pullback`, `mapGrp_comp_forget_pushforward`, which hold by definition).

SGA states this for every kind of algebraic structure `γ` defined by finite projective limits; we
do it for groups, the case used later (abelian groups are `Functor.mapAddGrp`, likewise).
-/

universe w w' v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite MonoidalCategory

namespace SGA.SGA4.ExposeIII

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type w) [Category.{w'} A] [CartesianMonoidalCategory A] (u : C ⥤ D)
  [u.IsCocontinuous J K] [HasSheafify J A] [HasFiniteLimits A]
  [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]

attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

/-- III 2.4: `u_*`, a right adjoint, commutes with finite products. -/
instance preservesFiniteProducts_pushforwardCocontinuous :
    PreservesFiniteProducts (u.sheafPushforwardCocontinuous A J K) :=
  have := (u.sheafAdjunctionPullbackCocontinuous A J K).rightAdjoint_preservesLimits
  inferInstance

/-- III 2.4: `u^*` commutes with finite products (it is exact, III 2.3). -/
instance preservesFiniteProducts_pullbackCocontinuous :
    PreservesFiniteProducts (u.sheafPullbackCocontinuous A J K) :=
  inferInstance

/-- **III 2.4**: for a cocontinuous `u`, the extensions of `u^*` and `u_*` to sheaves of groups are
adjoint. -/
noncomputable def grpAdjunctionCocontinuous :
    (u.sheafPullbackCocontinuous A J K).mapGrp ⊣ (u.sheafPushforwardCocontinuous A J K).mapGrp :=
  (u.sheafAdjunctionPullbackCocontinuous A J K).mapGrp

omit [u.IsCocontinuous J K] [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] in
/-- **III 2.4**: the extension of `u^*` to sheaves of groups commutes with "underlying sheaf". -/
theorem mapGrp_comp_forget_pullback :
    (u.sheafPullbackCocontinuous A J K).mapGrp ⋙ Grp.forget _ =
      Grp.forget _ ⋙ u.sheafPullbackCocontinuous A J K :=
  rfl

omit [HasFiniteLimits A] in
/-- **III 2.4**: the extension of `u_*` to sheaves of groups commutes with "underlying sheaf". -/
theorem mapGrp_comp_forget_pushforward :
    (u.sheafPushforwardCocontinuous A J K).mapGrp ⋙ Grp.forget _ =
      Grp.forget _ ⋙ u.sheafPushforwardCocontinuous A J K :=
  rfl

end SGA.SGA4.ExposeIII
