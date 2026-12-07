/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ExtLocallyFree
import SGA.Foundations.QuasiCoherent.Pullback
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorHomAdjunction
import StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Natural
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaLocal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeTFAE

/-!
# `Ext(E, j_* K ⊗ E)` as the cohomology of a closed subscheme

Let `j : X₀ ⟶ X` be a closed immersion of schemes, `E` a finite locally free sheaf on `X` and `K` a
quasi-coherent module on `X₀`. Then (`Scheme.extTensorPushforwardAddEquiv`)

`Ext^n(E, j_* K ⊗ E) ≅ H^n(X₀, ℋom(j^* E, K ⊗ j^* E))`.

We also identify `ℋom(E, -)` with `- ⊗ E^∨` (`Scheme.sheafHomIsoTensorDual`).

## References

* Stacks Project, Tags 0FNV, 0FZE, 089W.
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Abelian

/-- Isomorphic objects have the same `Ext` groups, in the second variable. -/
noncomputable def extCongrRightAddEquiv {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    (A : C) {K L : C} (e : K ≅ L) (n : ℕ) : Ext.{w} A K n ≃+ Ext.{w} A L n where
  toFun x := x.comp (Ext.mk₀ e.hom) (add_zero n)
  invFun y := y.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp

end CategoryTheory.Abelian

namespace AlgebraicGeometry.Scheme

attribute [local instance] HasExt.standard

variable {X : Scheme.{u}} (E : Stacks.Duality.LocallyFreeTwist.Mod X)
  [hfree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

include hfree in
lemma isQuasicoherent_of_locallyFree : SheafOfModules.IsQuasicoherent E :=
  Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E

/-- `ℋom(E, -)`, for an `𝒪_X`-module `E`. -/
noncomputable abbrev sheafHomFunctor (E : Stacks.Duality.LocallyFreeTwist.Mod X) :
    Stacks.Duality.LocallyFreeTwist.Mod X ⥤ Stacks.Duality.LocallyFreeTwist.Mod X :=
  Stacks.SheafOfModules.InternalHom.internalHomSecondFunctor.{u, u, u, u}
    (Opens.grothendieckTopology X.carrier) (Stacks.Duality.LocallyFreeTwist.R X) E

/-- `ℋom(E, K) ≅ K ⊗ E^∨` for a finite locally free sheaf `E`. -/
noncomputable def sheafHomIsoTensorDual :
    sheafHomFunctor E ≅ tensorRightFunctor (locallyFreeDual E) :=
  Adjunction.rightAdjointUniq
    (Stacks.SheafOfModules.InternalHom.sheafTensorRightHomAdjunction
      (Stacks.Duality.LocallyFreeTwist.R X) E)
    (Stacks.Duality.LocallyFreeTwist.twistAdjunction E)


section ClosedSubscheme

variable {X₀ : Scheme.{u}} (j : X₀ ⟶ X) [IsClosedImmersion j]

/-- The projection formula, for a closed immersion `j : X₀ ⟶ X` and quasi-coherent modules:
`j_* K ⊗ F ≅ j_*(K ⊗ j^* F)`. -/
noncomputable def pushforwardTensorIso (K : X₀.Modules) (F : X.Modules) (hK : K.IsQuasicoherent)
    (hF : F.IsQuasicoherent) :
    (tensorRightFunctor F).obj ((Scheme.Modules.pushforward j).obj K) ≅
      (Scheme.Modules.pushforward j).obj
        ((tensorRightFunctor ((Scheme.Modules.pullback j).obj F)).obj K) :=
  Stacks.AlgebraicGeometry.ProjectionFormula.projectionFormulaIsoOfQuasicoherent j K F hK hF

omit [IsClosedImmersion j] in
include hfree in
lemma isFiniteLocallyFree_pullback_obj :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback j).obj E) := by
  let F : X.Modules := E
  have hF : F.IsQuasicoherent := isQuasicoherent_of_locallyFree E
  have h := ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae F).out 4 3).mp hfree
  have hF' : ((Scheme.Modules.pullback j).obj F).IsQuasicoherent := inferInstance
  exact ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae
    ((Scheme.Modules.pullback j).obj F)).out 3 4 rfl rfl).mp
    ⟨@Scheme.Modules.isLocallyFree_pullback _ _ j _ h.1,
      @Scheme.Modules.isFiniteType_pullback _ _ j _ h.2⟩

variable (K : X₀.Modules) (hK : K.IsQuasicoherent)

/-- `ℋom(E, j_* K ⊗ E) ≅ j_* ℋom(j^* E, K ⊗ j^* E)`, for a closed immersion `j : X₀ ⟶ X`, a finite
locally free sheaf `E` on `X` and a quasi-coherent module `K` on `X₀`. -/
noncomputable def sheafHomTensorPushforwardIso :
    (tensorRightFunctor (locallyFreeDual E)).obj ((tensorRightFunctor E).obj
        ((Scheme.Modules.pushforward j).obj K)) ≅
      (Scheme.Modules.pushforward j).obj
        ((sheafHomFunctor ((Scheme.Modules.pullback j).obj E)).obj
          ((tensorRightFunctor ((Scheme.Modules.pullback j).obj E)).obj K)) :=
  let E₀ : Stacks.Duality.LocallyFreeTwist.Mod X₀ := (Scheme.Modules.pullback j).obj E
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E₀ :=
    isFiniteLocallyFree_pullback_obj E j
  have hE : SheafOfModules.IsQuasicoherent E := isQuasicoherent_of_locallyFree E
  have hE' : SheafOfModules.IsQuasicoherent (locallyFreeDual E) :=
    @isQuasicoherent_of_locallyFree X (locallyFreeDual E)
      (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf (X := X) E hfree)
  let M := (tensorRightFunctor E₀).obj K
  have hM : SheafOfModules.IsQuasicoherent M :=
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent X₀.toRingedSpace K E₀ hK
      (isQuasicoherent_of_locallyFree E₀)
  (tensorRightFunctor (locallyFreeDual E)).mapIso (pushforwardTensorIso j K E hK hE) ≪≫
    pushforwardTensorIso j M (locallyFreeDual E) hM hE' ≪≫
    (Scheme.Modules.pushforward j).mapIso
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          (Stacks.Duality.LocallyFreeTwist.R X₀)).obj M).mapIso
        (Stacks.FundamentalGroup.pullbackDualSheafIso j E hfree) ≪≫
      (sheafHomIsoTensorDual E₀).symm.app M)

omit [IsClosedImmersion j] in
lemma isQuasicoherent_sheafHom_tensor (K : X₀.Modules) (hK : K.IsQuasicoherent) :
    SheafOfModules.IsQuasicoherent ((sheafHomFunctor ((Scheme.Modules.pullback j).obj E)).obj
      ((tensorRightFunctor ((Scheme.Modules.pullback j).obj E)).obj K)) := by
  let E₀ : Stacks.Duality.LocallyFreeTwist.Mod X₀ := (Scheme.Modules.pullback j).obj E
  have hE₀ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E₀ :=
    isFiniteLocallyFree_pullback_obj E j
  let M := (tensorRightFunctor E₀).obj K
  have hM : SheafOfModules.IsQuasicoherent M :=
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent X₀.toRingedSpace K E₀ hK
      (isQuasicoherent_of_locallyFree E₀)
  have hE' : SheafOfModules.IsQuasicoherent (locallyFreeDual E₀) :=
    @isQuasicoherent_of_locallyFree X₀ (locallyFreeDual E₀)
      (Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf (X := X₀) E₀ hE₀)
  exact (SheafOfModules.isQuasicoherent X₀.ringCatSheaf).prop_of_iso
    ((sheafHomIsoTensorDual E₀).symm.app M)
    (@AlgebraicGeometry.tensorSheaf_isQuasicoherent X₀.toRingedSpace M (locallyFreeDual E₀) hM hE')

/-- `Ext^n(E, j_* K ⊗ E) ≅ H^n(X₀, ℋom(j^* E, K ⊗ j^* E))`, for a closed immersion `j : X₀ ⟶ X`, a
finite locally free sheaf `E` on `X` and a quasi-coherent module `K` on `X₀`. -/
noncomputable def extTensorPushforwardAddEquiv (n : ℕ) :
    Abelian.Ext.{u + 1} E ((tensorRightFunctor E).obj
        (show Stacks.Duality.LocallyFreeTwist.Mod X from (Scheme.Modules.pushforward j).obj K)) n ≃+
      _root_.Hgroup (structureSheafRing X₀.toRingedSpace) ⊤ n
        ((sheafHomFunctor ((Scheme.Modules.pullback j).obj E)).obj
          ((tensorRightFunctor ((Scheme.Modules.pullback j).obj E)).obj K)) :=
  let G : X₀.Modules := (sheafHomFunctor ((Scheme.Modules.pullback j).obj E)).obj
    ((tensorRightFunctor ((Scheme.Modules.pullback j).obj E)).obj K)
  haveI : G.IsQuasicoherent := isQuasicoherent_sheafHom_tensor E j K hK
  (extAddEquivCohomologyOfLocallyFree E _ n).trans
    ((((_root_.Hfunctor (structureSheafRing X.toRingedSpace) ⊤ n).mapIso
      (sheafHomTensorPushforwardIso E j K hK)) ≪≫
    (Stacks.AffineCohomologyPushforward.cohomologyIsoPushforwardOfAffine j G
      n).symm).addCommGroupIsoToAddEquiv)

end ClosedSubscheme

end AlgebraicGeometry.Scheme
