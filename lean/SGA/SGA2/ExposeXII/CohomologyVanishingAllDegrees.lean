/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.ProjectingCone
import SGA.SGA2.ExposeV.SupportedTopLocalCohomology
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.GeometricFibres

/-!
# SGA 2, Exposé XII, 1.2 and 1.3: the remaining degrees, and the first isomorphism of (6)

* `exists_isZero_projectiveTwist_iff_localCohomology_all`: XII.1.3, (i) ⇔ (iii), for every `i`. For `i > r`
  both conditions always hold.
* `forall_isZero_localCohomology_iff_pullback_all`: XII.1.3, (iii) ⇔ (iv), for every `i`.
* `extTwistAddEquiv`: XII.1.2 (6), `Extⁿ(X; F(-m), G) ≅ Extⁿ(X; F, G(m))`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeVI
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

section Dimension

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (r : ℕ)
  [SmoothOfRelativeDimension r f]

include f in
/-- A smooth scheme of relative dimension `r` over a field has dimension at most `r`. -/
theorem topologicalKrullDim_le_of_smoothOfRelativeDimension :
    topologicalKrullDim X ≤ (r : WithBot ℕ∞) := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun x ↦ ?_
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  exact (topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field r f x).le

include f in
/-- If `X` is smooth of relative dimension `r` over a field and the stalk of `F` at a closed point `x` is
finite, then the local cohomology of `F` at `x` vanishes in the degrees `> r`. -/
theorem isZero_localCohomology_of_lt (F : X.Modules) (i : ℕ) (hi : r < i)
    (x : X) (hx : IsClosed ({x} : Set X)) [Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x)] :
    IsZero ((_root_.localCohomology (maximalIdeal (X.presheaf.stalk x)) i).obj
      (ModuleCat.of _ (F.presheaf.stalk x))) := by
  have hf' : AlgebraicGeometry.Smooth f := SmoothOfRelativeDimension.smooth r f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hd : ringKrullDim (X.presheaf.stalk x) = r := by
    rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x hx]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field r f x
  exact ExposeV.localRing_localCohomology_isZero_of_supportDim_le
    (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)) r
    ((Module.supportDim_le_ringKrullDim _ _).trans hd.le) i hi

end Dimension

section ProjectiveSpace

variable (k : Type u) [Field k] (r : ℕ)

/-- **XII.1.3**, (i) ⇔ (iii), for every `i`: for `F` coherent on `X = ℙʳ_k`, `Hⁱ(X, F(-m)) = 0` for `m` large
if and only if `Hⁱ_x(F_x) = 0` for every closed point `x`. -/
theorem exists_isZero_projectiveTwist_iff_localCohomology_all
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [SheafOfModules.IsCoherent F]
    (i : ℕ) :
    (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (cohomologyOverField k (projectiveSpaceToSpec k r)
      (twistPow (projectiveTwist k r) F m) i)) ↔
      ∀ x : projectiveSpaceOver r (Spec (CommRingCat.of k)), IsClosed ({x} : Set _) →
        IsZero ((_root_.localCohomology (maximalIdeal
          ((projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf.stalk x)) i).obj
          (ModuleCat.of _ (F.presheaf.stalk x))) := by
  rcases le_or_gt i r with hi | hi
  · exact exists_isZero_projectiveTwist_iff_localCohomology k r F i hi
  · have hf : SmoothOfRelativeDimension r (projectiveSpaceToSpec k r) := inferInstance
    have : IsLocallyNoetherian (projectiveSpaceOver r (Spec (CommRingCat.of k))) :=
      LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec k r)
    have hfin (x) := AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F x
    refine iff_of_true ⟨0, fun m _ ↦ ?_⟩ fun x hx ↦
      isZero_localCohomology_of_lt (projectiveSpaceToSpec k r) r F i hi x hx
    exact isZero_cohomologyOverField_of_topologicalKrullDim_le k (projectiveSpaceToSpec k r) _
      (topologicalKrullDim_le_of_smoothOfRelativeDimension (projectiveSpaceToSpec k r) r) hi

/-- **XII.1.3**, (iii) ⇔ (iv), for every `i`. Compared with SGA, `π` is any smooth surjective morphism of
relative dimension `1` (in SGA: the projection of the punctured projecting cone). -/
theorem forall_isZero_localCohomology_iff_pullback_all {X' : Scheme.{u}}
    (π : X' ⟶ projectiveSpaceOver r (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 π]
    [Surjective π] (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules)
    [SheafOfModules.IsCoherent F] (i : ℕ) :
    (∀ x : projectiveSpaceOver r (Spec (CommRingCat.of k)), IsClosed ({x} : Set _) →
        IsZero ((_root_.localCohomology (maximalIdeal
          ((projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf.stalk x)) i).obj
          (ModuleCat.of _ (F.presheaf.stalk x)))) ↔
      ∀ y : X', IsClosed ({y} : Set X') →
        IsZero ((_root_.localCohomology (maximalIdeal (X'.presheaf.stalk y)) (i + 1)).obj
          (ModuleCat.of _ (((Scheme.Modules.pullback π).obj F).presheaf.stalk y))) := by
  rcases le_or_gt i r with hi | hi
  · exact forall_isZero_localCohomology_iff_pullback k r π F i hi
  · have hf : SmoothOfRelativeDimension r (projectiveSpaceToSpec k r) := inferInstance
    have hg : SmoothOfRelativeDimension (1 + r) (π ≫ projectiveSpaceToSpec k r) := inferInstance
    have hπ : AlgebraicGeometry.Smooth π := SmoothOfRelativeDimension.smooth 1 π
    have : IsLocallyNoetherian (projectiveSpaceOver r (Spec (CommRingCat.of k))) :=
      LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec k r)
    have hg' : AlgebraicGeometry.Smooth (π ≫ projectiveSpaceToSpec k r) :=
      SmoothOfRelativeDimension.smooth (1 + r) _
    have : IsLocallyNoetherian X' :=
      LocallyOfFiniteType.isLocallyNoetherian (π ≫ projectiveSpaceToSpec k r)
    have hfin (x) := AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F x
    have hfin' (y : X') : Module.Finite (X'.presheaf.stalk y)
        (((Scheme.Modules.pullback π).obj F).presheaf.stalk y) := by
      let A := (projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf.stalk (π y)
      let B := X'.presheaf.stalk y
      let : Algebra A B := (π.stalkMap y).hom.toAlgebra
      have hfinA : Module.Finite A (F.presheaf.stalk (π y)) := hfin (π y)
      have e : ((Scheme.Modules.pullback π).obj F).presheaf.stalk y ≃ₗ[B]
          B ⊗[A] F.presheaf.stalk (π y) := Scheme.Modules.pullbackStalkEquiv π F y
      exact Module.Finite.equiv e.symm
    exact iff_of_true
      (fun x hx ↦ isZero_localCohomology_of_lt (projectiveSpaceToSpec k r) r F i hi x hx)
      (fun y hy ↦ isZero_localCohomology_of_lt (π ≫ projectiveSpaceToSpec k r) (1 + r) _ (i + 1)
        (by omega) y hy)

end ProjectiveSpace

section Twist

/-- The isomorphism of `Ext` groups given by an isomorphism in the first variable. -/
private def extIsoLeft {C : Type*} [Category C] [Abelian C] [HasExt.{u} C] {A B : C} (e : A ≅ B) (Y : C)
    (n : ℕ) : Abelian.Ext.{u} B Y n ≃+ Abelian.Ext.{u} A Y n where
  toFun x := (Abelian.Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Abelian.Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by simp [Abelian.Ext.mk₀_comp_mk₀_assoc]
  right_inv x := by simp [Abelian.Ext.mk₀_comp_mk₀_assoc]
  map_add' x y := by simp

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
  AlgebraicGeometry.schemeModulesSymmetric

open MonoidalCategory

variable {X : Scheme.{u}} (L : X.Modules) [hLinv : Stacks.Ample.IsInvertibleModule X L]

/-- `F ≅ F(-m)(m)`. -/
def twistPowNegIso (F : X.Modules) (m : ℤ) : F ≅ twistPow L F (-m) ⊗ tensorPowScheme X L m :=
  (ρ_ F).symm ≪≫ whiskerLeftIso F (tensorPowSchemeNegIso L m).symm ≪≫
    (α_ F (tensorPowScheme X L (-m)) (tensorPowScheme X L m)).symm

/-- **XII.1.2** (6), the first isomorphism: `Extⁿ(X; F(-m), G) ≅ Extⁿ(X; F, G(m))`, for every `m` and every
invertible module `L`. It is the map that tensors an extension with `L^{⊗ m}`. Compared with SGA: `X` is any
scheme and `F`, `G` are any modules; the isomorphism is one of abelian groups. -/
def extTwistAddEquiv (F G : X.Modules) (n : ℕ) (m : ℤ) :
    Abelian.Ext.{u} (twistPow L F (-m)) G n ≃+ Abelian.Ext.{u} F (twistPow L G m) n :=
  have := isEquivalence_tensorRight_of_iso (tensorPowSchemeNegIso L m)
  have := additive_tensorRight_of_iso (tensorPowSchemeNegIso L m)
  have := preservesInjectiveObjects_tensorRight_of_iso (tensorPowSchemeNegIso L m)
  (AddEquiv.ofBijective ((tensorRight (tensorPowScheme X L m)).mapExtAddHom (twistPow L F (-m)) G n)
    (Functor.mapExt_bijective_of_preservesInjectiveObjects _ _ _ n)).trans
  (extIsoLeft (twistPowNegIso L F m) _ n)

end Twist

end SGA.SGA2.ExposeXII
