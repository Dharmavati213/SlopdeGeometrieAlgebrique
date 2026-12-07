/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.ExtAdjunction
import SGA.SGA2.ExposeXII.CohomologyVanishingAllDegrees
import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.CechAffineCover
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.ExtFromStructureSheaf
import StacksFrontier.AlgebraicGeometry.Duality.LocallyFreeTwist
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing

/-!
# Cohomology of negative twists on projective space over a ring

Let `W` be affine and noetherian, `P = ℙʳ_W`, and `q < r`.

* `isZero_Hgroup_projectiveSpace_of_neg`: `Hᵠ(P, 𝒪(m)) = 0` for `m < 0`.
* `exists_subsingleton_ext_tensorPowScheme`: for `G` coherent, `Extᵠ(G, 𝒪(m)) = 0` for `m` small.
* `exists_isZero_Hgroup_twistPow_of_isFiniteLocallyFree`: for `K` finite locally free,
  `Hᵠ(P, K(m)) = 0` for `m` small.

This is the first step of the proof of SGA 2 XII.1.5 in `RelativeDepthVanishing`. The second statement
follows from the first one by writing `G` as a quotient of a sum of sheaves `𝒪(d)`. The third one is the
second one for the dual of `K`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
  AlgebraicGeometry.schemeModulesSymmetric

open MonoidalCategory

section General

variable {X : Scheme.{u}}

/-- `Hᵠ(X, F) = 0` for the right derived functors with values in modules, and for those with values in
abelian groups. -/
theorem isZero_rightDerived_evaluation_iff (F : X.Modules) (q : ℕ) :
    IsZero (((SheafOfModules.evaluation.{u} X.ringCatSheaf (op ⊤)).rightDerived q).obj F) ↔
      IsZero (Hgroup X.ringCatSheaf ⊤ q F) := by
  refine ⟨fun h ↦ ?_,
    Stacks.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup X.ringCatSheaf ⊤ q F⟩
  obtain ⟨-, -, hopen⟩ := ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying
    (Opens.grothendieckTopology X) X.ringCatSheaf
  obtain ⟨eU, -⟩ := hopen ⊤
  have h1 : IsZero ((forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op ⊤))) AddCommGrpCat.{u}).obj
      (((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived q).obj F)) :=
    Functor.map_isZero _ h
  exact (h1.of_iso ((Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso
    X.ringCatSheaf ⊤ q).app F).symm).of_iso ((eU q).app F)

/-- `Extᵠ(𝒪, F) = 0` if and only if `Hᵠ(X, F) = 0`. -/
theorem subsingleton_ext_unit_iff (F : X.Modules) (q : ℕ) :
    Subsingleton (Abelian.Ext.{u} (SheafOfModules.unit X.ringCatSheaf : X.Modules) F q) ↔
      IsZero (Hgroup X.ringCatSheaf ⊤ q F) := by
  have : HasExt.{u} X.Modules := inferInstance
  let := HasDerivedCategory.standard X.Modules
  rw [← isZero_rightDerived_evaluation_iff, ModuleCat.isZero_iff_subsingleton]
  exact ((Abelian.Ext.homEquiv (C := X.Modules)
    (X := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) (Y := F) (n := q)).trans
    (derivedHomStructureSheafEquivCohomology X F q).toEquiv).subsingleton_congr

/-- The isomorphism of `Ext` groups given by an isomorphism in the first variable. -/
def extIsoFst {A B : X.Modules} (e : A ≅ B) (Y : X.Modules) (n : ℕ) :
    Abelian.Ext.{u} B Y n ≃+ Abelian.Ext.{u} A Y n where
  toFun x := (Abelian.Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Abelian.Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by simp [Abelian.Ext.mk₀_comp_mk₀_assoc]
  right_inv x := by simp [Abelian.Ext.mk₀_comp_mk₀_assoc]
  map_add' x y := by simp

/-- The isomorphism of `Ext` groups given by an isomorphism in the second variable. -/
def extIsoSnd (A : X.Modules) {Y Z : X.Modules} (e : Y ≅ Z) (n : ℕ) :
    Abelian.Ext.{u} A Y n ≃+ Abelian.Ext.{u} A Z n where
  toFun x := x.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)
  invFun x := x.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp

/-- `Ext` out of a finite direct sum vanishes if `Ext` out of each term does. -/
theorem subsingleton_ext_of_isBilimit {ι : Type} [Finite ι] {f : ι → X.Modules}
    {b : Bicone f} (hb : b.IsBilimit) (Y : X.Modules) (n : ℕ)
    (h : ∀ i, Subsingleton (Abelian.Ext.{u} (f i) Y n)) :
    Subsingleton (Abelian.Ext.{u} b.pt Y n) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h1 : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt := IsBilimit.total hb
  have h2 : x = ∑ i, (Abelian.Ext.mk₀ (b.π i ≫ b.ι i)).comp x (zero_add n) := by
    have h3 : (Abelian.Ext.mk₀ (∑ i, b.π i ≫ b.ι i)).comp x (zero_add n) =
        ∑ i, (Abelian.Ext.mk₀ (b.π i ≫ b.ι i)).comp x (zero_add n) := by
      have h4 : Abelian.Ext.mk₀ (∑ i, b.π i ≫ b.ι i) =
          ∑ i, Abelian.Ext.mk₀ (b.π i ≫ b.ι i) :=
        map_sum (Abelian.Ext.addEquiv₀.symm : (b.pt ⟶ b.pt) ≃+ Abelian.Ext.{u} b.pt b.pt 0) _ _
      rw [h4, Abelian.Ext.sum_comp]
    rw [← h3, h1, Abelian.Ext.mk₀_id_comp]
  rw [h2]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Abelian.Ext.mk₀_comp_mk₀_assoc,
    (h i).elim ((Abelian.Ext.mk₀ (b.ι i)).comp x (zero_add n)) 0, Abelian.Ext.comp_zero]

/-- The two models of the powers of an invertible module are isomorphic. -/
def tensorPowSchemeIso (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (m : ℤ) :
    tensorPowScheme X L m ≅ Stacks.Ample.tensorPowModule X L m :=
  Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L m

/-- If `Hᵠ(X, L^{b - a}) = 0`, then `Extᵠ(L^a, L^b) = 0`. -/
theorem subsingleton_ext_tensorPowScheme (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (a b : ℤ) (q : ℕ) (h : IsZero (Hgroup X.ringCatSheaf ⊤ q (tensorPowScheme X L (b - a)))) :
    Subsingleton (Abelian.Ext.{u} (tensorPowScheme X L a) (tensorPowScheme X L b) q) := by
  have e1 : twistPow L (𝟙_ X.Modules) (-(-a)) ≅ tensorPowScheme X L a :=
    λ_ (tensorPowScheme X L (-(-a))) ≪≫ eqToIso (by rw [neg_neg])
  have e2 : twistPow L (tensorPowScheme X L b) (-a) ≅ tensorPowScheme X L (b - a) :=
    (Stacks.SheafOfModules.TensorPower.tensorPowerCoherence X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mulIso b (-a) ≪≫
    Stacks.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (show b + -a = b - a by ring)
  have h1 := (subsingleton_ext_unit_iff _ q).mpr h
  exact ((extIsoFst e1 _ q).trans ((extTwistAddEquiv L (𝟙_ X.Modules) _ q (-a)).trans
    (extIsoSnd _ e2 q))).toEquiv.subsingleton_congr.mpr h1

/-- For `K` finite locally free, `Hᵠ(X, K ⊗ M) = 0` if `Extᵠ(K^∨, M) = 0`. -/
theorem isZero_Hgroup_tensor_of_subsingleton_ext (K M : X.Modules)
    (hK : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) K)
    (q : ℕ) (h : Subsingleton (Abelian.Ext.{u}
      (Stacks.Duality.LocallyFreeTwist.dual (X := X) K : X.Modules) M q)) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (Stacks.Duality.LocallyFreeTwist.R X)).obj K).obj M)) := by
  let R := Stacks.Duality.LocallyFreeTwist.R X
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  have hK' : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
    (R := structureSheafRing X.toRingedSpace) K := hK
  let D : X.Modules := Stacks.Duality.LocallyFreeTwist.dual (X := X) K
  let G : X.Modules ⥤ X.Modules := T.obj K
  let F : X.Modules ⥤ X.Modules := T.obj D
  let G' : X.Modules ⥤ X.Modules := Stacks.Duality.LocallyFreeTwist.twist X K
  let F' : X.Modules ⥤ X.Modules := Stacks.Duality.LocallyFreeTwist.twist X D
  let adj : F ⊣ G := Stacks.Duality.LocallyFreeTwist.tensorLeftAdjunctionE (X := X) K (hE := hK')
  let adj' : G' ⊣ F' := Stacks.Duality.LocallyFreeTwist.twistAdjunction (X := X) K (hE := hK')
  let eG : G ≅ G' := (Stacks.SheafOfModules.Tensor.sheafTensorBraiding R).app K
  let eF : F ≅ F' := (Stacks.SheafOfModules.Tensor.sheafTensorBraiding R).app D
  have hG1 : PreservesFiniteLimits G :=
    have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have hG0 : PreservesFiniteColimits G' :=
    have : PreservesColimitsOfSize.{0, 0} G' := adj'.leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits _
  have hG2 : PreservesFiniteColimits G := preservesFiniteColimits_of_natIso eG.symm
  have hG3 : G.Additive := have := adj.isRightAdjoint; Functor.additive_of_preserves_binary_products _
  have hF0 : PreservesFiniteLimits F' :=
    have : PreservesLimitsOfSize.{0, 0} F' := adj'.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have hF1 : PreservesFiniteLimits F := preservesFiniteLimits_of_natIso eF.symm
  have hF2 : F.PreservesMonomorphisms := inferInstance
  have hG4 : G.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have eU : F.obj U ≅ D :=
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) D
  refine (subsingleton_ext_unit_iff _ q).mp ?_
  exact (ExposeI.adjunctionExtEquiv adj U M q).symm.toEquiv.subsingleton_congr.mpr
    ((extIsoFst eU M q).symm.toEquiv.subsingleton_congr.mpr h)

end General

section ProjectiveSpace

open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

variable (r : ℕ) (W : Scheme.{u}) [IsAffine W]

/-- `Hᵠ(ℙʳ_W, 𝒪(m)) = 0` for `q < r` and `m < 0`, if `W` is affine. -/
theorem isZero_Hgroup_projectiveSpace_of_neg (m : ℤ) (hm : m < 0) (q : ℕ) (hq : q < r) :
    IsZero (Hgroup (projectiveSpaceOver r W).ringCatSheaf ⊤ q
      (tensorPowScheme _ (projectiveSpaceTwistingSheaf r W) m)) := by
  have h1 := open Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing in
    isZero_Hgroup_twistOver_of_isAffine_of_isZero r W m q
      (Stacks.ProjectiveSpace.Cohomology.isZero_twistCohomology _ r m q (by omega))
  exact h1.of_iso ((Hfunctor (projectiveSpaceOver r W).ringCatSheaf ⊤ q).mapIso
    (tensorPowSchemeIso _ m ≪≫
      Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso r W m))

variable [IsLocallyNoetherian W]

/-- For `G` coherent on `P = ℙʳ_W`, `W` affine noetherian, and `q < r`, `Extᵠ(G, 𝒪(m)) = 0` for `m` small
enough. -/
theorem exists_subsingleton_ext_tensorPowScheme (q : ℕ) (hq : q < r)
    (G : (projectiveSpaceOver r W).Modules) (hG : SheafOfModules.IsCoherent G) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, Subsingleton (Abelian.Ext.{u} G
      (tensorPowScheme _ (projectiveSpaceTwistingSheaf r W) m) q) := by
  classical
  have : IsLocallyNoetherian (projectiveSpaceOver r W) := projectiveSpaceOver_isLocallyNoetherian r W
  let L := projectiveSpaceTwistingSheaf r W
  induction q generalizing G with
  | zero =>
    have hqc : G.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent G
    obtain ⟨S, n, d, b, hb, e, hS, hX₃, -, -⟩ :=
      Stacks.AmpleGlobalGeneration.isQuotientOfNegativeTwists_of_isEventuallyGloballyGenerated
        (Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L
          (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r W)) 0 G hqc hG.isFiniteType
    subst hX₃
    refine ⟨-(Finset.univ.sup fun j ↦ (d j).toNat : ℕ) - 1, fun m hm ↦ ?_⟩
    have h2 : Subsingleton (Abelian.Ext.{u} S.X₂ (tensorPowScheme _ L m) 0) := by
      refine (extIsoFst e _ 0).symm.toEquiv.subsingleton_congr.mpr
        (subsingleton_ext_of_isBilimit hb _ 0 fun j ↦ ?_)
      refine (extIsoFst (tensorPowSchemeIso L (-d j)) _
        0).symm.toEquiv.subsingleton_congr.mp
          (subsingleton_ext_tensorPowScheme L (-d j) m 0
            (isZero_Hgroup_projectiveSpace_of_neg r W _ ?_ 0 hq))
      have hsup : (d j).toNat ≤ (Finset.univ.sup fun j ↦ (d j).toNat) :=
        Finset.le_sup (f := fun j ↦ (d j).toNat) (Finset.mem_univ j)
      omega
    have := hS.epi_g
    exact (Abelian.Ext.precomp_mk₀_injective_of_epi _ S.g).subsingleton
  | succ q ih =>
    have hqc : G.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent G
    obtain ⟨S, n, d, b, hb, e, hS, hX₃, -, -⟩ :=
      Stacks.AmpleGlobalGeneration.isQuotientOfNegativeTwists_of_isEventuallyGloballyGenerated
        (Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L
          (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r W)) 0 G hqc hG.isFiniteType
    subst hX₃
    have hptc : SheafOfModules.IsCoherent b.pt :=
      Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_bicone hb fun j ↦
        Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_tensorPowModule L (-d j)
    have hX₂ : SheafOfModules.IsCoherent S.X₂ := (have := hptc; Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e)
    have hX₁ : SheafOfModules.IsCoherent S.X₁ :=
      Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_X₁ hS hX₂ hG
    obtain ⟨m₁, hm₁⟩ := ih (by omega) S.X₁ hX₁
    refine ⟨min m₁ (-(Finset.univ.sup fun j ↦ (d j).toNat : ℕ) - 1), fun m hm ↦ ?_⟩
    have h1 : Subsingleton (Abelian.Ext.{u} S.X₁ (tensorPowScheme _ L m) q) :=
      hm₁ m (hm.trans (min_le_left _ _))
    have h2 : Subsingleton (Abelian.Ext.{u} S.X₂ (tensorPowScheme _ L m) (q + 1)) := by
      refine (extIsoFst e _ _).symm.toEquiv.subsingleton_congr.mpr
        (subsingleton_ext_of_isBilimit hb _ _ fun j ↦ ?_)
      refine (extIsoFst (tensorPowSchemeIso L (-d j)) _
        _).symm.toEquiv.subsingleton_congr.mp
          (subsingleton_ext_tensorPowScheme L (-d j) m _
            (isZero_Hgroup_projectiveSpace_of_neg r W _ ?_ _ hq))
      have hsup : (d j).toNat ≤ (Finset.univ.sup fun j ↦ (d j).toNat) :=
        Finset.le_sup (f := fun j ↦ (d j).toNat) (Finset.mem_univ j)
      have := hm.trans (min_le_right _ _)
      omega
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS _ x
      (h2.elim _ _) (show 1 + q = q + 1 by omega)
    rw [h1.elim y 0, Abelian.Ext.comp_zero]

/-- For `K` finite locally free on `P = ℙʳ_W`, `W` affine noetherian, and `q < r`, `Hᵠ(P, K(m)) = 0` for `m`
small enough. -/
theorem exists_isZero_Hgroup_twistPow_of_isFiniteLocallyFree (q : ℕ) (hq : q < r)
    (K : (projectiveSpaceOver r W).Modules)
    (hK : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := (projectiveSpaceOver r W).ringCatSheaf) K) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (Hgroup (projectiveSpaceOver r W).ringCatSheaf ⊤ q
      (twistPow (projectiveSpaceTwistingSheaf r W) K m)) := by
  have : IsLocallyNoetherian (projectiveSpaceOver r W) := projectiveSpaceOver_isLocallyNoetherian r W
  let D : (projectiveSpaceOver r W).Modules :=
    Stacks.Duality.LocallyFreeTwist.dual (X := projectiveSpaceOver r W) K
  have hD : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := (projectiveSpaceOver r W).ringCatSheaf) D :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf K hK
  have hD' : SheafOfModules.IsCoherent D :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isFiniteLocallyFree _ D
  obtain ⟨m₀, hm₀⟩ := exists_subsingleton_ext_tensorPowScheme r W q hq D hD'
  exact ⟨m₀, fun m hm ↦ isZero_Hgroup_tensor_of_subsingleton_ext K _ hK q (hm₀ m hm)⟩

end ProjectiveSpace

end SGA.SGA2.ExposeXII
