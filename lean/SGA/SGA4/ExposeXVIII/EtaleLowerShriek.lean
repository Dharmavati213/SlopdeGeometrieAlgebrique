/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.CompactSupportComplexes
import SGA.SGA4.ExposeXVIII.TopDegreeEtaleFamily
import SGA.SGA4.ExposeXVIII.UpperShriekOpenImmersion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCovariance.DerivedTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCovariance.ModelTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ShrinkCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCovariance.Covariance

/-!
# SGA 4, Exposé XVIII, 2.2 and 3.1.8: `Ru_! = u_!` for `u` étale

Let `u : U → X` be étale, separated and of finite type. The functor `u_!` is the left adjoint of `u^*`. The functor `Ru_!` is defined
with a compactification of `u`. Here it is proved that they agree.

By Zariski's main theorem `u` has a compactification `U ⊂ Ū → X` with `Ū → X` finite. Stacks proves that `u_!` is the direct image of
the extension by zero for such a compactification (0F52), on its own étale site. This is carried to the site of mathlib, and to
all compactifications.

* `extensionByZeroDirectImageIso`: `p_* j_! = u_!` for `u = p ∘ j` étale, `j` an open immersion and `p` finite.
* `etaleLowerShriekIso`: `Ru_! = u_!` (the link asked for in 3.1.8).
* `etaleUpperShriekIso`: 3.1.8 (iii), `Ru^! = u^*`.
* `topLowerShriekEtaleIso`: `R^{2d} (f u)_! u^* F = R^{2d} f_! (u_! u^* F)`. With `exact_topLowerShriek_of_etale_family` this gives 2.2 in
  SGA's form (`exact_topLowerShriek_etale_family`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

/-! ### The functors on sheaves -/

section BoundedSite

open AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (Λ : Type u) [Ring Λ]

/-- Extension by zero along an étale morphism, on the two étale sites. -/
noncomputable def moduleSheafEquivEtaleExtensionIso {X Y : B.Scheme} (f : X ⟶ Y) [Etale (B.inclusion.map f)] :
    (moduleSheafEquiv B Λ X).functor ⋙ etaleModuleExtensionByZero.{u, u} Λ (B.inclusion.map f) ≅
      fShriekMod.{u, u, u} B Λ f ⋙ (moduleSheafEquiv B Λ Y).functor :=
  @sheafEquivExtensionByZeroIso.{u, u + 1, u + 2} B Y.obj Y.property
    (SmallEtale.ofEtaleHom B f) (ModuleCat.{u + 1} Λ) _
    (ModuleCat.hasLimitsOfSize.{u, u, u + 1, u}) _ _
    (etaleModuleExtensionByZeroAdj.{u, u} Λ (B.inclusion.map f))
    (Stacks.ModuleCatLift.moduleLiftAdjunction.{u + 1, u, _, _, _, _} Λ _ _ _ _
      (fShriekAdjunctionRestriction B Y.obj Y.property (SmallEtale.ofEtaleHom B f)))

/-- `p_* j_! = (p ∘ j)_!`, on the étale site of Stacks. -/
noncomputable def extensionByZeroDirectImageIsoAux {X Xb Y : B.Scheme} (j : X ⟶ Xb) (p : Xb ⟶ Y)
    [IsOpenImmersion (B.inclusion.map j)] [IsFinite (B.inclusion.map p)] [Etale (B.inclusion.map (j ≫ p))] :
    etaleModuleExtensionByZero.{u, u} Λ (B.inclusion.map j) ⋙ etaleModuleDirectImage.{u, u} Λ (B.inclusion.map p) ≅
      etaleModuleExtensionByZero.{u, u} Λ (B.inclusion.map (j ≫ p)) :=
  haveI : LocallyOfFiniteType (B.inclusion.map (j ≫ p)) := inferInstance
  haveI : LocallyQuasiFinite (B.inclusion.map (j ≫ p)) := inferInstance
  let E := moduleSheafEquiv B Λ X
  let e : E.functor ⋙ (etaleModuleExtensionByZero.{u, u} Λ (B.inclusion.map j) ⋙
      etaleModuleDirectImage.{u, u} Λ (B.inclusion.map p)) ≅
      E.functor ⋙ etaleModuleExtensionByZero.{u, u} Λ (B.inclusion.map (j ≫ p)) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (moduleSheafEquivExtensionByZeroIso B Λ j) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (fShriekMod.{u, u, u} B Λ j) (etalePushforwardModSheafEquivIso B Λ p).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (fShriekModIsoCompactificationHom B Λ j p).symm _ ≪≫
      (moduleSheafEquivEtaleExtensionIso B Λ (j ≫ p)).symm
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft E.inverse e ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
    Functor.leftUnitor _

end BoundedSite

section Sheaves

variable {U X : Scheme.{u}} (f : U ⟶ X) [Etale f] (jf : CompactificationOf (Over.mk f)) [IsFinite jf.toBase]

/-- `p_* j_! = f_!` for `f = p ∘ j` étale, `j` an open immersion and `p` finite. Here the ring is in the universe of the schemes. -/
noncomputable def extensionByZeroDirectImageIsoUniv (Λ : Type u) [Ring Λ] :
    etaleModuleExtensionByZero.{u, u} Λ jf.immersion ⋙ etaleModuleDirectImage.{u, u} Λ jf.toBase ≅
      etaleModuleExtensionByZero.{u, u} Λ f :=
  let B := compactificationBigEtaleSite f jf
  let Xb := B.objOfContains U (contains_compactificationBigEtaleSite_source f jf)
  let Xbb := B.objOfContains jf.space (contains_compactificationBigEtaleSite_space f jf)
  let Yb := B.objOfContains X (contains_compactificationBigEtaleSite_target f jf)
  let jb : Xb ⟶ Xbb := ObjectProperty.homMk jf.immersion
  let fb : Xbb ⟶ Yb := ObjectProperty.homMk jf.toBase
  haveI : IsOpenImmersion (B.inclusion.map jb) := inferInstanceAs (IsOpenImmersion jf.immersion)
  haveI : IsFinite (B.inclusion.map fb) := inferInstanceAs (IsFinite jf.toBase)
  have hfac : jf.immersion ≫ jf.toBase = f := CompactificationOf.immersion_toBase jf
  haveI hE : Etale (jf.immersion ≫ jf.toBase) := by
    rw [hfac]
    infer_instance
  haveI : Etale (B.inclusion.map (jb ≫ fb)) := hE
  have hcongr : ∀ (g : U ⟶ X) [Etale g], g = f →
      etaleModuleExtensionByZero.{u, u} Λ g = etaleModuleExtensionByZero.{u, u} Λ f := by
    rintro g _ rfl
    rfl
  extensionByZeroDirectImageIsoAux B Λ jb fb ≪≫ eqToIso (hcongr (jf.immersion ≫ jf.toBase) hfac)

/-- Sheaves of `Λ`-modules are sheaves of modules over a copy of `Λ` in a bigger universe. -/
noncomputable abbrev shrinkEquivalence (Λ : Type) [Ring Λ] (X : Scheme.{u}) :
    EtaleModules.{u, 0} Λ X ≌ EtaleModules.{u, u} (Shrink.{u} Λ) X :=
  Sheaf.coefficientEquivalence X.smallEtaleTopology (ModuleCat.restrictScalarsShrinkEquivalence.{0, u, u + 1} Λ)

/-- Extension by zero commutes with the change of universe. -/
noncomputable def extensionByZeroShrinkIso (Λ : Type) [Ring Λ] {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    etaleModuleExtensionByZero.{u, 0} Λ j ⋙ (shrinkEquivalence Λ X).functor ≅
      (shrinkEquivalence Λ U).functor ⋙ etaleModuleExtensionByZero.{u, u} (Shrink.{u} Λ) j :=
  ((etaleModuleExtensionByZeroAdj.{u, 0} Λ j).comp (shrinkEquivalence Λ X).toAdjunction).leftAdjointUniq
    (((shrinkEquivalence Λ U).toAdjunction.comp
      (etaleModuleExtensionByZeroAdj.{u, u} (Shrink.{u} Λ) j)).ofNatIsoRight (Iso.refl _))

/-- Direct images commute with the change of universe. -/
noncomputable def directImageShrinkIso (Λ : Type) [Ring Λ] {Y X : Scheme.{u}} (p : Y ⟶ X) :
    etaleModuleDirectImage.{u, 0} Λ p ⋙ (shrinkEquivalence Λ X).functor ≅
      (shrinkEquivalence Λ Y).functor ⋙ etaleModuleDirectImage.{u, u} (Shrink.{u} Λ) p :=
  Iso.refl _

variable (Λ : Type) [Ring Λ]

/-- `p_* j_! = f_!` for `f = p ∘ j` étale, `j` an open immersion and `p` finite. -/
noncomputable def extensionByZeroDirectImageIso :
    etaleModuleExtensionByZero.{u, 0} Λ jf.immersion ⋙ etaleModuleDirectImage.{u, 0} Λ jf.toBase ≅
      etaleModuleExtensionByZero.{u, 0} Λ f :=
  let e : (etaleModuleExtensionByZero.{u, 0} Λ jf.immersion ⋙ etaleModuleDirectImage.{u, 0} Λ jf.toBase) ⋙
      (shrinkEquivalence Λ X).functor ≅ etaleModuleExtensionByZero.{u, 0} Λ f ⋙ (shrinkEquivalence Λ X).functor :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (directImageShrinkIso Λ jf.toBase) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (extensionByZeroShrinkIso Λ jf.immersion) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (extensionByZeroDirectImageIsoUniv f jf (Shrink.{u} Λ)) ≪≫
      (extensionByZeroShrinkIso Λ f).symm
  ((Functor.FullyFaithful.ofFullyFaithful (shrinkEquivalence Λ X).functor).whiskeringRight _).preimageIso e

end Sheaves

/-! ### The functors on derived categories -/

section Derived

variable {U X : Scheme.{u}} (f : U ⟶ X) [Etale f] (Λ : Type) [Ring Λ]

/-- For a compactification that is finite over the base, `Rf_!` is `p_* j_!` in each degree. -/
noncomputable def lowerShriekIsoOfFinite (jf : CompactificationOf (Over.mk f)) [IsFinite jf.toBase] :
    derivedLowerShriekUnbounded.{u, 0} f jf Λ ≅
      (etaleModuleExtensionByZero.{u, 0} Λ jf.immersion ⋙ etaleModuleDirectImage.{u, 0} Λ jf.toBase).mapDerivedCategory :=
  Functor.isoWhiskerRight (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} Λ jf.immersion) _ ≪≫
    Functor.isoWhiskerLeft _ (Stacks.Injectives.KInjectiveResolution.isoMapDerivedCategoryOfIsRightDerivedFunctor _ _
      (etaleModuleDerivedDirectImageUnboundedUnit.{u, 0} Λ jf.toBase)) ≪≫
    (Stacks.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso _ _).symm

/-- `Rf_! = f_!` for `f` étale, computed with a compactification that is finite over the base. -/
noncomputable def etaleLowerShriekIsoOfFinite (jf : CompactificationOf (Over.mk f)) [IsFinite jf.toBase] :
    derivedLowerShriekUnbounded.{u, 0} f jf Λ ≅ etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ f :=
  lowerShriekIsoOfFinite f Λ jf ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (extensionByZeroDirectImageIso f jf Λ) ≪≫
    (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} Λ f).symm

variable [IsSeparated f] [QuasiCompact f] [CompactSpace X] [QuasiSeparatedSpace X] (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- XVIII.3.1.8, the link between the two definitions: let `f : U → X` be étale, separated and of finite type, with `X` quasi-compact and
quasi-separated. For a torsion ring `Λ`, and for every compactification, `Rf_!` is the functor `f_!`, the left adjoint of `f^*`. (`Λ` is
constant; SGA has a sheaf of rings. The isomorphism is not compared with the arrows of XVII 6.2.) -/
noncomputable def etaleLowerShriekIso (j : CompactificationOf (Over.mk f)) :
    derivedLowerShriekUnbounded.{u, 0} f j Λ ≅ etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ f :=
  have h := CompactificationOf.exists_isFinite_toBase_of_locallyQuasiFinite f
  have := h.choose_spec
  derivedLowerShriekUnboundedCompactificationIso f j h.choose Λ hΛ ≪≫ etaleLowerShriekIsoOfFinite f Λ h.choose

/-- XVIII.3.1.8 (iii): for `f` étale, separated and of finite type, `Rf^!` is `f^*`, on all of `D(X, Λ)`. (`X` is quasi-compact and
quasi-separated, and `Λ` is a constant torsion ring. The adjunction arrow is not compared with the trace `Tr_f`.) -/
noncomputable def etaleUpperShriekIso : f.etaleDerivedUpperShriek Λ hΛ ≅ etaleModuleDerivedInverseImageGeneral.{u, 0} Λ f :=
  (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).rightAdjointUniq
    ((etaleModuleDerivedExtensionByZeroUnboundedAdj.{u, 0} Λ f).ofNatIsoLeft
      (etaleLowerShriekIso f Λ hΛ f.chosenCompactification).symm)

end Derived

/-! ### The functor `R^{2d} f_!` -/

/-- A functor that keeps a direct sum sends it to the direct sum of objects that are isomorphic to the images. -/
theorem nonempty_isColimit_of_termwise {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B) {κ : Type*} (M : κ → A) [HasCoproduct M]
    [PreservesColimit (Discrete.functor M) T] (N : κ → B) (e : ∀ k, N k ≅ T.obj (M k)) :
    Nonempty (IsColimit (Cofan.mk (T.obj (∐ M)) fun k => (e k).hom ≫ T.map (Sigma.ι M k))) := by
  have hc : IsColimit (Cofan.mk (T.obj (∐ M)) fun k => T.map (Sigma.ι M k)) :=
    isColimitCofanMkObjOfIsColimit T M (Sigma.ι M) (coproductIsCoproduct M)
  refine ⟨Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc fun k => (e k).inv ≫ s.inj k) (fun s k => ?_)
    (fun s r hr => Cofan.IsColimit.hom_ext hc _ _ fun k => ?_)⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun r => (e k).hom ≫ r) (Cofan.IsColimit.fac hc _ k)).trans ?_
    exact (e k).hom_inv_id_assoc _
  · refine Eq.trans ?_ (Cofan.IsColimit.fac hc _ k).symm
    rw [Iso.eq_inv_comp]
    exact (Category.assoc _ _ _).symm.trans (hr k)

/-- A right exact sequence `⊕ M₁ → ⊕ M₀ → F → 0` after a functor that keeps these sums, with the terms replaced by isomorphic ones. -/
theorem exists_termwise {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] (T : A ⥤ B) [T.Additive]
    {κ ι : Type*} (M₁ : κ → A) (M₀ : ι → A) [HasCoproduct M₁] [HasCoproduct M₀] [PreservesColimit (Discrete.functor M₁) T]
    [PreservesColimit (Discrete.functor M₀) T] {F : A} (s t : κ → ι) (x : ∀ k, M₁ k ⟶ M₀ (s k)) (y : ∀ k, M₁ k ⟶ M₀ (t k))
    (c : ∀ i, M₀ i ⟶ F)
    (w : (Sigma.desc fun k => x k ≫ Sigma.ι M₀ (s k) - y k ≫ Sigma.ι M₀ (t k)) ≫ Sigma.desc c = 0)
    (h₁ : ((ShortComplex.mk _ _ w).map T).Exact) (h₂ : Epi (T.map (Sigma.desc c))) (N₁ : κ → B) (N₀ : ι → B)
    (e₁ : ∀ k, N₁ k ≅ T.obj (M₁ k)) (e₀ : ∀ i, N₀ i ≅ T.obj (M₀ i)) :
    ∃ (A₁ A₀ : B) (ι₁ : ∀ k, N₁ k ⟶ A₁) (ι₀ : ∀ i, N₀ i ⟶ A₀) (a : A₁ ⟶ A₀) (b : A₀ ⟶ T.obj F) (w : a ≫ b = 0),
      Nonempty (IsColimit (Cofan.mk A₁ ι₁)) ∧ Nonempty (IsColimit (Cofan.mk A₀ ι₀)) ∧
      (∀ k, ι₁ k ≫ a = ((e₁ k).hom ≫ T.map (x k) ≫ (e₀ (s k)).inv) ≫ ι₀ (s k) -
        ((e₁ k).hom ≫ T.map (y k) ≫ (e₀ (t k)).inv) ≫ ι₀ (t k)) ∧
      (∀ i, ι₀ i ≫ b = (e₀ i).hom ≫ T.map (c i)) ∧ (ShortComplex.mk a b w).Exact ∧ Epi b := by
  refine ⟨T.obj (∐ M₁), T.obj (∐ M₀), fun k => (e₁ k).hom ≫ T.map (Sigma.ι M₁ k), fun i => (e₀ i).hom ≫ T.map (Sigma.ι M₀ i),
    T.map (Sigma.desc fun k => x k ≫ Sigma.ι M₀ (s k) - y k ≫ Sigma.ι M₀ (t k)), T.map (Sigma.desc c), ?_,
    nonempty_isColimit_of_termwise T M₁ N₁ e₁, nonempty_isColimit_of_termwise T M₀ N₀ e₀, fun k => ?_, fun i => ?_, h₁, h₂⟩
  · rw [← Functor.map_comp, w, Functor.map_zero]
  · have e1 : T.map (Sigma.ι M₁ k) ≫ T.map (Sigma.desc fun k => x k ≫ Sigma.ι M₀ (s k) - y k ≫ Sigma.ι M₀ (t k)) =
        T.map (x k) ≫ T.map (Sigma.ι M₀ (s k)) - T.map (y k) ≫ T.map (Sigma.ι M₀ (t k)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_sub, Sigma.ι_desc]
    rw [Category.assoc, e1, Preadditive.comp_sub]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, ← Functor.map_comp, Sigma.ι_desc]

section Top

variable (Λ : Type) [CommRing Λ] (m : ℕ) (hm : 0 < m) (hΛ : (m : Λ) = 0) {X S : Scheme.{u}} (f : X ⟶ S)
  [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) (d : ℕ)

include f in
omit [LocallyOfFiniteType f] in
theorem compactSpace_quasiSeparatedSpace_of_base : CompactSpace X ∧ QuasiSeparatedSpace X :=
  have : QuasiSeparated f := IsSeparated.instQuasiSeparated f
  ⟨QuasiCompact.compactSpace_of_compactSpace f, quasiSeparatedSpace_of_quasiSeparated f⟩

variable {Z : Scheme.{u}} (v : Z ⟶ X) [Etale v] [IsSeparated v] [QuasiCompact v]
  (j' : CompactificationOf (Over.mk (v ≫ f)))

/-- XVIII.2.2, the step that SGA does without saying so: `R^{2d} (f v)_! G = R^{2d} f_! (v_! G)` for `v` étale, separated and of finite type.
The isomorphism is natural in `G`. -/
noncomputable def topLowerShriekEtaleIso :
    topLowerShriek Λ (v ≫ f) j' d ≅ etaleModuleExtensionByZero.{u, 0} Λ v ⋙ topLowerShriek Λ f j d :=
  have hX := compactSpace_quasiSeparatedSpace_of_base f
  have := hX.1
  have := hX.2
  have hZ := compactSpace_quasiSeparatedSpace_of_base v
  have := hZ.1
  have := hZ.2
  have hv := CompactificationOf.exists_isFinite_toBase_of_locallyQuasiFinite v
  have := hv.choose_spec
  let e : derivedLowerShriekUnbounded.{u, 0} (v ≫ f) j' Λ ≅
      (etaleModuleExtensionByZero.{u, 0} Λ v).mapDerivedCategory ⋙ derivedLowerShriekUnbounded.{u, 0} f j Λ :=
    ExposeXVII.derivedLowerShriekUnboundedComp Λ ⟨m, hm, hΛ⟩ v f hv.choose j j' ≪≫
      Functor.isoWhiskerRight (etaleLowerShriekIsoOfFinite v Λ hv.choose ≪≫
        etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} Λ v) _
  Functor.isoWhiskerLeft (DerivedCategory.singleFunctor _ 0)
      (Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ ((2 * d : ℕ) : ℤ))) ≪≫
    Functor.isoWhiskerRight ((etaleModuleExtensionByZero.{u, 0} Λ v).mapDerivedCategorySingleFunctor 0)
      (derivedLowerShriekUnbounded.{u, 0} f j Λ ⋙ DerivedCategory.homologyFunctor _ ((2 * d : ℕ) : ℤ))

attribute [local instance] ExposeXVII.hasCoproducts_etaleModules

/-- The fibre product of two étale `X`-schemes that are separated and quasi-compact over `X` is separated and quasi-compact over `X`. -/
theorem isSeparated_quasiCompact_prod (Z₁ Z₂ : X.Etale) (h₁ : IsSeparated (ExposeXVII.structureMap Z₁))
    (h₂ : IsSeparated (ExposeXVII.structureMap Z₂)) (h₁' : QuasiCompact (ExposeXVII.structureMap Z₁))
    (h₂' : QuasiCompact (ExposeXVII.structureMap Z₂)) :
    IsSeparated (ExposeXVII.structureMap (Z₁ ⨯ Z₂)) ∧ QuasiCompact (ExposeXVII.structureMap (Z₁ ⨯ Z₂)) := by
  let F := Scheme.Etale.forget X
  let e₁ : F.obj (Z₁ ⨯ Z₂) ≅ F.obj Z₁ ⨯ F.obj Z₂ := PreservesLimitPair.iso F Z₁ Z₂
  let e : (F.obj (Z₁ ⨯ Z₂)).left ≅ pullback (F.obj Z₁).hom (F.obj Z₂).hom :=
    (Over.forget X).mapIso e₁ ≪≫ Over.prodLeftIsoPullback (F.obj Z₁) (F.obj Z₂)
  have he : ExposeXVII.structureMap (Z₁ ⨯ Z₂) = e.hom ≫ pullback.fst (F.obj Z₁).hom (F.obj Z₂).hom ≫ (F.obj Z₁).hom := by
    have h3 : e.hom ≫ pullback.fst (F.obj Z₁).hom (F.obj Z₂).hom = (e₁.hom ≫ prod.fst).left := by
      rw [Over.comp_left, ← Over.prodLeftIsoPullback_hom_fst]
      exact Category.assoc _ _ _
    rw [← Category.assoc, h3]
    exact (Over.w (e₁.hom ≫ prod.fst)).symm
  have h₂₁ : IsSeparated (F.obj Z₂).hom := h₂
  have h₂₂ : QuasiCompact (F.obj Z₂).hom := h₂'
  have hi : IsIso (C := Scheme.{u}) e.hom := e.isIso_hom
  have hi₁ : IsSeparated (X := (F.obj (Z₁ ⨯ Z₂)).left) e.hom := inferInstance
  have hi₂ : QuasiCompact (X := (F.obj (Z₁ ⨯ Z₂)).left) e.hom := inferInstance
  rw [he]
  exact ⟨MorphismProperty.comp_mem @IsSeparated _ _ hi₁ (MorphismProperty.comp_mem @IsSeparated _ _ inferInstance h₁),
    MorphismProperty.comp_mem @QuasiCompact _ _ hi₂ (MorphismProperty.comp_mem @QuasiCompact _ _ inferInstance h₁')⟩

variable (F : EtaleModules.{u, 0} Λ X)

omit [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] in
/-- The sheaf `R^{2d} (f u)_! u^* F`, for `u : Z → X` étale. -/
noncomputable def topTerm (Z : X.Etale) [Etale Z.hom] (jZ : CompactificationOf (Over.mk (ExposeXVII.structureMap Z ≫ f))) :
    EtaleModules.{u, 0} Λ S :=
  (topLowerShriek Λ (ExposeXVII.structureMap Z ≫ f) jZ d).obj
    ((etaleModuleRestriction.{u, 0} Λ (ExposeXVII.structureMap Z)).obj F)

/-- `R^{2d} (f u)_! u^* F = R^{2d} f_! (u_! u^* F)`, where the last sheaf is written as in XVII.6.2.9. -/
noncomputable def topTermIso (Z : X.Etale) [Etale Z.hom] [IsSeparated (ExposeXVII.structureMap Z)] [QuasiCompact (ExposeXVII.structureMap Z)]
    (jZ : CompactificationOf (Over.mk (ExposeXVII.structureMap Z ≫ f))) :
    topTerm Λ f d F Z jZ ≅ (topLowerShriek Λ f j d).obj ((ExposeXVII.copowerSheaf Λ F).obj (yoneda.obj Z)) :=
  (topLowerShriekEtaleIso Λ m hm hΛ f j d (ExposeXVII.structureMap Z) jZ).app _ ≪≫
    (topLowerShriek Λ f j d).mapIso (ExposeXVII.copowerSheafYonedaIso Λ F Z).symm

/-- The arrow `R^{2d} (f u)_! u^* F → R^{2d} f_! F` given by the adjunction arrow `u_! u^* F → F`. -/
noncomputable def topTermTrace (Z : X.Etale) [Etale Z.hom] [IsSeparated (ExposeXVII.structureMap Z)] [QuasiCompact (ExposeXVII.structureMap Z)]
    (jZ : CompactificationOf (Over.mk (ExposeXVII.structureMap Z ≫ f))) :
    topTerm Λ f d F Z jZ ⟶ (topLowerShriek Λ f j d).obj F :=
  (topTermIso Λ m hm hΛ f j d F Z jZ).hom ≫
    (topLowerShriek Λ f j d).map (ExposeXVII.copowerSheafSum Λ F (yoneda.obj Z))

/-- The arrow `R^{2d} (f u')_! u'^* F → R^{2d} (f u)_! u^* F` of an `X`-morphism `t : Z' → Z` of étale schemes. -/
noncomputable def topTermMap {Z Z' : X.Etale} (t : Z' ⟶ Z) [Etale Z.hom] [IsSeparated (ExposeXVII.structureMap Z)]
    [QuasiCompact (ExposeXVII.structureMap Z)] [Etale Z'.hom] [IsSeparated (ExposeXVII.structureMap Z')]
    [QuasiCompact (ExposeXVII.structureMap Z')]
    (jZ : CompactificationOf (Over.mk (ExposeXVII.structureMap Z ≫ f)))
    (jZ' : CompactificationOf (Over.mk (ExposeXVII.structureMap Z' ≫ f))) :
    topTerm Λ f d F Z' jZ' ⟶ topTerm Λ f d F Z jZ :=
  (topTermIso Λ m hm hΛ f j d F Z' jZ').hom ≫
    (topLowerShriek Λ f j d).map ((ExposeXVII.copowerSheaf Λ F).map (yoneda.map t)) ≫ (topTermIso Λ m hm hΛ f j d F Z jZ).inv

/-- XVIII.2.2: let `f : X → S` be separated of finite type, with fibres of dimension at most `d`. Let `u_i : Z_i → X` be étale, separated and
quasi-compact maps that cover `X`, with `Z_{ij} = Z_i ×_X Z_j`. For every sheaf `F` of `Λ`-modules on `X`, the sequence
`⊕_{i,j} R^{2d}(f u_{ij})_! u_{ij}^* F → ⊕_i R^{2d}(f u_i)_! u_i^* F → R^{2d} f_! F → 0` is exact. The first map is the difference of the two
projections.

The arrows come from the adjunctions `u_! ⊣ u^*`; they are not compared with those of XVII 6.2.7.2. SGA forgets to say that the family covers
`X`. SGA: `F` any torsion sheaf; here `Λ` is a ring killed by a positive integer, and `S` is quasi-compact and quasi-separated. -/
theorem exact_topLowerShriek_etale_family (hd : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ d) {ι : Type u} (Z : ι → X.Etale)
    (hZ : ⋃ i, Set.range (ExposeXVII.structureMap (Z i)).base = Set.univ)
    [∀ i, Etale (Z i).hom] [∀ i, IsSeparated (ExposeXVII.structureMap (Z i))] [∀ i, QuasiCompact (ExposeXVII.structureMap (Z i))]
    [∀ i k, Etale (Z i ⨯ Z k).hom] [∀ i k, IsSeparated (ExposeXVII.structureMap (Z i ⨯ Z k))]
    [∀ i k, QuasiCompact (ExposeXVII.structureMap (Z i ⨯ Z k))]
    (jZ : ∀ i, CompactificationOf (Over.mk (ExposeXVII.structureMap (Z i) ≫ f)))
    (jZZ : ∀ i k, CompactificationOf (Over.mk (ExposeXVII.structureMap (Z i ⨯ Z k) ≫ f))) :
    ∃ (A₁ A₀ : EtaleModules.{u, 0} Λ S)
      (ι₁ : ∀ p : ι × ι, topTerm Λ f d F (Z p.1 ⨯ Z p.2) (jZZ p.1 p.2) ⟶ A₁) (ι₀ : ∀ i, topTerm Λ f d F (Z i) (jZ i) ⟶ A₀)
      (a : A₁ ⟶ A₀) (b : A₀ ⟶ (topLowerShriek Λ f j d).obj F) (w : a ≫ b = 0),
      Nonempty (IsColimit (Cofan.mk A₁ ι₁)) ∧ Nonempty (IsColimit (Cofan.mk A₀ ι₀)) ∧
      (∀ p, ι₁ p ≫ a = topTermMap Λ m hm hΛ f j d F (prod.fst : Z p.1 ⨯ Z p.2 ⟶ Z p.1) (jZ p.1) (jZZ p.1 p.2) ≫ ι₀ p.1 -
        topTermMap Λ m hm hΛ f j d F (prod.snd : Z p.1 ⨯ Z p.2 ⟶ Z p.2) (jZ p.2) (jZZ p.1 p.2) ≫ ι₀ p.2) ∧
      (∀ i, ι₀ i ≫ b = topTermTrace Λ m hm hΛ f j d F (Z i) (jZ i)) ∧ (ShortComplex.mk a b w).Exact ∧ Epi b := by
  have hT := isLeftAdjoint_topLowerShriek Λ m hm hΛ f j d hd
  obtain ⟨h1, h2, h3⟩ := exact_topLowerShriek_of_etale_family Λ m hm hΛ f j d hd Z F hZ
  have hc : HasCoproducts.{u} (EtaleModules.{u, 0} Λ X) := ExposeXVII.hasCoproducts_etaleModules.{u, 0} Λ X
  have hc₁ : HasColimit (Discrete.functor (ExposeXVII.familyTermPair Λ F Z)) := (hc (ι × ι)).has_colimit _
  have hc₂ : HasColimit (Discrete.functor (ExposeXVII.familyTerm Λ F Z)) := (hc ι).has_colimit _
  have hp₁ : PreservesColimit (Discrete.functor (ExposeXVII.familyTermPair Λ F Z)) (topLowerShriek Λ f j d) :=
    (h3.preservesColimitsOfShape (J := Discrete (ι × ι))).preservesColimit
  have hp₂ : PreservesColimit (Discrete.functor (ExposeXVII.familyTerm Λ F Z)) (topLowerShriek Λ f j d) :=
    (h3.preservesColimitsOfShape (J := Discrete ι)).preservesColimit
  exact exists_termwise (topLowerShriek Λ f j d) (ExposeXVII.familyTermPair Λ F Z) (ExposeXVII.familyTerm Λ F Z)
    (fun p => p.1) (fun p => p.2) (fun p => (ExposeXVII.copowerSheaf Λ F).map (yoneda.map (prod.fst : Z p.1 ⨯ Z p.2 ⟶ Z p.1)))
    (fun p => (ExposeXVII.copowerSheaf Λ F).map (yoneda.map (prod.snd : Z p.1 ⨯ Z p.2 ⟶ Z p.2)))
    (fun i => ExposeXVII.copowerSheafSum Λ F (yoneda.obj (Z i))) (ExposeXVII.familyDifference_comp_counit Λ F Z) h1 h2 _ _
    (fun p => topTermIso Λ m hm hΛ f j d F (Z p.1 ⨯ Z p.2) (jZZ p.1 p.2)) (fun i => topTermIso Λ m hm hΛ f j d F (Z i) (jZ i))

end Top

end SGA.SGA4.ExposeXVIII
