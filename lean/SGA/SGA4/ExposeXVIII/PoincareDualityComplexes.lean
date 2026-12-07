/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.TraceOfTensor
import SGA.SGA4.ExposeXVIII.LowerShriekCompact
import StacksFrontier.Homology.Devissage.CompactGeneratedNatTransLocallySmall
import StacksFrontier.Homology.DerivedCategory.GrothendieckModel
import StacksFrontier.CategoryTheory.Triangulated.RightAdjointCoproducts
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionCoefficientsDirectSums

/-!
# SGA 4, Exposé XVIII, 3.2.5: Poincaré duality over a separably closed field, for every complex

Let `k` be separably closed, `N` invertible in `k`, and `f : W → Spec k` smooth of relative dimension `d`, with
`W` noetherian. Then `K ↦ f^* K[2d]` is right adjoint to `Rf_!`, on the whole derived categories of sheaves of
`ℤ/N`-modules (`exists_trace_natTrans_forall_bijective`). The case `K = ℤ/N` was known
(`PoincareDualitySepClosed`).

The proof. The trace of `ℤ/N` gives a trace for every `K`, by the projection formula (`TraceOfTensor`). It has the
right property for the shifts of `ℤ/N`. The sheaf `ℤ/N` generates the derived category of `Spec k` with direct
sums. So we need that `Rf^!` respects direct sums. This follows from the fact that `Rf_!(v_! ℤ/N)` is a
compact object, for `v : V → W` étale and `V` affine (`LowerShriekCompact`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor AlgebraicGeometry.Scheme

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

section Detection

variable (N : ℕ) {X : Scheme.{u}}

/-- Maps from the constant sheaf are sections, naturally. -/
theorem homUnitSheafEquiv_comp_level {Y : Scheme.{u}} {M M' : EtaleModules.{u, 0} (ZMod N) Y}
    (x : unitSheaf (X := Y) N ⟶ M) (ψ : M ⟶ M') : homUnitSheafEquiv N M' (x ≫ ψ) =
      ψ.hom.app (op (etaleSiteTerminal Y)) (homUnitSheafEquiv N M x) := by
  rw [homUnitSheafEquiv_eq_app, homUnitSheafEquiv_eq_app N M]
  rfl

/-- `j_! ℤ/N` represents sections over `U`, for `j : U → X` étale. -/
noncomputable def freeYonedaIsoExtensionByZeroLevel (U : X.Etale) :
    (etaleModuleFreeYoneda.{u, 0} (ZMod N) X).obj
        ((Etale.smallEtaleCompose U.hom).obj (etaleSiteTerminal U.left)) ≅
      (etaleModuleExtensionByZero.{u, 0} (ZMod N) U.hom).obj (unitSheaf (X := U.left) N) :=
  isoOfHomEquiv (fun F => (etaleModuleFreeYonedaHomEquiv (ZMod N) X _ F).trans
      ((homUnitSheafEquiv N ((etaleModuleRestriction.{u, 0} (ZMod N) U.hom).obj F)).symm.trans
        ((etaleModuleExtensionByZeroAdj.{u, 0} (ZMod N) U.hom).homEquiv _ F).symm))
    (by
      intro F F' f g
      let a := etaleModuleFreeYonedaHomEquiv (ZMod N) X
        ((Etale.smallEtaleCompose U.hom).obj (etaleSiteTerminal U.left))
      let b := fun G : EtaleModules.{u, 0} (ZMod N) X =>
        homUnitSheafEquiv N ((etaleModuleRestriction.{u, 0} (ZMod N) U.hom).obj G)
      let adj := etaleModuleExtensionByZeroAdj.{u, 0} (ZMod N) U.hom
      have h1 : a F' (f ≫ g) = g.hom.app _ (a F f) := etaleModuleFreeYonedaHomEquiv_comp f g
      have h2 : (b F').symm (g.hom.app _ (a F f)) =
          (b F).symm (a F f) ≫ (etaleModuleRestriction.{u, 0} (ZMod N) U.hom).map g := by
        refine (Equiv.symm_apply_eq _).2 ?_
        refine Eq.trans ?_ (homUnitSheafEquiv_comp_level N ((b F).symm (a F f))
          ((etaleModuleRestriction.{u, 0} (ZMod N) U.hom).map g)).symm
        have h3 : b F ((b F).symm (a F f)) = a F f := Equiv.apply_symm_apply _ _
        exact congrArg (fun z => g.hom.app _ z) h3.symm
      have h4 := adj.homEquiv_naturality_right_symm ((b F).symm (a F f)) g
      exact ((congrArg (fun z => (adj.homEquiv _ F').symm ((b F').symm z)) h1).trans
        (congrArg (fun z => (adj.homEquiv _ F').symm z) h2)).trans h4)

attribute [local instance high] hasSheafify_affineEtale

/-- A complex `Z` of sheaves of `ℤ/N`-modules is zero if every map `(v_! ℤ/N)[i] → Z` is zero, for `v : V → X`
étale with `V` affine. -/
theorem isZero_of_hom_extensionByZero (Z : DerivedCategory (EtaleModules.{u, 0} (ZMod N) X))
    (hZ : ∀ (V : Scheme.{u}) (v : V ⟶ X) [Etale v] [IsAffine V] (i : ℤ)
      (φ : ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v).obj
        ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := V) N)))⟦i⟧ ⟶ Z), φ = 0) : IsZero Z := by
  -- maps into `Z[n]` are zero too
  have hZ' : ∀ (U : X.AffineEtale) (n : ℤ)
      (φ : (affineEtaleConstantUnbounded.{u, 0} (ZMod N) X).obj U ⟶ Z⟦n⟧), φ = 0 := by
    intro U n φ
    let V : X.Etale := (AffineEtale.Spec X).obj U
    have hV : IsAffine V.left := inferInstanceAs (IsAffine (Spec _))
    let vh : V.left ⟶ X := V.hom
    have hj : Etale vh := V.prop
    let W : X.Etale := (Etale.smallEtaleCompose V.hom).obj (etaleSiteTerminal V.left)
    let e : W ≅ V := MorphismProperty.Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans (Category.id_comp _).symm)
    let P : DerivedCategory (EtaleModules.{u, 0} (ZMod N) X) :=
      (affineEtaleConstantUnbounded.{u, 0} (ZMod N) X).obj U
    let c₀ : (etaleModuleExtensionByZero.{u, 0} (ZMod N) vh).obj (unitSheaf (X := V.left) N) ≅
        (etaleModuleFreeYoneda.{u, 0} (ZMod N) X).obj V :=
      (freeYonedaIsoExtensionByZeroLevel N V).symm ≪≫ (etaleModuleFreeYoneda.{u, 0} (ZMod N) X).mapIso e
    let c : (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) vh).obj
        ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := V.left) N)) ≅ P :=
      (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} (ZMod N) vh).app _ ≪≫
        ((etaleModuleExtensionByZero.{u, 0} (ZMod N) vh).mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso c₀
    let e' : Z⟦n⟧⟦-n⟧ ≅ Z := (shiftEquiv (DerivedCategory (EtaleModules.{u, 0} (ZMod N) X)) n).unitIso.symm.app Z
    have h1 : (shiftFunctor _ (-n)).map c.hom ≫ ((shiftFunctor _ (-n)).map φ ≫ e'.hom) = 0 :=
      hZ V.left vh (-n) _
    have h2 : (shiftFunctor _ (-n)).map φ ≫ e'.hom = 0 :=
      (cancel_epi ((shiftFunctor _ (-n)).map c.hom)).1 (h1.trans comp_zero.symm)
    have h3 : (shiftFunctor _ (-n)).map φ = 0 := (cancel_mono e'.hom).1 (h2.trans zero_comp.symm)
    exact (shiftFunctor _ (-n)).map_injective (by rw [h3, Functor.map_zero])
  have hH : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor _ n).obj Z) := by
    intro n
    let H := (DerivedCategory.homologyFunctor (EtaleModules.{u, 0} (ZMod N) X) n).obj Z
    have hP : IsZero (affineEtaleHomPresheafUnbounded.{u, 0} (ZMod N) X Z n) := by
      refine (Functor.isZero_iff _).2 (fun U => ?_)
      have : Subsingleton ((affineEtaleHomPresheafUnbounded.{u, 0} (ZMod N) X Z n).obj U) :=
        ⟨fun a b => ULift.ext _ _ ((hZ' U.unop n a.down).trans (hZ' U.unop n b.down).symm)⟩
      exact AddCommGrpCat.isZero_of_subsingleton _
    have hR : IsZero ((affineEtaleAbelianRestriction.{u, 0} (ZMod N) X).obj H) :=
      IsZero.of_iso (Functor.map_isZero _ hP)
        (affineEtaleHomPresheafSheafificationIso.{u, 0} Z n).symm
    let F := (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u + 1} (ZMod N)) AddCommGrpCat.{u + 1})).obj H
    have hF : 𝟙 F = 0 := by
      refine sheafHom_ext_of_affineEtale (fun U => ?_)
      have hU : 𝟙 (((affineEtaleAbelianRestriction.{u, 0} (ZMod N) X).obj H).obj.obj (op U)) = 0 :=
        congrArg (fun f => f.hom.app (op U)) ((IsZero.iff_id_eq_zero _).1 hR)
      ext x
      have hx := congrArg (fun f => (f.hom (ULift.up x)).down) hU
      exact hx
    rw [IsZero.iff_id_eq_zero]
    apply (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u + 1} (ZMod N)) AddCommGrpCat.{u + 1})).map_injective
    rw [Functor.map_zero, CategoryTheory.Functor.map_id]
    exact hF
  have h1 : Z.IsLE (-1) := (DerivedCategory.isLE_iff _ _).2 (fun i _ => hH i)
  have h2 : Z.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 (fun i _ => hH i)
  exact DerivedCategory.TStructure.t.isZero Z (-1) 0 (by omega)

/-- `v_! ⊣ v^*` on the derived categories, `v` étale. -/
noncomputable def derivedExtensionByZeroAdj (Λ : Type) [CommRing Λ] {V : Scheme.{u}} (v : V ⟶ X) [Etale v] :
    etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ v ⊣ etaleModuleDerivedInverseImage.{u, 0} Λ v :=
  ((etaleModuleExtensionByZeroAdj.{u, 0} Λ v).mapDerivedCategory.ofNatIsoLeft
    (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} Λ v).symm).ofNatIsoRight
      (Dualizing.mapDerivedCategoryNatIso _ _ (etaleModuleInverseImageRestrictionIso.{u, 0} Λ v).symm)

end Detection

section Trace

variable {A B : Type*} [Category* A] [Category* B] {Φ : A ⥤ B} {R L : B ⥤ A} (adj : Φ ⊣ R)

/-- A natural map `Φ(L K) → K` gives a natural map `L K → R K`. -/
def adjointNatTrans (c : L ⋙ Φ ⟶ 𝟭 B) : L ⟶ R where
  app K := adj.homEquiv _ _ (c.app K)
  naturality K K' g := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
    exact congrArg _ (c.naturality g)

/-- `L K → R K` is an isomorphism if and only if `y ↦ Φ(y) ≫ c` is a bijection `Hom(G, L K) → Hom(Φ G, K)`
for every `G`. -/
theorem isIso_adjointNatTrans_app_iff (c : L ⋙ Φ ⟶ 𝟭 B) (K : B) :
    IsIso ((adjointNatTrans adj c).app K) ↔
      ∀ G, Function.Bijective fun y : G ⟶ L.obj K => Φ.map y ≫ c.app K := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun G => ?_
  have h : (fun y : G ⟶ L.obj K => y ≫ (adjointNatTrans adj c).app K) =
      adj.homEquiv G K ∘ fun y : G ⟶ L.obj K => Φ.map y ≫ c.app K := by
    funext y
    exact (adj.homEquiv_naturality_left y (c.app K)).symm
  rw [h]
  exact Function.Bijective.of_comp_iff' (adj.homEquiv G K).bijective _

end Trace

section Devissage

variable {k : Type u} [Field k] [IsSepClosed k] {N : ℕ} [NeZero N] {W : Scheme.{u}} (f : W ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace W] [QuasiSeparatedSpace W]
  (j : CompactificationOf (Over.mk f))
  {R : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) ⥤
    DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)}
  (adj : derivedLowerShriekUnbounded.{u, 0} f j (ZMod N) ⊣ R)

/-- The functor `- ⊗ Λ[m]` on `D(W)`, written in a way that shows that it is a triangulated functor. -/
noncomputable def tensorShifted (m : ℤ) : DerivedCategory (EtaleModules.{u, 0} (ZMod N) W) ⥤
    DerivedCategory (EtaleModules.{u, 0} (ZMod N) W) :=
  (etaleModulesEquivalence.{u, 0} (ZMod N) W).functor.mapDerivedCategory ⋙
    (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor (etaleRingedSite.{u, 0} (ZMod N) W).O).flip.obj
      ((etaleDerivedEquivalence.{u, 0} (ZMod N) W).functor.obj (shiftedUnit (ZMod N) W m)) ⋙
    (etaleModulesEquivalence.{u, 0} (ZMod N) W).inverse.mapDerivedCategory

noncomputable instance (m : ℤ) : (tensorShifted (N := N) (W := W) m).CommShift ℤ := by
  unfold tensorShifted
  infer_instance

instance (m : ℤ) : (tensorShifted (N := N) (W := W) m).IsTriangulated := by
  unfold tensorShifted
  infer_instance

/-- The functor `- ⊗ Λ[m]` is the shift by `m`. -/
noncomputable def tensorShiftedIso (m : ℤ) : tensorShifted (N := N) (W := W) m ≅
    shiftFunctor (DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)) m :=
  (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) : tensorShifted (N := N) (W := W) m ≅
    (etaleDerivedTensor.{u, 0} (ZMod N) W).flip.obj (shiftedUnit (ZMod N) W m)) ≪≫
      tensorShiftedUnitIso (ZMod N) W m

/-- The functor `Rq_* v^*`, for `v : V → W` étale and `q : V → Spec k`: the cohomology of `V`. -/
noncomputable abbrev sectionsFunctor {V : Scheme.{u}} (v : V ⟶ W) :
    DerivedCategory (EtaleModules.{u, 0} (ZMod N) W) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) :=
  etaleModuleDerivedInverseImage.{u, 0} (ZMod N) v ⋙
    etaleModuleDerivedDirectImageUnbounded.{u, 0} (ZMod N) (v ≫ f)

/-- `v_! q^* ⊣ Rq_* v^*`. -/
noncomputable def sectionsAdj {V : Scheme.{u}} (v : V ⟶ W) [Etale v] :
    etaleModuleDerivedInverseImage.{u, 0} (ZMod N) (v ≫ f) ⋙
        etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v ⊣ sectionsFunctor f v :=
  (etaleModuleDerivedInverseImageAdj.{u, 0} (ZMod N) (v ≫ f)).comp (derivedExtensionByZeroAdj (ZMod N) v)

omit [IsSepClosed k] [IsSeparated f] [QuasiCompact f] [QuasiSeparatedSpace W] [CompactSpace W] in
/-- `Rq_* v^*` respects direct sums, if `V` is affine. -/
theorem preservesCoproducts_sectionsFunctor {V : Scheme.{u}} (v : V ⟶ W) [Etale v] [IsAffine V]
    (I : Type (u + 1)) : PreservesColimitsOfShape (Discrete I) (sectionsFunctor (N := N) f v) := by
  have hft : LocallyOfFiniteType (v ≫ f) := inferInstance
  have haff : ∀ g : V ⟶ Spec (.of k), QuasiCompact g ∧ QuasiSeparated g := fun g => by
    have : IsAffineHom g := isAffineHom_of_isAffine _
    exact ⟨inferInstance, inferInstance⟩
  have hqc : QuasiCompact (v ≫ f) := (haff _).1
  have hqs : QuasiSeparated (v ≫ f) := (haff _).2
  have hcd := Hom.etaleCohomologicalDimension_lt_top_of_finiteType k (v ≫ f) (𝟙 (Spec (.of k))) (v ≫ f)
    (Category.comp_id _)
  have h1 := preservesColimitsOfShape_derivedDirectImage_of_natCast_eq_zero (v ≫ f) hcd (ZMod N) N
    (Nat.pos_of_ne_zero (NeZero.ne N)) (ZMod.natCast_self N) _
    (Stacks.Injectives.KInjectiveResolution.homotopyCategoryUnit _ _
      (etaleModuleDerivedDirectImageUnboundedUnit.{u, 0} (ZMod N) (v ≫ f))) I
  have h2 := (etaleModuleDerivedInverseImageAdj.{u, 0}
    (ZMod N) v).leftAdjoint_preservesColimits.preservesColimitsOfShape (J := Discrete I)
  exact Limits.comp_preservesColimitsOfShape _ _

include adj in
/-- `Rq_* v^* Rf^!` respects direct sums, if `V` is affine: its left adjoint sends the generator `ℤ/N` to the
compact object `Rf_!(v_! ℤ/N)`. -/
theorem preservesCoproducts_upperShriek_sectionsFunctor {V : Scheme.{u}} (v : V ⟶ W) [Etale v] [IsAffine V]
    (I : Type (u + 1)) :
    PreservesColimitsOfShape (Discrete I) (R ⋙ sectionsFunctor (N := N) f v) := by
  let Φ := derivedLowerShriekUnbounded.{u, 0} f j (ZMod N)
  let := derivedLowerShriekUnboundedCommShift.{u, 0} (ZMod N) j
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} (ZMod N) j
  have hΦ : Φ.Additive := inferInstance
  let : R.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have hR : R.Additive := adj.right_adjoint_additive
  let := etaleModuleDerivedDirectImageUnboundedCommShift.{u, 0} (ZMod N) (v ≫ f)
  have := etaleModuleDerivedDirectImageUnbounded_isTriangulated.{u, 0} (ZMod N) (v ≫ f)
  let L := etaleModuleDerivedInverseImage.{u, 0} (ZMod N) (v ≫ f) ⋙
    etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v
  let adj' : L ⋙ Φ ⊣ R ⋙ sectionsFunctor (N := N) f v := (sectionsAdj f v).comp adj
  let : (R ⋙ sectionsFunctor (N := N) f v).CommShift ℤ := inferInstance
  have hS : (R ⋙ sectionsFunctor (N := N) f v).Additive := inferInstance
  let : (L ⋙ Φ).CommShift ℤ := adj'.leftAdjointCommShift ℤ
  have hL : (L ⋙ Φ).Additive := adj'.left_adjoint_additive
  have hc : ∀ X : Scheme.{u}, HasCoproducts.{u + 1} (DerivedCategory (EtaleModules.{u, 0} (ZMod N) X)) :=
    fun X => Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory _
  have := hc W
  have := hc (Spec (.of k))
  refine preservesColimitsOfShape_discrete_of_isCompactObject_map adj' (pointUnit N k) ?_
    (isCompactObject_pointUnit k N) ?_ I
  · intro Y hY
    exact isZero_of_hom_pointUnit Y fun n g => hY g ⟨_, n, Iso.refl _, by
      rw [ObjectProperty.singleton_iff]⟩
  · exact isCompactObject_of_iso (Φ.mapIso
      ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v).mapIso
        (etaleDerivedInverseImageSingleConstantIso.{u, 0} (ZMod N) (v ≫ f))))
      (isCompactObject_lowerShriekUnit j v)

include adj in
/-- A natural map `f^* K ⊗ Λ[m] → Rf^! K` is an isomorphism for every `K` if it is one for the shifts of
`ℤ/N`. -/
theorem isIso_app_of_isIso_app_pointUnit (m : ℤ)
    (τ : etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f ⋙ tensorShifted m ⟶ R)
    (hτ : ∀ n : ℤ, IsIso (τ.app ((pointUnit N k)⟦n⟧)))
    (K : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))) : IsIso (τ.app K) := by
  let := derivedLowerShriekUnboundedCommShift.{u, 0} (ZMod N) j
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} (ZMod N) j
  let : R.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have hRt : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  have hc : ∀ X : Scheme.{u}, HasCoproducts.{u + 1} (DerivedCategory (EtaleModules.{u, 0} (ZMod N) X)) :=
    fun X => Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory _
  have := hc (Spec (.of k))
  have hsmall : LocallySmall.{u + 1} (DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))) :=
    Stacks.Injectives.locallySmall_standardDerivedCategory _
  -- the claim after applying `Rq_* v^*`
  have key : ∀ (V : Scheme.{u}) (v : V ⟶ W) [Etale v] [IsAffine V],
      IsIso ((sectionsFunctor (N := N) f v).map (τ.app K)) := by
    intro V v _ _
    let := etaleModuleDerivedDirectImageUnboundedCommShift.{u, 0} (ZMod N) (v ≫ f)
    have := etaleModuleDerivedDirectImageUnbounded_isTriangulated.{u, 0} (ZMod N) (v ≫ f)
    let F := (etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f ⋙ tensorShifted m) ⋙ sectionsFunctor (N := N) f v
    let G := R ⋙ sectionsFunctor (N := N) f v
    have hG : ∀ I : Type (u + 1), PreservesColimitsOfShape (Discrete I) G :=
      preservesCoproducts_upperShriek_sectionsFunctor f j adj v
    have hF : ∀ I : Type (u + 1), PreservesColimitsOfShape (Discrete I) F := by
      intro I
      have h1 := preservesCoproducts_sectionsFunctor (N := N) f v I
      have h2 := (etaleModuleDerivedInverseImageAdj.{u, 0}
        (ZMod N) f).leftAdjoint_preservesColimits.preservesColimitsOfShape (J := Discrete I)
      have h3 : PreservesColimitsOfShape (Discrete I) (tensorShifted (N := N) (W := W) m) :=
        preservesColimitsOfShape_of_natIso (tensorShiftedIso m).symm
      have h4 : PreservesColimitsOfShape (Discrete I)
          (etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f ⋙ tensorShifted m) :=
        Limits.comp_preservesColimitsOfShape _ _
      exact Limits.comp_preservesColimitsOfShape _ _
    exact StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      (F := F) (G := G) (Functor.whiskerRight τ (sectionsFunctor (N := N) f v))
      (fun _ : PUnit.{u + 2} => pointUnit N k) (fun _ => isCompactObject_pointUnit k N)
      (fun Y hY => isZero_of_hom_pointUnit Y fun n g => hY g ⟨_, n, Iso.refl _,
        ObjectProperty.ofObj_apply _ PUnit.unit⟩)
      (fun _ n => by
        have := hτ n
        exact inferInstanceAs (IsIso ((sectionsFunctor (N := N) f v).map (τ.app ((pointUnit N k)⟦n⟧))))) K
  -- the cone is zero
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (τ.app K)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_hom_extensionByZero N C fun V v _ _ i φ => ?_)
  let := etaleModuleDerivedDirectImageUnboundedCommShift.{u, 0} (ZMod N) (v ≫ f)
  have := etaleModuleDerivedDirectImageUnbounded_isTriangulated.{u, 0} (ZMod N) (v ≫ f)
  have hC : IsZero ((sectionsFunctor (N := N) f v).obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((sectionsFunctor (N := N) f v).map_distinguished _ hT)).2 (key V v)
  have hC' : IsZero ((sectionsFunctor (N := N) f v).obj (C⟦-i⟧)) :=
    (Functor.map_isZero (shiftFunctor _ (-i)) hC).of_iso
      (((sectionsFunctor (N := N) f v).commShiftIso (-i)).app C)
  let X := (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v).obj
    ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := V) N))
  have hX : ∀ ψ : X ⟶ C⟦-i⟧, ψ = 0 := by
    intro ψ
    let e := (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod N) v).mapIso
      (etaleDerivedInverseImageSingleConstantIso.{u, 0} (ZMod N) (v ≫ f))
    have h1 : e.hom ≫ ψ = 0 := by
      apply ((sectionsAdj f v).homEquiv (pointUnit N k) _).injective
      exact hC'.eq_of_tgt _ _
    exact (cancel_epi e.hom).1 (h1.trans comp_zero.symm)
  let e' : X ≅ X⟦i⟧⟦-i⟧ := (shiftEquiv (DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)) i).unitIso.app X
  have h1 : φ⟦-i⟧' = 0 := (cancel_epi e'.hom).1 ((hX _).trans comp_zero.symm)
  exact (shiftFunctor _ (-i)).map_injective (by rw [h1, Functor.map_zero])

end Devissage

section Main

variable {k : Type u} [Field k] [IsSepClosed k]

/-- `K ⊗ ℤ/N ≅ K` on `Spec k`, naturally in `K`. -/
noncomputable def tensorPointUnitIso (k : Type u) [Field k] (N : ℕ) :
    (etaleDerivedTensor.{u, 0} (ZMod N) (Spec (.of k))).flip.obj (pointUnit N k) ≅ 𝟭 _ :=
  (etaleDerivedTensor.{u, 0} (ZMod N) (Spec (.of k))).flip.mapIso
      ((shiftFunctorZero (DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))) ℤ).symm.app
        (pointUnit N k)) ≪≫
    tensorShiftedUnitIso (ZMod N) (Spec (.of k)) 0 ≪≫
    shiftFunctorZero (DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k)))) ℤ

/-- XVIII.3.2.5 for the base `Spec k`, `k` separably closed: let `N` be invertible in `k`, and
`f : W → Spec k` smooth of relative dimension `d`, with `W` noetherian. There is a natural map
`Rf_!(f^* K[2d]) → K`, for `K` in the derived category of sheaves of `ℤ/N`-modules on `Spec k`, such that
`y ↦ Rf_!(y) ≫ tr_K` is a bijection from `Hom(G, f^* K[2d])` to `Hom(Rf_! G, K)`, for all complexes `G` on `W`
and `K` on `Spec k`. The complexes may be unbounded. `Rf_!` is computed with any compactification of `f`.

SGA: any base, with a sheaf of rings killed by `N`. There is no twist: over `k` it does nothing, once a root of
unity is chosen. SGA says that `tr` is the trace map of 2.13; this is not compared here. -/
theorem exists_trace_natTrans_forall_bijective (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    (jc : CompactificationOf (Over.mk f)) :
    ∃ tr : (etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f ⋙ shiftFunctor _ ((2 * d : ℕ) : ℤ)) ⋙
        derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N) ⟶ 𝟭 _,
      ∀ (K : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))))
        (G : DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)), Function.Bijective
        (fun y : G ⟶ ((etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f).obj K)⟦((2 * d : ℕ) : ℤ)⟧ =>
          (derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)).map y ≫ tr.app K) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  have : CompactSpace W := inferInstance
  have : QuasiCompact f := inferInstance
  have : LocallyOfFiniteType f := inferInstance
  have : QuasiSeparatedSpace W := NoetherianSpace.to_quasiSeparatedSpace
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  have hN' := exists_natCast_zmod_eq_zero N hN0
  let m : ℤ := ((2 * d : ℕ) : ℤ)
  let L := etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f
  let Φ := derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N)
  let TA := etaleDerivedTensor.{u, 0} (ZMod N) W
  let TB := etaleDerivedTensor.{u, 0} (ZMod N) (Spec (.of k))
  let adj := @Adjunction.ofIsLeftAdjoint _ _ _ _ Φ
    ((isLeftAdjoint_derivedLowerShriekUnbounded f (ZMod N) hN').2 _)
  obtain ⟨t, ht⟩ := exists_trace_forall_bijective_of_isSepClosed N hN d f jc
  have hΛ : IsAddTorsion (ZMod N) := fun a => isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨N, Nat.pos_of_ne_zero hN0, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  let π := projectionNatIso (ZMod N) jc hΛ
  -- the trace for every complex
  let c : (L ⋙ TA.flip.obj (shiftedUnit (ZMod N) W m)) ⋙ Φ ⟶ 𝟭 _ :=
    traceNatTrans TA TB π t (tensorPointUnitIso k N)
  let i : tensorShifted (N := N) (W := W) m ≅ TA.flip.obj (shiftedUnit (ZMod N) W m) :=
    tensorShiftedIso m ≪≫ (tensorShiftedUnitIso (ZMod N) W m).symm
  -- it is an isomorphism for the shifts of `ℤ/N`
  have hiso : ∀ n : ℤ, IsIso ((adjointNatTrans adj c).app ((pointUnit N k)⟦n⟧)) := by
    intro n
    have h1 : (TA.obj (L.obj ((pointUnit N k)⟦n⟧))).IsEquivalence :=
      isEquivalence_tensor_obj (ZMod N) W n (etaleDerivedEquivalenceInverseImageShiftIso.{u, 0} (ZMod N) W f n)
    have h2 : (TB.obj ((pointUnit N k)⟦n⟧)).IsEquivalence :=
      isEquivalence_tensor_obj (ZMod N) _ n (etaleDerivedEquivalenceShiftSingleConstantIso.{u, 0} (ZMod N) _ n)
    exact (isIso_adjointNatTrans_app_iff adj c _).2
      (bijective_traceNatTrans TA TB π t (tensorPointUnitIso k N) ((pointUnit N k)⟦n⟧) ht)
  -- so it is an isomorphism for every complex
  have hall : ∀ K, IsIso ((adjointNatTrans adj c).app K) := by
    intro K
    have h1 := isIso_app_of_isIso_app_pointUnit f jc adj m
      (Functor.whiskerLeft L i.hom ≫ adjointNatTrans adj c) (fun n => by
        have := hiso n
        exact IsIso.comp_isIso' (inferInstanceAs (IsIso (i.hom.app _))) this) K
    have h2 : IsIso ((Functor.whiskerLeft L i.hom).app K) := inferInstanceAs (IsIso (i.hom.app _))
    rw [NatTrans.comp_app] at h1
    exact IsIso.of_isIso_comp_left ((Functor.whiskerLeft L i.hom).app K) ((adjointNatTrans adj c).app K)
  let s : L ⋙ shiftFunctor _ m ≅ L ⋙ TA.flip.obj (shiftedUnit (ZMod N) W m) :=
    Functor.isoWhiskerLeft L (tensorShiftedUnitIso (ZMod N) W m).symm
  refine ⟨Functor.whiskerRight s.hom Φ ≫ c, fun K G => ?_⟩
  have h1 := (isIso_adjointNatTrans_app_iff adj c K).1 (hall K) G
  have h2 : (fun y : G ⟶ (L ⋙ shiftFunctor _ m).obj K =>
      Φ.map y ≫ (Functor.whiskerRight s.hom Φ ≫ c).app K) =
      (fun y : G ⟶ (L ⋙ TA.flip.obj (shiftedUnit (ZMod N) W m)).obj K => Φ.map y ≫ c.app K) ∘
        (fun y => y ≫ s.hom.app K) := by
    funext y
    show Φ.map y ≫ Φ.map (s.hom.app K) ≫ c.app K = Φ.map (y ≫ s.hom.app K) ≫ c.app K
    rw [Functor.map_comp, Category.assoc]
  show Function.Bijective (fun y : G ⟶ (L ⋙ shiftFunctor _ m).obj K =>
      Φ.map y ≫ (Functor.whiskerRight s.hom Φ ≫ c).app K)
  rw [h2]
  exact h1.comp ((isIso_iff_yoneda_map_bijective (s.hom.app K)).1 inferInstance G)

/-- XVIII.3.2.5 for the base `Spec k`, `k` separably closed, in the form `Rf^! ≅ f^*[2d]`, for any right adjoint
`R` of `Rf_!`. The hypotheses and the differences with SGA are those of
`exists_trace_natTrans_forall_bijective`. -/
theorem nonempty_iso_upperShriek_of_isSepClosed (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ) {W : Scheme.{u}}
    (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f] [TopologicalSpace.NoetherianSpace W]
    (jc : CompactificationOf (Over.mk f))
    {R : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N) ⊣ R) :
    Nonempty (etaleModuleDerivedInverseImage.{u, 0} (ZMod N) f ⋙ shiftFunctor _ ((2 * d : ℕ) : ℤ) ≅ R) := by
  obtain ⟨tr, htr⟩ := exists_trace_natTrans_forall_bijective N hN d f jc
  have h : ∀ K, IsIso ((adjointNatTrans adj tr).app K) := fun K =>
    (isIso_adjointNatTrans_app_iff adj tr K).2 (htr K)
  have := NatIso.isIso_of_isIso_app (adjointNatTrans adj tr)
  exact ⟨asIso (adjointNatTrans adj tr)⟩

end Main

end SGA.SGA4.ExposeXVIII
