/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.KunnethArrow

/-!
# SGA 4, Exposé XVIII, 3.2: one trace gives a trace for every complex

Let `Φ : A → B` be a functor with a projection formula `Φ(L K ⊗ G) ≅ K ⊗ Φ G`. A map
`t : Φ M → O`, where `O` is a unit for the tensor product, gives a natural map
`Φ(L K ⊗ M) → K ⊗ O ≅ K` (`traceNatTrans`). If `t` has the universal property of a right adjoint, then
the map for `K` has it too, as soon as `K ⊗ -` and `L K ⊗ -` are equivalences
(`bijective_traceNatTrans`).

The second part applies this to `Φ = Rf_!` and `L = f^*`: `projectionNatIso` is the projection formula
as an isomorphism of functors of two variables.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Prod

namespace SGA.SGA4.ExposeXVIII

section Formal

variable {A B : Type*} [Category* A] [Category* B] {Φ : A ⥤ B} {L : B ⥤ A} (TA : A ⥤ A ⥤ A)
  (TB : B ⥤ B ⥤ B)
  (π : L ⋙ TA ⋙ (Functor.whiskeringRight A A B).obj Φ ≅ TB ⋙ (Functor.whiskeringLeft A B B).obj Φ)
  {M : A} {O : B} (t : Φ.obj M ⟶ O) (u : TB.flip.obj O ≅ 𝟭 B)

/-- The trace `Φ(L K ⊗ M) ≅ K ⊗ Φ M → K ⊗ O ≅ K`, natural in `K`. -/
def traceNatTrans : (L ⋙ TA.flip.obj M) ⋙ Φ ⟶ 𝟭 B where
  app K := (π.hom.app K).app M ≫ (TB.obj K).map t ≫ u.hom.app K
  naturality K K' g := by
    have h1 := congrArg (fun z => z.app M) (π.hom.naturality g)
    have h2 := (TB.map g).naturality t
    have h3 := u.hom.naturality g
    dsimp at h1 h2 h3 ⊢
    rw [reassoc_of% h1, ← reassoc_of% h2, h3, Category.assoc, Category.assoc]

/-- If `y ↦ Φ(y) ≫ t` is a bijection from `Hom(G, M)` to `Hom(Φ G, O)` for every `G`, and if `K ⊗ -` and
`L K ⊗ -` are equivalences, then the same holds for the trace of `K`. -/
theorem bijective_traceNatTrans (K : B) [(TA.obj (L.obj K)).IsEquivalence] [(TB.obj K).IsEquivalence]
    (ht : ∀ G, Function.Bijective fun y : G ⟶ M => Φ.map y ≫ t) (G : A) :
    Function.Bijective fun y : G ⟶ (TA.obj (L.obj K)).obj M =>
      Φ.map y ≫ (traceNatTrans TA TB π t u).app K := by
  let S := TA.obj (L.obj K)
  let S' := TB.obj K
  let G' := S.objPreimage G
  let e : S.obj G' ≅ G := S.objObjPreimageIso G
  -- the map, read on `z : G' ⟶ M`
  have key : ∀ z : G' ⟶ M, Φ.map (e.inv ≫ S.map z) ≫ (traceNatTrans TA TB π t u).app K =
      Φ.map e.inv ≫ (π.hom.app K).app G' ≫ S'.map (Φ.map z ≫ t) ≫ u.hom.app K := by
    intro z
    have h1 := (π.hom.app K).naturality z
    dsimp [traceNatTrans, S, S'] at h1 ⊢
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of% h1]
    simp only [Category.assoc]
  let a : (G' ⟶ M) ≃ (G ⟶ S.obj M) :=
    (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans
      (e.homCongr (Iso.refl (S.obj M)))
  have ha : ∀ z, a z = e.inv ≫ S.map z := fun z => by
    simp [a, Functor.FullyFaithful.homEquiv, Iso.homCongr]
  let b : (Φ.obj G' ⟶ O) ≃ (Φ.obj G ⟶ K) :=
    (Functor.FullyFaithful.ofFullyFaithful S').homEquiv.trans
      ((((π.app K).app G').symm ≪≫ Φ.mapIso e).homCongr (u.app K))
  have hb : ∀ w, b w = Φ.map e.inv ≫ (π.hom.app K).app G' ≫ S'.map w ≫ u.hom.app K := fun w => by
    simp [b, Functor.FullyFaithful.homEquiv, Iso.homCongr]
  have h : (fun y : G ⟶ S.obj M => Φ.map y ≫ (traceNatTrans TA TB π t u).app K) ∘ a =
      b ∘ (fun z : G' ⟶ M => Φ.map z ≫ t) := by
    funext z
    show Φ.map (a z) ≫ _ = b (Φ.map z ≫ t)
    rw [ha, hb, key]
  have h' : Function.Bijective
      ((fun y : G ⟶ S.obj M => Φ.map y ≫ (traceNatTrans TA TB π t u).app K) ∘ a) := by
    rw [h]
    exact b.bijective.comp (ht G')
  exact (Function.Bijective.of_comp_iff _ a.bijective).1 h'

end Formal

section Composite

open ExposeXVII

variable {A B X : Type*} [Category* A] [Category* B] [Category* X] {L : B ⥤ A} (TA : A ⥤ A ⥤ A)
  (TB : B ⥤ B ⥤ B) (TX : X ⥤ X ⥤ X) {E : A ⥤ X} {pL : B ⥤ X} {pR : X ⥤ B} (adj : pL ⊣ pR)
  (μ : Functor.uncurry.obj TB ⋙ pL ⟶ pL.prod pL ⋙ Functor.uncurry.obj TX)
  (γ : L ⋙ TA ⋙ (Functor.whiskeringRight A A X).obj E ≅
    pL ⋙ TX ⋙ (Functor.whiskeringLeft A X X).obj E)

/-- The projection arrow `K ⊗ p_* Z → p_*(p^* K ⊗ Z)` is natural in `Z`. -/
theorem projectionArrow_naturality_right (K : B) {Z Z' : X} (z : Z ⟶ Z') :
    (TB.obj K).map (pR.map z) ≫ projectionArrow (Functor.uncurry.obj TB) (Functor.uncurry.obj TX) adj μ K Z' =
      projectionArrow (Functor.uncurry.obj TB) (Functor.uncurry.obj TX) adj μ K Z ≫
        pR.map ((TX.obj (pL.obj K)).map z) := by
  refine (adj.homEquiv_naturality_left _ _).symm.trans
    (Eq.trans (congrArg (adj.homEquiv _ _) ?_) (adj.homEquiv_naturality_right _ _))
  have h1 := μ.naturality ((𝟙 K, pR.map z) : (K, pR.obj Z) ⟶ (K, pR.obj Z'))
  have h2 := adj.counit.naturality z
  have h3 := congrArg (fun w => (TX.obj (pL.obj K)).map w) h2
  simp only [Functor.comp_obj, Functor.uncurry_obj_obj, Functor.prod_obj, Functor.comp_map,
    Functor.uncurry_obj_map, Functor.prod_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Functor.id_map, Functor.id_obj, Functor.map_comp] at h1 h3 ⊢
  rw [reassoc_of% h1, h3, Category.assoc]

/-- The projection arrow `K ⊗ p_* Z → p_*(p^* K ⊗ Z)` is natural in `K`. -/
theorem projectionArrow_naturality_left {K K' : B} (g : K ⟶ K') (Z : X) :
    (TB.map g).app (pR.obj Z) ≫
        projectionArrow (Functor.uncurry.obj TB) (Functor.uncurry.obj TX) adj μ K' Z =
      projectionArrow (Functor.uncurry.obj TB) (Functor.uncurry.obj TX) adj μ K Z ≫
        pR.map ((TX.map (pL.map g)).app Z) := by
  refine (adj.homEquiv_naturality_left _ _).symm.trans
    (Eq.trans (congrArg (adj.homEquiv _ _) ?_) (adj.homEquiv_naturality_right _ _))
  have h1 := μ.naturality ((g, 𝟙 (pR.obj Z)) : (K, pR.obj Z) ⟶ (K', pR.obj Z))
  have h2 := (TX.map (pL.map g)).naturality (adj.counit.app Z)
  simp only [Functor.comp_obj, Functor.uncurry_obj_obj, Functor.prod_obj, Functor.comp_map,
    Functor.uncurry_obj_map, Functor.prod_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Functor.id_obj] at h1 h2 ⊢
  rw [reassoc_of% h1, ← h2, Category.assoc]

/-- The projection formula for a composite `p_* ∘ E`, from the one of `p_*` and the one of `E`, as a
natural transformation in two variables. -/
def projectionNatTrans : TB ⋙ (Functor.whiskeringLeft A B B).obj (E ⋙ pR) ⟶
    L ⋙ TA ⋙ (Functor.whiskeringRight A A B).obj (E ⋙ pR) where
  app K :=
    { app := fun G => projectionArrow (Functor.uncurry.obj TB) (Functor.uncurry.obj TX) adj μ K (E.obj G) ≫
        pR.map ((γ.inv.app K).app G)
      naturality := fun G G' z => by
        have h1 := projectionArrow_naturality_right TB TX adj μ K (E.map z)
        have h2 := congrArg pR.map ((γ.inv.app K).naturality z)
        dsimp at h1 h2 ⊢
        rw [Functor.map_comp, Functor.map_comp] at h2
        rw [reassoc_of% h1, h2, Category.assoc] }
  naturality K K' g := by
    ext G
    have h1 := projectionArrow_naturality_left TB TX adj μ g (E.obj G)
    have h2 := congrArg (fun z => pR.map (z.app G)) (γ.inv.naturality g)
    dsimp at h1 h2 ⊢
    rw [Functor.map_comp, Functor.map_comp] at h2
    rw [reassoc_of% h1, h2, Category.assoc]

end Composite

section Etale

open ExposeXVII Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

variable (Λ : Type) [CommRing Λ] {X S : Scheme.{u}} {f : X ⟶ S} (j : CompactificationOf (Over.mk f))

/-- `j_!(f^* K ⊗ G) ≅ f̄^* K ⊗ j_! G`, for a compactification `j` of `f`, as an isomorphism of functors of
two variables. -/
noncomputable def extensionByZeroProjectionIso :
    etaleModuleDerivedInverseImage.{u, 0} Λ f ⋙ etaleDerivedTensor.{u, 0} Λ X ⋙
        (Functor.whiskeringRight _ _ _).obj
          (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ j.immersion) ≅
      etaleModuleDerivedInverseImage.{u, 0} Λ j.toBase ⋙ etaleDerivedTensor.{u, 0} Λ j.space ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ j.immersion) :=
  Functor.isoWhiskerRight ((etaleModuleDerivedInverseImageCompactificationIso.{u, 0} Λ j).symm ≪≫
      etaleModuleDerivedInverseImageSchemeCompIso.{u, 0} Λ j.immersion j.toBase)
        (etaleDerivedTensor.{u, 0} Λ X ⋙ (Functor.whiskeringRight _ _ _).obj
          (etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ j.immersion)) ≪≫
    Functor.isoWhiskerLeft (etaleModuleDerivedInverseImage.{u, 0} Λ j.toBase)
      (etaleDerivedProjectionIso.{u, 0} Λ j.immersion)

/-- XVII.5.2.9, natural in both variables: `Rf_!(f^* K ⊗ G) ≅ K ⊗ Rf_! G`. The ring `Λ` is constant,
commutative and torsion; `Rf_!` is computed with any compactification. -/
noncomputable def projectionNatIso (hΛ : IsAddTorsion Λ) :
    etaleModuleDerivedInverseImage.{u, 0} Λ f ⋙ etaleDerivedTensor.{u, 0} Λ X ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedLowerShriekUnbounded.{u, 0} f j Λ) ≅
      etaleDerivedTensor.{u, 0} Λ S ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedLowerShriekUnbounded.{u, 0} f j Λ) :=
  have : IsProper j.toBase := j.property.2
  have h : ∀ K G, IsIso (((projectionNatTrans (etaleDerivedTensor.{u, 0} Λ X)
      (etaleDerivedTensor.{u, 0} Λ S) (etaleDerivedTensor.{u, 0} Λ j.space)
      (etaleModuleDerivedInverseImageAdj.{u, 0} Λ j.toBase)
      (etaleDerivedInverseImageTensorIso.{u, 0} Λ j.toBase).hom
      (extensionByZeroProjectionIso Λ j)).app K).app G) := fun K G => by
    have h1 := isIso_projectionArrow_of_isProper Λ hΛ j.toBase K
      ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ j.immersion).obj G)
    exact IsIso.comp_isIso' h1 inferInstance
  have h' : ∀ K, IsIso ((projectionNatTrans (etaleDerivedTensor.{u, 0} Λ X)
      (etaleDerivedTensor.{u, 0} Λ S) (etaleDerivedTensor.{u, 0} Λ j.space)
      (etaleModuleDerivedInverseImageAdj.{u, 0} Λ j.toBase)
      (etaleDerivedInverseImageTensorIso.{u, 0} Λ j.toBase).hom
      (extensionByZeroProjectionIso Λ j)).app K) := fun K =>
    have := h K
    NatIso.isIso_of_isIso_app _
  have := NatIso.isIso_of_isIso_app (projectionNatTrans (etaleDerivedTensor.{u, 0} Λ X)
      (etaleDerivedTensor.{u, 0} Λ S) (etaleDerivedTensor.{u, 0} Λ j.space)
      (etaleModuleDerivedInverseImageAdj.{u, 0} Λ j.toBase)
      (etaleDerivedInverseImageTensorIso.{u, 0} Λ j.toBase).hom
      (extensionByZeroProjectionIso Λ j))
  (asIso (projectionNatTrans (etaleDerivedTensor.{u, 0} Λ X)
      (etaleDerivedTensor.{u, 0} Λ S) (etaleDerivedTensor.{u, 0} Λ j.space)
      (etaleModuleDerivedInverseImageAdj.{u, 0} Λ j.toBase)
      (etaleDerivedInverseImageTensorIso.{u, 0} Λ j.toBase).hom
      (extensionByZeroProjectionIso Λ j))).symm

variable (X)

/-- The sheaf `Λ` in degree `-m`, as a complex: `Λ[m]`. -/
noncomputable abbrev shiftedUnit (m : ℤ) : DerivedCategory (EtaleModules.{u, 0} Λ X) :=
  ((DerivedCategory.singleFunctor _ 0).obj
    (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ X.smallEtaleTopology))⟦m⟧

/-- `G ⊗ Λ[m] ≅ G[m]`, naturally in `G`. -/
noncomputable def tensorShiftedUnitIso (m : ℤ) :
    (etaleDerivedTensor.{u, 0} Λ X).flip.obj (shiftedUnit Λ X m) ≅
      shiftFunctor (DerivedCategory (EtaleModules.{u, 0} Λ X)) m :=
  (Functor.tensorRightOfUncurryIso (etaleDerivedTensor.{u, 0} Λ X) (shiftedUnit Λ X m)).symm ≪≫
    etaleTensorRightOfIso.{u, 0} Λ X (shiftedUnit Λ X m) ≪≫
    Functor.isoWhiskerLeft (etaleDerivedEquivalence.{u, 0} Λ X).functor
      (Functor.isoWhiskerRight
        (Functor.tensorRightOfCongr _ (etaleDerivedEquivalenceShiftSingleConstantIso.{u, 0} Λ X m) ≪≫
          Functor.tensorRightOfUncurryIso _ _ ≪≫
          Functor.flipObjShiftIsoOfUnitor _ _
            (Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorNatIso
              (etaleRingedSite.{u, 0} Λ X)
              (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
                (etaleRingedSite.{u, 0} Λ X).O)) m)
        (etaleDerivedEquivalence.{u, 0} Λ X).inverse) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((etaleModulesEquivalence.{u, 0} Λ X).functor.mapDerivedCategory.commShiftIso m).symm
      (etaleDerivedEquivalence.{u, 0} Λ X).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (etaleDerivedEquivalence.{u, 0} Λ X).unitIso.symm

/-- Tensoring on the left with an object that corresponds to `Λ[m]` is an equivalence. -/
theorem isEquivalence_tensor_obj {H : DerivedCategory (EtaleModules.{u, 0} Λ X)} (m : ℤ)
    (i : (etaleDerivedEquivalence.{u, 0} Λ X).functor.obj H ≅
      (Stacks.DerivedTensor.RingedSite.unitObject (etaleRingedSite.{u, 0} Λ X))⟦m⟧) :
    ((etaleDerivedTensor.{u, 0} Λ X).obj H).IsEquivalence := by
  have h1 := isEquivalence_etaleTensorRightOf.{u, 0} Λ X H m i
  have h2 : (etaleDerivedTensor.{u, 0} Λ X).obj H ≅
      (etaleDerivedTensor.{u, 0} Λ X).flip.obj H :=
    NatIso.ofComponents (fun G => etaleDerivedTensorBraidingIso.{u, 0} Λ X H G)
      (fun g => etaleDerivedTensorBraidingIso_naturality.{u, 0} Λ X H g)
  exact Functor.isEquivalence_of_iso
    ((Functor.tensorRightOfUncurryIso (etaleDerivedTensor.{u, 0} Λ X) H) ≪≫ h2.symm)

end Etale

end SGA.SGA4.ExposeXVIII
