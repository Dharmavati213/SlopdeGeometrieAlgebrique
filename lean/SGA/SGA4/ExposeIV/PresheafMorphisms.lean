/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topos.MorphismOfTopoi
import SGA.SGA4.ExposeI.KanExtensionFormulas
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Sites.Sheafification
import StacksFrontier.CategoryTheory.Sites.MorphismOfSitesLimits

/-!
# SGA 4 IV 4.4.1, 4.6.1, 4.7.4, 4.8, 4.9.2: the empty topos, `Ĉ` for variable `C`, `C~ → Ĉ`

* IV 4.4.1: the empty topos `φ_top`, whose category of sheaves `Φ` is the final category (here
  `Discrete PUnit`), has a morphism to every topos `E` (`toEmptyTopos`; `E` needs only a final
  object), and any two morphisms `φ_top → E` have exactly one 2-morphism between them
  (`MorphismOfTopoi.instUniqueHomOfEmpty`): `Homtop(φ_top, E)` is equivalent to the punctual
  category.
* IV 4.6.1: a functor `f : C ⥤ C'` of small categories defines a morphism of topoi `Ĉ → Ĉ'`
  with inverse image `F ↦ F ∘ f` and direct image the right Kan extension (`presheafMorphism`);
  `f^*` has the left adjoint `f_!` too (`presheafMorphismLowerShriekAdjunction`).
* IV 4.6.2: `f ↦ f̂` is a fully faithful functor `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')`
  (`presheafMorphismFunctor`, `presheafMorphismFunctorFullyFaithful`; by Yoneda,
  `Hom(f, g) ≃ Hom(g^*, f^*)`, `precompHomEquiv`).
* IV 4.8: for a small site `C`, the associated sheaf functor and the inclusion are the inverse and
  direct image of a morphism of topoi `C~ → Ĉ` (`sheafificationMorphism`), functorial in `C` for
  cocontinuous functors (`sheafificationMorphism_comp_iso`).
* IV 4.9.2, sufficiency: a continuous left exact functor out of a site with finite limits is a
  morphism of sites (`isMorphismOfSites_of_preservesFiniteLimits`, Stacks). The converse for a
  topology coarser than the canonical one is not formalized.

* IV 4.4.2: there is a morphism `E → φ_top` iff the initial object of `E` is final
  (`nonempty_morphismOfTopoi_toEmpty_iff`), two such morphisms have exactly one 2-morphism
  between them (`MorphismOfTopoi.instUniqueHomToEmpty`), and such a morphism is an equivalence of
  topoi when `E` has strict initial objects (`isEquivalence_inverseImage_toEmpty`).

* IV 4.7.4, sufficiency: for `u` continuous and cocontinuous, the inverse image of `ũ` is
  restriction (`ofIsCocontinuousInverseImageIso`), which has a left adjoint `ũ_!`
  (`ofIsCocontinuous_inverseImage_isRightAdjoint`).

The punctual case of 4.6.2 (the functor `C' ⥤ Points(Ĉ')` need not be an equivalence) is in
`PunctualPoints`. Not formalized: the necessity in 4.7.4.
-/

open CategoryTheory Limits Opposite

universe w v u

namespace SGA.SGA4.ExposeIV

section Empty

variable (E : Type u) [Category.{v} E]

/-- Every cone in `Discrete PUnit` is a limit cone. -/
def isLimitOfDiscretePUnit {J : Type*} [Category J] {K : J ⥤ Discrete PUnit.{w + 1}}
    (c : Cone K) : IsLimit c where
  lift _ := eqToHom (Subsingleton.elim _ _)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- Every functor to `Discrete PUnit` preserves limits. -/
lemma preservesFiniteLimits_toDiscretePUnit (F : E ⥤ Discrete PUnit.{w + 1}) :
    PreservesFiniteLimits F :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨isLimitOfDiscretePUnit _⟩⟩⟩⟩

/-- **IV.4.4.1**: the morphism of topoi `φ_top → E` from the empty topos, whose category of
sheaves is the final category: the direct image sends the point to the final object of `E`. -/
noncomputable def toEmptyTopos [HasTerminal E] : MorphismOfTopoi (Discrete PUnit.{w + 1}) E where
  pushforward := (Functor.const _).obj (⊤_ E)
  inverseImage := (Functor.const E).obj ⟨PUnit.unit⟩
  adj := Adjunction.mkOfHomEquiv
    { homEquiv X _ :=
        { toFun _ := terminal.from X
          invFun _ := eqToHom (Subsingleton.elim _ _)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := terminal.hom_ext _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := terminal.hom_ext _ _ }
  preservesFiniteLimits := preservesFiniteLimits_toDiscretePUnit E _

variable {E}

/-- For a morphism of topoi `f : φ_top → E`, the direct image of the point is a final object of
`E`. -/
def isTerminalPushforwardOfEmpty (f : MorphismOfTopoi (Discrete PUnit.{w + 1}) E)
    (X : Discrete PUnit.{w + 1}) : IsTerminal (f.pushforward.obj X) :=
  IsTerminal.ofUniqueHom (fun Y ↦ f.adj.homEquiv Y X (eqToHom (Subsingleton.elim _ _)))
    (fun Y _ ↦ (f.adj.homEquiv Y X).symm.injective (Subsingleton.elim _ _))

/-- **IV.4.4.1**: between two morphisms of topoi `φ_top → E` from the empty topos there is
exactly one 2-morphism; so `Homtop(φ_top, E)` is equivalent to the punctual category as soon as it
is nonempty (`toEmptyTopos`). -/
noncomputable instance MorphismOfTopoi.instUniqueHomOfEmpty
    (f g : MorphismOfTopoi (Discrete PUnit.{w + 1}) E) : Unique (f ⟶ g) where
  default :=
    ({ app X := (isTerminalPushforwardOfEmpty g X).from _
       naturality _ _ _ := (isTerminalPushforwardOfEmpty g _).hom_ext _ _ } :
      f.pushforward ⟶ g.pushforward)
  uniq _ := NatTrans.ext <| funext fun X ↦ (isTerminalPushforwardOfEmpty g X).hom_ext _ _


/-- Every object of `Discrete PUnit` is initial. -/
def isInitialDiscretePUnit (X : Discrete PUnit.{w + 1}) : IsInitial X :=
  IsInitial.ofUniqueHom (fun _ ↦ eqToHom (Subsingleton.elim _ _)) (fun _ _ ↦ Subsingleton.elim _ _)

/-- Every object of `Discrete PUnit` is final. -/
def isTerminalDiscretePUnit (X : Discrete PUnit.{w + 1}) : IsTerminal X :=
  IsTerminal.ofUniqueHom (fun _ ↦ eqToHom (Subsingleton.elim _ _)) (fun _ _ ↦ Subsingleton.elim _ _)

/-- **IV.4.4.2**: there is a morphism of topoi `E → φ_top` to the empty topos if and only if the
initial object of `E` is also final. -/
theorem nonempty_morphismOfTopoi_toEmpty_iff [HasInitial E] :
    Nonempty (MorphismOfTopoi E (Discrete PUnit.{w + 1})) ↔ Nonempty (IsTerminal (⊥_ E)) := by
  constructor
  · rintro ⟨f⟩
    let pt : Discrete PUnit.{w + 1} := ⟨PUnit.unit⟩
    have hI : IsInitial (f.inverseImage.obj pt) :=
      IsInitial.ofUniqueHom (fun X ↦ (f.adj.homEquiv pt X).symm (eqToHom (Subsingleton.elim _ _)))
        (fun X m ↦ (f.adj.homEquiv pt X).injective (Subsingleton.elim _ _))
    have := f.preservesFiniteLimits
    have hT : IsTerminal (f.inverseImage.obj pt) :=
      (isTerminalDiscretePUnit pt).isTerminalObj f.inverseImage
    exact ⟨hT.ofIso (hI.uniqueUpToIso initialIsInitial)⟩
  · rintro ⟨h⟩
    refine ⟨{ pushforward := (Functor.const E).obj ⟨PUnit.unit⟩
              inverseImage := (Functor.const _).obj (⊥_ E)
              adj := Adjunction.mkOfHomEquiv
                { homEquiv X Y :=
                    { toFun _ := eqToHom (Subsingleton.elim _ _)
                      invFun _ := initial.to Y
                      left_inv _ := initial.hom_ext _ _
                      right_inv _ := Subsingleton.elim _ _ }
                  homEquiv_naturality_left_symm _ _ := initial.hom_ext _ _
                  homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }
              preservesFiniteLimits := ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} _ ↦ ⟨?_⟩⟩⟩⟩ }⟩
    exact
      { lift s := h.from _
        fac s j := h.hom_ext _ _
        uniq s m _ := h.hom_ext _ _ }

/-- **IV.4.4.2**: between two morphisms of topoi `E → φ_top` there is exactly one 2-morphism. -/
noncomputable instance MorphismOfTopoi.instUniqueHomToEmpty
    (f g : MorphismOfTopoi E (Discrete PUnit.{w + 1})) : Unique (f ⟶ g) where
  default :=
    ({ app _ := eqToHom (Subsingleton.elim _ _)
       naturality _ _ _ := Subsingleton.elim _ _ } : f.pushforward ⟶ g.pushforward)
  uniq _ := NatTrans.ext <| funext fun _ ↦ Subsingleton.elim _ _

/-- **IV.4.4.2**: a morphism of topoi `E → φ_top` to the empty topos is an equivalence of topoi:
its inverse image is an equivalence. Here `E` has strict initial objects (every topos has, see
`hasStrictInitialObjects_topos`): every object of `E` then has a map to `∅ = e` and so is
initial. -/
theorem isEquivalence_inverseImage_toEmpty [HasInitial E] [HasStrictInitialObjects E]
    (f : MorphismOfTopoi E (Discrete PUnit.{w + 1})) : f.inverseImage.IsEquivalence := by
  obtain ⟨h⟩ := (nonempty_morphismOfTopoi_toEmpty_iff (E := E)).1 ⟨f⟩
  have hI (X : E) : IsInitial X := by
    have := initialIsInitial.isIso_to (h.from X)
    exact initialIsInitial.ofIso (asIso (h.from X)).symm
  have : f.inverseImage.Full :=
    ⟨fun {_ _} _ ↦ ⟨eqToHom (Subsingleton.elim _ _), (hI _).hom_ext _ _⟩⟩
  have : f.inverseImage.Faithful := ⟨fun {_ _} _ _ _ ↦ Subsingleton.elim _ _⟩
  have : f.inverseImage.EssSurj := ⟨fun X ↦ ⟨⟨PUnit.unit⟩, ⟨(hI _).uniqueUpToIso (hI X)⟩⟩⟩
  exact { }

end Empty

section Presheaf

variable {C : Type w} [SmallCategory C] {C' : Type w} [SmallCategory C']

/-- **IV.4.6.1**: a functor `f : C ⥤ C'` of small categories defines a morphism of topoi
`Ĉ → Ĉ'`, with inverse image `f^* F = F ∘ f` and direct image `f_*`, the right Kan extension
along `fᵒᵖ`. -/
noncomputable def presheafMorphism (f : C ⥤ C') :
    MorphismOfTopoi (Cᵒᵖ ⥤ Type w) (C'ᵒᵖ ⥤ Type w) where
  pushforward := f.op.ran
  inverseImage := (Functor.whiskeringLeft _ _ _).obj f.op
  adj := f.op.ranAdjunction (Type w)
  preservesFiniteLimits := by
    have : PreservesLimitsOfSize.{0, 0} ((Functor.whiskeringLeft _ _ (Type w)).obj f.op) :=
      (f.op.lanAdjunction (Type w)).rightAdjoint_preservesLimits
    infer_instance

theorem presheafMorphism_inverseImage (f : C ⥤ C') :
    (presheafMorphism f).inverseImage = (Functor.whiskeringLeft _ _ (Type w)).obj f.op :=
  rfl


/-- **IV.4.6.1**: `f^*` also has a left adjoint `f_!`, the left Kan extension along `fᵒᵖ`, which
extends `f` (`ExposeI.yonedaCompLanIso`): three adjoint functors `f_! ⊣ f^* ⊣ f_*`. -/
noncomputable def presheafMorphismLowerShriekAdjunction (f : C ⥤ C') :
    f.op.lan ⊣ (presheafMorphism f).inverseImage :=
  f.op.lanAdjunction (Type w)

/-- The morphism `f̂ ⟶ ĝ` of morphisms of topoi defined by `u : f ⟶ g` (IV.4.6.2): it corresponds to
`g^* ⟶ f^*`, precomposition with `uᵒᵖ` (IV 3.2.1). -/
noncomputable def presheafMorphismMap {f g : C ⥤ C'} (u : f ⟶ g) :
    presheafMorphism f ⟶ presheafMorphism g :=
  ((MorphismOfTopoi.fullyFaithfulInverseImageFunctor _ _).preimage
    (X := Opposite.op (presheafMorphism g)) (Y := Opposite.op (presheafMorphism f))
    ((Functor.whiskeringLeft _ _ (Type w)).map (NatTrans.op u))).unop

lemma presheafMorphismMap_op {f g : C ⥤ C'} (u : f ⟶ g) :
    (MorphismOfTopoi.inverseImageFunctor _ _).map (presheafMorphismMap u).op =
      (Functor.whiskeringLeft _ _ (Type w)).map (NatTrans.op u) :=
  (MorphismOfTopoi.fullyFaithfulInverseImageFunctor _ _).map_preimage _

lemma presheafMorphismMap_id (f : C ⥤ C') : presheafMorphismMap (𝟙 f) = 𝟙 _ := by
  apply Quiver.Hom.op_inj
  apply (MorphismOfTopoi.fullyFaithfulInverseImageFunctor _ _).map_injective
  rw [presheafMorphismMap_op, NatTrans.op_id, CategoryTheory.Functor.map_id, op_id,
    CategoryTheory.Functor.map_id]
  rfl

lemma presheafMorphismMap_comp {f g h : C ⥤ C'} (u : f ⟶ g) (v : g ⟶ h) :
    presheafMorphismMap (u ≫ v) = presheafMorphismMap u ≫ presheafMorphismMap v := by
  apply Quiver.Hom.op_inj
  apply (MorphismOfTopoi.fullyFaithfulInverseImageFunctor _ _).map_injective
  rw [presheafMorphismMap_op, op_comp, CategoryTheory.Functor.map_comp, presheafMorphismMap_op,
    presheafMorphismMap_op, NatTrans.op_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- **IV.4.6.2**: the functor `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')`, `f ↦ f̂`. -/
noncomputable def presheafMorphismFunctor :
    (C ⥤ C') ⥤ MorphismOfTopoi (Cᵒᵖ ⥤ Type w) (C'ᵒᵖ ⥤ Type w) where
  obj f := presheafMorphism f
  map u := presheafMorphismMap u
  map_id := presheafMorphismMap_id
  map_comp := presheafMorphismMap_comp

/-- `u ↦ (u^op)^*`: transformations `f ⟶ g` are the transformations `g^* ⟶ f^*` of precomposition
functors on presheaves of sets (Yoneda). -/
noncomputable def precompHomEquiv (f g : C ⥤ C') :
    (f ⟶ g) ≃ ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj g.op ⟶
      (Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op) where
  toFun u := (Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).map (NatTrans.op u)
  invFun θ :=
    { app X := (θ.app (yoneda.obj (g.obj X))).app (op X) (𝟙 (g.obj X))
      naturality X X' φ := by
        have h1 := ConcreteCategory.congr_hom
          ((θ.app (yoneda.obj (g.obj X'))).naturality φ.op) (𝟙 (g.obj X'))
        have h2 := ConcreteCategory.congr_hom
          (congr_app (θ.naturality (yoneda.map (g.map φ))) (op X)) (𝟙 (g.obj X))
        simp only [Functor.whiskeringLeft_obj_obj, Functor.comp_map, Functor.op_map,
          types_comp_apply, yoneda_obj_map, Quiver.Hom.unop_op] at h1 h2
        simp only [Functor.whiskeringLeft_obj_map, NatTrans.comp_app, Functor.whiskerLeft_app,
          types_comp_apply, Functor.op_obj, yoneda_map_app] at h2
        simp at h1 h2
        rw [← h1, h2] }
  left_inv u := by
    ext X
    simp
  right_inv θ := by
    ext F X s
    obtain ⟨X⟩ := X
    have h := ConcreteCategory.congr_hom
      (congr_app (θ.naturality (yonedaEquiv.symm s : yoneda.obj (g.obj X) ⟶ F)) (op X))
      (𝟙 (g.obj X))
    simp only [Functor.whiskeringLeft_obj_map, NatTrans.comp_app, Functor.whiskerLeft_app,
      types_comp_apply, Functor.op_obj] at h
    simpa using h.symm

/-- **IV.4.6.2**: the functor `Hom(C, C') ⥤ Homtop(Ĉ, Ĉ')` is fully faithful:
`Hom(f̂, ĝ) ≃ Hom(g^*, f^*) ≃ Hom(f, g)`. -/
noncomputable def presheafMorphismFunctorFullyFaithful :
    (presheafMorphismFunctor (C := C) (C' := C')).FullyFaithful where
  preimage {f g} t :=
    (precompHomEquiv f g).symm ((MorphismOfTopoi.inverseImageFunctor _ _).map t.op)
  map_preimage {f g} t := by
    apply Quiver.Hom.op_inj
    apply (MorphismOfTopoi.fullyFaithfulInverseImageFunctor _ _).map_injective
    change (MorphismOfTopoi.inverseImageFunctor _ _).map (presheafMorphismMap _).op = _
    rw [presheafMorphismMap_op]
    exact (precompHomEquiv f g).apply_symm_apply _
  preimage_map {f g} u := by
    change (precompHomEquiv f g).symm
      ((MorphismOfTopoi.inverseImageFunctor _ _).map (presheafMorphismMap u).op) = u
    rw [presheafMorphismMap_op]
    exact (precompHomEquiv f g).symm_apply_apply u

end Presheaf

section Sheafification

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) [HasSheafify J (Type w)]

/-- **IV.4.8**: for a small site `C`, the associated sheaf functor `a : Ĉ ⥤ C~` is the inverse
image and the inclusion `C~ ⥤ Ĉ` the direct image of a morphism of topoi `p : C~ → Ĉ`. -/
noncomputable def sheafificationMorphism : MorphismOfTopoi (Sheaf J (Type w)) (Cᵒᵖ ⥤ Type w) where
  pushforward := sheafToPresheaf J (Type w)
  inverseImage := presheafToSheaf J (Type w)
  adj := sheafificationAdjunction J (Type w)
  preservesFiniteLimits := inferInstance

theorem sheafificationMorphism_pushforward :
    (sheafificationMorphism J).pushforward = sheafToPresheaf J (Type w) ∧
      (sheafificationMorphism J).inverseImage = presheafToSheaf J (Type w) :=
  ⟨rfl, rfl⟩


variable {C' : Type w} [SmallCategory C'] (K : GrothendieckTopology C') [HasSheafify K (Type w)]

/-- **IV.4.8**: for a cocontinuous functor `f : C ⥤ C'` of sites, the square of morphisms of topoi
`p' ∘ f̃ ≅ f̂ ∘ p` (with `p : C~ → Ĉ`, `p' : C'~ → Ĉ'`) commutes up to a canonical isomorphism: on
direct images, `f̃_*` followed by the inclusion is the inclusion followed by `f̂_* = Ran`. -/
noncomputable def sheafificationMorphism_comp_iso (f : C ⥤ C') [f.IsCocontinuous J K] :
    (sheafificationMorphism K).comp (MorphismOfTopoi.ofIsCocontinuous (Type w) f J K) ≅
      (presheafMorphism f).comp (sheafificationMorphism J) where
  hom := (f.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type w) J K).hom
  inv := (f.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type w) J K).inv
  hom_inv_id := (f.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type w) J K).hom_inv_id
  inv_hom_id := (f.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type w) J K).inv_hom_id

end Sheafification

/-- **IV.4.9.2**, sufficiency: a continuous functor `u : C ⥤ D` that is left exact, with `C`
finitely complete, is a morphism of sites `D → C` (its `u^s` is left exact). -/
alias isMorphismOfSites_of_preservesFiniteLimits :=
  CategoryTheory.Functor.isMorphismOfSites_of_preservesFiniteLimits

section ContinuousCocontinuous

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- IV.4.7: for `u : C ⥤ D` continuous and cocontinuous between small sites, the inverse image
`a ∘ û^* ∘ i` of the morphism of topoi `ũ : C~ → D~` is restriction `u^s`. -/
noncomputable def ofIsCocontinuousInverseImageIso (u : C ⥤ D) [u.IsContinuous J K]
    [u.IsCocontinuous J K] :
    (MorphismOfTopoi.ofIsCocontinuous (Type w) u J K).inverseImage ≅
      u.sheafPushforwardContinuous (Type w) J K :=
  (MorphismOfTopoi.ofIsCocontinuous (Type w) u J K).adj.leftAdjointUniq
    (u.sheafAdjunctionCocontinuous (Type w) J K)

/-- IV.4.7.4, sufficiency: the morphism of topoi defined by a continuous and cocontinuous functor
has an `f_!`: its inverse image is a right adjoint. -/
theorem ofIsCocontinuous_inverseImage_isRightAdjoint (u : C ⥤ D) [u.IsContinuous J K]
    [u.IsCocontinuous J K] :
    (MorphismOfTopoi.ofIsCocontinuous (Type w) u J K).inverseImage.IsRightAdjoint :=
  have : (u.sheafPushforwardContinuous (Type w) J K).IsRightAdjoint :=
    (u.sheafAdjunctionContinuous (Type w) J K).isRightAdjoint
  Functor.isRightAdjoint_of_iso (ofIsCocontinuousInverseImageIso u).symm

end ContinuousCocontinuous

end SGA.SGA4.ExposeIV
