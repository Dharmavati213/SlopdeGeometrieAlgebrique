/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import SGA.SGA4.ExposeI.IndFunctors
import SGA.SGA4.ExposeI.ProAdjoints
import SGA.SGA4.ExposeI.SetLimits

/-!
# SGA 4, Exposé I, §8: limits of ind-objects, and maps of pro-objects

`L : Ind C → Ĉ` is mathlib's `Ind.inclusion C`, and `c : C → Ind C` is `Ind.yoneda`.

* 8.2.5.1 and 8.10.5: the maps between two ind-objects, or two pro-objects.
* 8.5.4.4: the colimit of a filtered system of ind-objects given in indexed form.
* 8.9.1 a): `L` and `c` commute with all limits that exist.
* 8.9.1 b): if `C` is small and has finite colimits, then `Ind C` has small limits.
* 8.9.3: the product of ind-objects `“colim” X(α)_i`.
* 8.9.4: limits in `Ind C` of a type `J`, when `J` is `C`-admissible.
* 8.11.6: functors to sets with a pro-adjoint.
* 8.12.8.1: a functor to sets is representable if it is pro-representable and commutes with limits.
-/

universe w w' v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type u} [Category.{v} C]

section Maps

/-- Maps to a limit, as compatible families of maps. -/
noncomputable def homLimitEquivSections {D : Type*} [Category.{w} D] {J : Type*} [Category* J]
    (F : J ⥤ D) [HasLimit F] (X : D) :
    (X ⟶ limit F) ≃ (F ⋙ coyoneda.obj (op X)).sections where
  toFun f := ⟨fun j => f ≫ limit.π F j, fun {j j'} a => by simp⟩
  invFun s := limit.lift F (Cone.mk X (NatTrans.mk s.1 fun j j' a =>
    (Category.id_comp _).trans (s.2 a).symm))
  left_inv f := limit.hom_ext fun j => by simp
  right_inv s := Subtype.ext (funext fun j => by simp)

/-- Maps out of a colimit, as compatible families of maps. -/
noncomputable def homColimitEquivSections {D : Type*} [Category.{w} D] {J : Type*} [Category* J]
    (F : J ⥤ D) [HasColimit F] (X : D) :
    (colimit F ⟶ X) ≃ (F.op ⋙ yoneda.obj X).sections where
  toFun f := ⟨fun j => colimit.ι F j.unop ≫ f, fun {j j'} a => by simp⟩
  invFun s := colimit.desc F (Cocone.mk X (NatTrans.mk (fun j => s.1 (op j)) fun j j' a =>
    (s.2 a.op).trans (Category.comp_id _).symm))
  left_inv f := colimit.hom_ext fun j => by simp
  right_inv s := Subtype.ext (funext fun j => by simp)

/-- The maps from `X` in `C` to an ind-object `Z` are the sections of the presheaf `L(Z)` on `X`. -/
noncomputable def yonedaOpCompIso (Z : Ind C) :
    (Ind.yoneda (C := C)).op ⋙ yoneda.obj Z ≅ (Ind.inclusion C).obj Z :=
  NatIso.ofComponents (fun X => (Ind.yonedaHomEquiv X.unop Z).toIso) fun a => by
    ext b
    exact Ind.yonedaHomEquiv_comp a.unop b

/-- I.8.2.5: the maps from `“colim” X_i` to an ind-object `Z` are the compatible families of
sections of `L(Z)` on the `X_i`. -/
noncomputable def indHomEquiv {I : Type v} [SmallCategory I] [IsFiltered I] (X : I ⥤ C)
    (Z : Ind C) : ((Ind.lim I).obj X ⟶ Z) ≃ (X.op ⋙ (Ind.inclusion C).obj Z).sections :=
  (homColimitEquivSections (X ⋙ Ind.yoneda) Z).trans
    ((Functor.sectionsFunctor _).mapIso (Functor.isoWhiskerLeft X.op (yonedaOpCompIso Z))).toEquiv

/-- I.8.2.2.2: `L(“colim” Y_j)(X)` is the colimit of the sets `Hom(X, Y_j)`. -/
noncomputable def indInclusionLimIso {J : Type v} [SmallCategory J] [IsFiltered J] (Y : J ⥤ C) :
    (Ind.inclusion C).obj ((Ind.lim J).obj Y) ≅ colimit (Y ⋙ yoneda) :=
  Ind.limCompInclusion.app Y

/-- I.8.2.5.1: the maps from `“colim” X_i` to `“colim” Y_j` are `lim_i colim_j Hom(X_i, Y_j)`. The
limit is the set of compatible families, and `colim_j Hom(X_i, Y_j)` is the value at `X_i` of the
colimit of the presheaves of the `Y_j`. -/
noncomputable def indHomEquivLimColim {I J : Type v} [SmallCategory I] [IsFiltered I]
    [SmallCategory J] [IsFiltered J] (X : I ⥤ C) (Y : J ⥤ C) :
    ((Ind.lim I).obj X ⟶ (Ind.lim J).obj Y) ≃ (X.op ⋙ colimit (Y ⋙ yoneda)).sections :=
  (indHomEquiv X _).trans
    ((Functor.sectionsFunctor _).mapIso (Functor.isoWhiskerLeft X.op (indInclusionLimIso Y))).toEquiv

/-- I.8.10.5: the maps from a pro-object `P` to `“lim” Y_j` are the compatible families of maps from
`P` to the `Y_j`. -/
noncomputable def proHomEquiv {J : Type v} [SmallCategory J] [IsCofiltered J] (P : Pro C)
    (Y : J ⥤ C) : (P ⟶ (Pro.lim J).obj Y) ≃
      (Y ⋙ Pro.of ⋙ CategoryTheory.coyoneda.obj (op P)).sections :=
  homLimitEquivSections (Y ⋙ Pro.of) P

/-- I.8.10.5: `Hom(“lim” X_i, T)`, for `T` in `C`, is the colimit of the sets `Hom(X_i, T)`,
naturally in `T`. Together with `proHomEquiv`, this says that the maps from `“lim” X_i` to
`“lim” Y_j` are `lim_j colim_i Hom(X_i, Y_j)`. -/
theorem nonempty_isColimit_proHom {I : Type v} [SmallCategory I] [IsCofiltered I] (X : I ⥤ C) :
    Nonempty (IsColimit (Pro.limCocone X)) :=
  ⟨Pro.isColimitLimCocone X⟩

end Maps

section Limits

/-- I.8.9.1 a): the functor `L : Ind C → Ĉ` commutes with all limits that exist, of any size. -/
theorem indInclusion_preservesLimits : PreservesLimitsOfSize.{w, w'} (Ind.inclusion C) where
  preservesLimitsOfShape {J _} := by
    refine preservesLimitsOfShape_of_evaluation _ _ fun X => ?_
    exact preservesLimitsOfShape_of_natIso (Ind.coyonedaIso X.unop)

/-- I.8.9.1 a): the functor `c : C → Ind C` commutes with all limits that exist, of any size. -/
theorem indYoneda_preservesLimits : PreservesLimitsOfSize.{w, w'} (Ind.yoneda (C := C)) where
  preservesLimitsOfShape {J _} := by
    have : PreservesLimitsOfShape J (Ind.yoneda ⋙ Ind.inclusion C) :=
      preservesLimitsOfShape_of_natIso Ind.yonedaCompInclusion.symm
    have : ReflectsLimitsOfShape J (Ind.inclusion C) := inferInstance
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (Ind.inclusion C)

/-- A limit of left exact presheaves is left exact. -/
theorem preservesFiniteLimits_limit {D : Type*} [Category* D] {J : Type v} [SmallCategory J]
    (F : J ⥤ D ⥤ Type v) (hF : ∀ j, PreservesFiniteLimits (F.obj j)) :
    PreservesFiniteLimits (limit F) where
  preservesFiniteLimits K _ _ := by
    have (j : J) : PreservesLimitsOfShape K (F.obj j) :=
      (hF j).preservesFiniteLimits K
    have e : limit F ≅ F.flip ⋙ lim := limitIsoFlipCompLim F
    have : PreservesLimitsOfShape K F.flip :=
      preservesLimitsOfShape_of_evaluation _ _ fun j => inferInstanceAs
        (PreservesLimitsOfShape K (F.obj j))
    exact preservesLimitsOfShape_of_natIso e.symm

/-- I.8.9.1 b): if `C` is small and has finite colimits, then `Ind C` has small limits. -/
theorem ind_hasLimits_of_hasFiniteColimits (C : Type v) [SmallCategory C] [HasFiniteColimits C] :
    HasLimitsOfSize.{v, v} (Ind C) where
  has_limits_of_shape J _ := by
    let P : ObjectProperty (Cᵒᵖ ⥤ Type v) := IsIndObject
    have : P.IsClosedUnderIsomorphisms := ⟨fun e h => IsIndObject.map e.hom h⟩
    have : P.IsClosedUnderLimitsOfShape J := .mk' (by
      rintro X ⟨F, hF⟩
      refine (isIndObject_iff_preservesFiniteLimits _).2 ?_
      exact preservesFiniteLimits_limit F fun j =>
        (isIndObject_iff_preservesFiniteLimits _).1 (hF j))
    have : HasLimitsOfShape J P.FullSubcategory := inferInstance
    exact Adjunction.hasLimitsOfShape_of_equivalence (Ind.equivalence C).functor

/-- I.8.9.1 b), as in SGA: `C` is equivalent to a small category. -/
theorem ind_hasLimits_of_essentiallySmall [EssentiallySmall.{v} C] [HasFiniteColimits C] :
    HasLimitsOfSize.{v, v} (Ind C) := by
  let e := equivSmallModel.{v} C
  have : HasFiniteColimits (SmallModel.{v} C) :=
    ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  have := ind_hasLimits_of_hasFiniteColimits (SmallModel.{v} C)
  have : (Ind.map e.functor).IsEquivalence := by
    rw [indMap_isEquivalence_iff]
    exact ⟨inferInstance, inferInstance, fun Y =>
      ⟨e.inverse.obj Y, ⟨Retract.ofIso (e.counitIso.app Y).symm⟩⟩⟩
  exact ⟨fun J _ => Adjunction.hasLimitsOfShape_of_equivalence (Ind.map e.functor)⟩

end Limits

section Indexed

/-- I.8.5.4.4: let `Φ(j, i)` be a functor of two variables with values in `C`, both index categories
small and filtered. Then `“colim”_j “colim”_i Φ(j, i)` is `“colim”_{(j, i)} Φ(j, i)`. -/
theorem nonempty_colimit_indLim_iso {J I : Type v} [SmallCategory J] [IsFiltered J]
    [SmallCategory I] [IsFiltered I] (Φ : J × I ⥤ C) :
    Nonempty (colimit (Functor.curry.obj Φ ⋙ Ind.lim I) ≅ (Ind.lim (J × I)).obj Φ) := by
  let e : Functor.curry.obj (Φ ⋙ Ind.yoneda) ⋙ colim ≅ Functor.curry.obj Φ ⋙ Ind.lim I :=
    NatIso.ofComponents (fun j => Iso.refl _) (fun a => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rfl)
  have h : HasColimit (Functor.curry.obj (Φ ⋙ Ind.yoneda) ⋙ colim) := inferInstance
  exact ⟨(HasColimit.isoOfNatIso e).symm ≪≫
    (colimitIsoColimitCurryCompColim (Φ ⋙ Ind.yoneda)).symm⟩

variable {J : Type v} [SmallCategory J] [FinCategory J] {I : Type v} [SmallCategory I]
  [IsFiltered I] {φ : J ⥤ Ind C} {Φ : J ⥤ I ⥤ C} (e : Φ ⋙ Ind.lim I ≅ φ)

include e in
/-- I.8.9.4, limits: let `φ(j) = “colim”_i Φ(j, i)` be given in indexed form, with `J` finite. If,
for every `i`, the functor `j ↦ Φ(j, i)` has a limit in `Ind C`, then `φ` has a limit. -/
theorem hasLimit_of_indexed_of_ind [∀ i, HasLimit (Φ.flip.obj i ⋙ Ind.yoneda)] : HasLimit φ := by
  let Ψ : J ⥤ I ⥤ Cᵒᵖ ⥤ Type v := Φ ⋙ (Functor.whiskeringRight I C _).obj yoneda
  have h₁ (i : I) : IsIndObject ((limit Ψ).obj i) := by
    have : PreservesLimitsOfSize.{v, v} (Ind.inclusion C) := indInclusion_preservesLimits
    let a : (Ind.inclusion C).obj (limit (Φ.flip.obj i ⋙ Ind.yoneda)) ≅ (limit Ψ).obj i :=
      preservesLimitIso (Ind.inclusion C) _ ≪≫
        HasLimit.isoOfNatIso (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (Φ.flip.obj i) Ind.yonedaCompInclusion) ≪≫
        (limitObjIsoLimitCompEvaluation Ψ i).symm
    exact IsIndObject.map a.hom (Ind.isIndObject_inclusion_obj _)
  have h₂ : IsIndObject (colimit (limit Ψ)) := isIndObject_colimit I (limit Ψ) h₁
  have : HasExactColimitsOfShape I (Cᵒᵖ ⥤ Type v) := presheaf_hasExactColimitsOfShape I
  have : PreservesFiniteLimits (colim : (I ⥤ Cᵒᵖ ⥤ Type v) ⥤ _) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  let b : Ψ ⋙ colim ≅ φ ⋙ Ind.inclusion C :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ Ind.limCompInclusion.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _
  let c : colimit (limit Ψ) ≅ limit (φ ⋙ Ind.inclusion C) :=
    preservesLimitIso colim Ψ ≪≫ HasLimit.isoOfNatIso b
  have h₃ : IsIndObject (limit (φ ⋙ Ind.inclusion C)) := IsIndObject.map c.hom h₂
  let X : ObjectProperty.FullSubcategory (IsIndObject (C := C)) := ⟨_, h₃⟩
  let d : (Ind.inclusion C).obj ((Ind.equivalence C).inverse.obj X) ≅
      limit (φ ⋙ Ind.inclusion C) :=
    (ObjectProperty.ι _).mapIso ((Ind.equivalence C).counitIso.app X)
  have := createsLimitOfFullyFaithfulOfIso (K := φ) (F := Ind.inclusion C) _ d
  exact hasLimit_of_created φ (Ind.inclusion C)

include e in
omit [FinCategory J] in
/-- I.8.9.4, colimits: let `φ(j) = “colim”_i Φ(j, i)` be given in indexed form. If, for every `i`,
the functor `j ↦ Φ(j, i)` has a colimit in `Ind C`, then `φ` has a colimit. (`J` need not be
finite.) -/
theorem hasColimit_of_indexed_of_ind [∀ i, HasColimit (Φ.flip.obj i ⋙ Ind.yoneda)] :
    HasColimit φ := by
  let Ψ : J ⥤ I ⥤ Ind C := Φ ⋙ (Functor.whiskeringRight I C _).obj Ind.yoneda
  have (i : I) : HasColimit (Ψ.flip.obj i) :=
    inferInstanceAs (HasColimit (Φ.flip.obj i ⋙ Ind.yoneda))
  have : HasColimit (Ψ ⋙ colim) := inferInstance
  exact hasColimit_of_iso (F := Ψ ⋙ colim) (G := φ)
    (e.symm ≪≫ (Functor.associator _ _ _).symm)

variable (C J)

/-- I.8.9.4: let `J` be a finite category which is `C`-admissible. Then `Ind C` has all limits of
type `J` if and only if the functors `J → C` have limits in `Ind C`. -/
theorem hasLimitsOfShape_ind_iff (hJ : Ind.IsAdmissible C J) :
    HasLimitsOfShape J (Ind C) ↔ ∀ ψ : J ⥤ C, HasLimit (ψ ⋙ Ind.yoneda) :=
  ⟨fun _ _ => inferInstance, fun h => ⟨fun φ => by
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := hJ φ
    exact hasLimit_of_indexed_of_ind e⟩⟩

omit [FinCategory J] in
/-- I.8.9.4: let `J` be a small category which is `C`-admissible. Then `Ind C` has all colimits of
type `J` if and only if the functors `J → C` have colimits in `Ind C`. -/
theorem hasColimitsOfShape_ind_iff (hJ : Ind.IsAdmissible C J) :
    HasColimitsOfShape J (Ind C) ↔ ∀ ψ : J ⥤ C, HasColimit (ψ ⋙ Ind.yoneda) :=
  ⟨fun _ _ => inferInstance, fun h => ⟨fun φ => by
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := hJ φ
    exact hasColimit_of_indexed_of_ind e⟩⟩

end Indexed

section Products

variable {A : Type v} {I : A → Type v} [∀ a, SmallCategory (I a)] [∀ a, IsFiltered (I a)]
  (X : ∀ a, I a ⥤ C) [∀ k : ∀ a, I a, HasProduct fun a => (X a).obj (k a)]

/-- The ind-object of the products `∏_a X(a)_{k(a)}`, indexed by the families `k`. -/
noncomputable def piDiagram : (∀ a, I a) ⥤ C where
  obj k := ∏ᶜ fun a => (X a).obj (k a)
  map f := Limits.Pi.map fun a => (X a).map (f a)
  map_id k := Limits.Pi.hom_ext _ _ fun a => by simp
  map_comp f g := Limits.Pi.hom_ext _ _ fun a => by simp

/-- The presheaf of a product is the product of the presheaves. -/
noncomputable def piDiagramCompYoneda :
    piDiagram X ⋙ yoneda ≅ pointwiseProduct fun a => X a ⋙ yoneda :=
  NatIso.ofComponents (fun k => PreservesProduct.iso yoneda fun a => (X a).obj (k a)) (by
    intro k k' f
    have h₁ (k : ∀ a, I a) (a : A) :
        (PreservesProduct.iso yoneda fun a => (X a).obj (k a)).hom ≫
          Pi.π (fun a => yoneda.obj ((X a).obj (k a))) a =
        yoneda.map (Pi.π (fun a => (X a).obj (k a)) a) := by
      rw [PreservesProduct.iso_hom, piComparison_comp_π]
    have h₂ (a : A) : (pointwiseProduct fun a => X a ⋙ yoneda).map f ≫
        Pi.π (fun a => yoneda.obj ((X a).obj (k' a))) a =
        Pi.π (fun a => yoneda.obj ((X a).obj (k a))) a ≫ yoneda.map ((X a).map (f a)) :=
      Limits.Pi.map_π _ _
    have h₃ (a : A) : (piDiagram X).map f ≫ Pi.π (fun a => (X a).obj (k' a)) a =
        Pi.π (fun a => (X a).obj (k a)) a ≫ (X a).map (f a) :=
      Limits.Pi.map_π (fun a => (X a).map (f a)) a
    refine Limits.Pi.hom_ext _ _ fun a => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (yoneda.map ((piDiagram X).map f) ≫ ·)
      (h₁ k' a)).trans ?_)
    refine ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (h₃ a)).trans
      (yoneda.map_comp _ _))).trans ?_
    refine (congrArg (· ≫ yoneda.map ((X a).map (f a))) (h₁ k a).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg
      ((PreservesProduct.iso yoneda fun a => (X a).obj (k a)).hom ≫ ·) (h₂ a))).symm)

/-- I.8.9.3: let `X(a)`, `a ∈ A`, be ind-objects given by functors on small filtered categories
`I(a)`. Suppose that the products `∏_a X(a)_{k(a)}` exist in `C`, for all families of indices `k`.
Then the product of the ind-objects `X(a)` exists in `Ind C`, and it is `“colim”_k ∏_a
X(a)_{k(a)}`. -/
theorem exists_hasProduct_iso_piDiagram :
    ∃ _ : HasProduct fun a => (Ind.lim (I a)).obj (X a),
      Nonempty ((∏ᶜ fun a => (Ind.lim (I a)).obj (X a)) ≅ (Ind.lim (∀ a, I a)).obj (piDiagram X)) := by
  let G : Discrete A ⥤ Ind C := Discrete.functor fun a => (Ind.lim (I a)).obj (X a)
  let c (a : A) : Cocone (X a ⋙ yoneda) := colimit.cocone _
  obtain ⟨hc⟩ := IsIPCOfShape.nonempty_isColimit.{v} (c := c) fun a => colimit.isColimit _
  let e₁ : (Ind.inclusion C).obj ((Ind.lim (∀ a, I a)).obj (piDiagram X)) ≅
      ∏ᶜ fun a => colimit (X a ⋙ yoneda) :=
    Ind.limCompInclusion.app (piDiagram X) ≪≫ HasColimit.isoOfNatIso (piDiagramCompYoneda X) ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso hc
  let e₂ : G ⋙ Ind.inclusion C ≅ Discrete.functor fun a => colimit (X a ⋙ yoneda) :=
    Discrete.natIso fun a => Ind.limCompInclusion.app (X a.as)
  let e₃ : (Ind.inclusion C).obj ((Ind.lim (∀ a, I a)).obj (piDiagram X)) ≅
      limit (G ⋙ Ind.inclusion C) := e₁ ≪≫ (HasLimit.isoOfNatIso e₂).symm
  have := createsLimitOfFullyFaithfulOfIso (K := G) (F := Ind.inclusion C) _ e₃
  have h : HasLimit G := hasLimit_of_created G (Ind.inclusion C)
  exact ⟨h, ⟨(Ind.inclusion C).preimageIso (preservesLimitIso (Ind.inclusion C) G ≪≫ e₃.symm)⟩⟩

end Products

section ProAdjoints

variable (f : C ⥤ Type v)

/-- I.8.11.6: a functor to sets with a pro-adjoint is pro-representable. -/
theorem isProRepresentable_of_hasProAdjoint (h : f.HasProAdjoint) : f.IsProRepresentable :=
  (h PUnit).of_iso (Functor.isoWhiskerLeft f Coyoneda.punitIso ≪≫ f.rightUnitor)

/-- I.8.11.6: if `C` has small sums, then a functor from `C` to sets has a pro-adjoint if and only
if it is pro-representable. SGA prints "small products" instead of "small sums". The reason which
SGA gives (8.9.5 b) for the opposite category) needs sums. -/
theorem hasProAdjoint_iff_isProRepresentable [HasCoproducts.{v} C] :
    f.HasProAdjoint ↔ f.IsProRepresentable := by
  refine ⟨isProRepresentable_of_hasProAdjoint f, fun h Y => ?_⟩
  rw [isProRepresentable_iff_isIndObject] at h ⊢
  let G : Discrete Y ⥤ Cᵒᵖᵒᵖ ⥤ Type v := (Functor.const _).obj (unopUnop C ⋙ f)
  have : HasLimitsOfShape (Discrete Y) Cᵒᵖ := inferInstance
  have h₁ : IsIndObject (limit G) :=
    isIndObject_limit_of_discrete_of_hasLimitsOfShape G fun _ => h
  let c : Cone G :=
    { pt := unopUnop C ⋙ f ⋙ coyoneda.obj (op Y)
      π := Discrete.natTrans fun y =>
        { app := fun Z => ↾fun a : Y ⟶ f.obj Z.unop.unop => a y.as
          naturality := fun Z Z' b => rfl } }
  let hc : IsLimit c :=
    { lift := fun s =>
        { app := fun Z => ↾fun x => ↾fun y : Y => (s.π.app ⟨y⟩).app Z x
          naturality := fun Z Z' b => by
            ext x
            refine ConcreteCategory.hom_ext _ _ fun y => ?_
            exact ConcreteCategory.congr_hom ((s.π.app ⟨y⟩).naturality b) x }
      fac := fun s y => rfl
      uniq := fun s m hm => by
        ext Z x
        refine ConcreteCategory.hom_ext _ _ fun y => ?_
        exact congrArg (fun t => t.app Z x) (hm ⟨y⟩) }
  exact IsIndObject.map ((limit.isLimit G).conePointUniqueUpToIso hc).hom h₁

/-- A representable functor is pro-representable. -/
theorem isProRepresentable_coyoneda (X : C) : (coyoneda.obj (op X)).IsProRepresentable := by
  rw [isProRepresentable_iff_isIndObject]
  let e : yoneda.obj (op X) ≅ unopUnop C ⋙ coyoneda.obj (op X) :=
    NatIso.ofComponents (fun Z => (opEquiv Z.unop (op X)).toIso) fun a => rfl
  exact IsIndObject.map e.hom (isIndObject_yoneda (op X))

/-- I.8.11.6: if `C` is small and has finite limits, then a functor from `C` to sets has a
pro-adjoint if and only if it is pro-representable. SGA does not ask for finite limits, see
`exists_isProRepresentable_not_hasProAdjoint`. -/
theorem hasProAdjoint_iff_isProRepresentable_of_small [EssentiallySmall.{v} C] [HasFiniteLimits C] :
    f.HasProAdjoint ↔ f.IsProRepresentable := by
  rw [hasProAdjoint_iff_preservesFiniteLimits,
    Functor.isProRepresentable_iff_preservesFiniteLimits]

/-- I.8.11.6 is false as printed for small categories without finite limits: take for `C` the
category with two objects and no other arrows than the identities, and the functor represented by
one of the objects. -/
theorem exists_isProRepresentable_not_hasProAdjoint : ∃ f : Discrete Bool ⥤ Type,
    f.IsProRepresentable ∧ ¬ f.HasProAdjoint := by
  let f : Discrete Bool ⥤ Type := coyoneda.obj (op ⟨true⟩)
  refine ⟨f, isProRepresentable_coyoneda _, fun h => ?_⟩
  obtain ⟨R⟩ := h PEmpty
  obtain ⟨i, a, -⟩ := R.exists_map_elem (X := ⟨true⟩) (↾fun x : PEmpty => x.elim)
  obtain ⟨j, b, -⟩ := R.exists_map_elem (X := ⟨false⟩) (↾fun x : PEmpty => x.elim)
  obtain ⟨k, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs i j
  have h₁ := Discrete.eq_of_hom (R.F.map p ≫ a)
  have h₂ := Discrete.eq_of_hom (R.F.map q ≫ b)
  exact absurd (h₁.symm.trans h₂) (by decide)

end ProAdjoints

section Representable

variable [HasLimitsOfSize.{v, v} C] (F : C ⥤ Type v)

/-- I.8.12.8.1: let `C` be a category with small limits. A functor from `C` to sets is representable
if and only if it is pro-representable and commutes with small limits. -/
theorem isCorepresentable_iff_isProRepresentable :
    F.IsCorepresentable ↔ F.IsProRepresentable ∧ PreservesLimitsOfSize.{v, v} F := by
  constructor
  · intro h
    exact ⟨(isProRepresentable_coyoneda _).of_iso F.coreprW, preservesLimits_of_natIso F.coreprW⟩
  · rintro ⟨⟨R⟩, _⟩
    let L := limit R.F
    obtain ⟨e, he⟩ : ∃ e : F.obj L, ∀ i, F.map (limit.π R.F i) e = R.elem i := by
      let s : (R.F ⋙ F).sections := ⟨R.elem, fun {i j} a => R.map_elem a⟩
      let hl := isLimitOfPreserves F (limit.isLimit R.F)
      refine ⟨(Types.isLimitEquivSections hl).symm s, fun i => ?_⟩
      exact Types.isLimitEquivSections_symm_apply hl s i
    obtain ⟨i₀, g, hg⟩ := R.exists_map_elem e
    have key (i : R.I) : limit.π R.F i₀ ≫ g ≫ limit.π R.F i = limit.π R.F i := by
      have h₁ : F.map (g ≫ limit.π R.F i) (R.elem i₀) = F.map (𝟙 _) (R.elem i) := by
        rw [Functor.map_comp_apply, hg, he, Functor.map_id_apply]
      obtain ⟨k, p, p', hpp⟩ := (R.map_elem_eq_iff _ _).1 h₁
      rw [← limit.w R.F p, Category.assoc, hpp, Category.comp_id, limit.w]
    have hid : limit.π R.F i₀ ≫ g = 𝟙 L := limit.hom_ext fun i => by
      rw [Category.assoc, key, Category.id_comp]
    refine Functor.CorepresentableBy.isCorepresentable (X := L)
      { homEquiv := fun {X} => Equiv.ofBijective (fun a : L ⟶ X => F.map a e) ⟨?_, ?_⟩
        homEquiv_comp := fun a b => Functor.map_comp_apply F b a e }
    · intro a b hab
      have hab' : F.map (g ≫ a) (R.elem i₀) = F.map (g ≫ b) (R.elem i₀) := by
        rw [Functor.map_comp_apply, Functor.map_comp_apply, hg]
        exact hab
      obtain ⟨k, p, p', hpp⟩ := (R.map_elem_eq_iff _ _).1 hab'
      have h₁ := congrArg (limit.π R.F k ≫ ·) hpp
      simp only [← Category.assoc, limit.w, hid] at h₁
      exact (Category.id_comp a).symm.trans (h₁.trans (Category.id_comp b))
    · intro x
      obtain ⟨i, a, rfl⟩ := R.exists_map_elem x
      exact ⟨limit.π R.F i ≫ a, by simp only [Functor.map_comp_apply, he]⟩

end Representable

end SGA.SGA4.ExposeI
