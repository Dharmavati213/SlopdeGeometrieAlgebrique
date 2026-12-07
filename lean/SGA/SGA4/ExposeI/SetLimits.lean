/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Limits.Types.ColimitType
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Subfunctor.Subobject
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.SetTheory.Cardinal.Basic

/-!
# SGA 4, Exposé I, 2.3.2–2.6 and 3.3–3.6: limits of sets and of presheaves

* 2.3.2: sets and abelian groups have all small limits and colimits.
* 2.3.3: if every object of `I` receives an arrow from an object of a set `G`, then the limit over
  `I` embeds into the product over `G`. Dually, the colimit is a quotient of the sum over `G`.
* 2.6, 3.3: every colimit of sets, or of presheaves of sets, is universal (stable under base
  change).
* 3.5: `Hom(F, H)` is the limit of `H(X)` over `C/F`.
* 3.6: what happens to presheaves in a larger universe.
-/

universe w w' v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

/-- I.2.3.2: sets and abelian groups have all small limits and colimits. -/
theorem type_ab_hasLimits_hasColimits :
    (HasLimits (Type w) ∧ HasColimits (Type w)) ∧
      (HasLimits AddCommGrpCat.{w} ∧ HasColimits AddCommGrpCat.{w}) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

section Cardinality

variable {I : Type u} [Category.{v} I] (F : I ⥤ Type w) (G : Set I)

/-- I.2.3.3, limits: the limit of `F` embeds into the product of the `F(Y)`, `Y ∈ G`, as soon as
every object of `I` receives an arrow from an object of `G`. -/
theorem limit_injective_pi (hG : ∀ X : I, ∃ Y ∈ G, Nonempty (Y ⟶ X)) {c : Cone F}
    (hc : IsLimit c) :
    Function.Injective (fun (x : c.pt) (Y : G) => c.π.app Y.1 x) := by
  intro x y h
  refine (Types.isLimitEquivSections hc).injective (Subtype.ext (funext fun X => ?_))
  obtain ⟨Y, hY, ⟨f⟩⟩ := hG X
  have hx : c.π.app X x = F.map f (c.π.app Y x) := by rw [← c.w f]; rfl
  have hy : c.π.app X y = F.map f (c.π.app Y y) := by rw [← c.w f]; rfl
  have h' : c.π.app Y x = c.π.app Y y := congrFun h ⟨Y, hY⟩
  rw [Types.isLimitEquivSections_apply, Types.isLimitEquivSections_apply, hx, hy, h']

/-- I.2.3.3, limits, existence: the limit of `F` exists as soon as `G` is small and every object
of `I` receives an arrow from an object of `G`. (SGA also asks that `I` be small.) -/
theorem hasLimit_of_small_weakly_initial [Small.{w} G]
    (hG : ∀ X : I, ∃ Y ∈ G, Nonempty (Y ⟶ X)) : HasLimit F := by
  rw [Types.hasLimit_iff_small_sections]
  refine small_of_injective (β := ∀ Y : G, F.obj Y.1) (f := fun s Y => s.1 Y.1) ?_
  intro s t h
  refine Subtype.ext (funext fun X => ?_)
  obtain ⟨Y, hY, ⟨f⟩⟩ := hG X
  have h' : s.1 Y = t.1 Y := congrFun h ⟨Y, hY⟩
  rw [← s.2 f, ← t.2 f, h']

/-- I.2.3.3, colimits: the colimit of `F` is a quotient of the sum of the `F(Y)`, `Y ∈ G`, as soon
as every object of `I` maps to an object of `G`. -/
theorem sigma_surjective_colimit (hG : ∀ X : I, ∃ Y ∈ G, Nonempty (X ⟶ Y)) {c : Cocone F}
    (hc : IsColimit c) :
    Function.Surjective (fun p : (Σ Y : G, F.obj Y.1) => c.ι.app p.1.1 p.2) := by
  intro x
  obtain ⟨X, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
  obtain ⟨Y, hY, ⟨f⟩⟩ := hG X
  refine ⟨⟨⟨Y, hY⟩, F.map f y⟩, ?_⟩
  change c.ι.app Y (F.map f y) = _
  rw [← c.w f]
  rfl

/-- I.2.3.3, colimits, existence: the colimit of `F` exists as soon as `G` is small and every
object of `I` maps to an object of `G`. (SGA also asks that `I` be small.) -/
theorem hasColimit_of_small_weakly_terminal [Small.{w} G]
    (hG : ∀ X : I, ∃ Y ∈ G, Nonempty (X ⟶ Y)) : HasColimit F := by
  rw [Types.hasColimit_iff_small_colimitType]
  refine small_of_surjective (α := Σ Y : G, F.obj Y.1)
    (f := fun p => F.ιColimitType p.1.1 p.2) ?_
  intro x
  obtain ⟨X, y, rfl⟩ := F.ιColimitType_jointly_surjective x
  obtain ⟨Y, hY, ⟨f⟩⟩ := hG X
  exact ⟨⟨⟨Y, hY⟩, F.map f y⟩, F.ιColimitType_map f y⟩

/-- I.2.3.3, limits, the bound: the limit has at most `∏_{Y ∈ G} card F(Y)` elements. Here the
index category has its objects in the universe of the sets `F(Y)`, so that cardinals can be
compared; `limit_injective_pi` is the general form. -/
theorem mk_limit_le {I : Type w} [Category.{v} I] (F : I ⥤ Type w) (G : Set I)
    (hG : ∀ X : I, ∃ Y ∈ G, Nonempty (Y ⟶ X)) {c : Cone F} (hc : IsLimit c) :
    Cardinal.mk c.pt ≤ Cardinal.prod fun Y : G => Cardinal.mk (F.obj Y.1) := by
  rw [← Cardinal.mk_pi]
  exact Cardinal.mk_le_of_injective (limit_injective_pi F G hG hc)

/-- I.2.3.3, colimits, the bound: the colimit has at most `∑_{Y ∈ G} card F(Y)` elements. The index
category has its objects in the universe of the sets `F(Y)`; `sigma_surjective_colimit` is the
general form. -/
theorem mk_colimit_le {I : Type w} [Category.{v} I] (F : I ⥤ Type w) (G : Set I)
    (hG : ∀ X : I, ∃ Y ∈ G, Nonempty (X ⟶ Y)) {c : Cocone F} (hc : IsColimit c) :
    Cardinal.mk c.pt ≤ Cardinal.sum fun Y : G => Cardinal.mk (F.obj Y.1) := by
  rw [← Cardinal.mk_sigma]
  exact Cardinal.mk_le_of_surjective (sigma_surjective_colimit F G hG hc)

end Cardinality

section Universal

variable {I : Type u} [Category.{v} I]

/-- I.2.5, 2.6: every colimit of sets that exists is universal, that is, stable under base
change. -/
theorem type_isUniversalColimit {F : I ⥤ Type w} {c : Cocone F} (hc : IsColimit c) :
    IsUniversalColimit c := by
  intro F' c' α f hα hα' hpb
  have hw (i : I) (x : F'.obj i) : c.ι.app i (α.app i x) = f (c'.ι.app i x) :=
    congrArg (fun t => t.app i x) hα
  -- a point of `F' i` is a point of `F i` and a point of `c'.pt` with the same image in `c.pt`
  have hex (i : I) (y : c'.pt) (z : F.obj i) (h : f y = c.ι.app i z) :
      ∃ x : F'.obj i, c'.ι.app i x = y ∧ α.app i x = z := by
    obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback (hpb i) y z h
    exact ⟨x, hx₁, hx₂⟩
  have huniq (i : I) (x x' : F'.obj i) (h₁ : c'.ι.app i x = c'.ι.app i x')
      (h₂ : α.app i x = α.app i x') : x = x' := Types.ext_of_isPullback (hpb i) h₁ h₂
  have hmap {i j : I} (g : i ⟶ j) (z : F.obj i) : c.ι.app j (F.map g z) = c.ι.app i z :=
    congrArg (fun t => t z) (c.w g)
  have hmap' {i j : I} (g : i ⟶ j) (z : F'.obj i) : c'.ι.app j (F'.map g z) = c'.ι.app i z :=
    congrArg (fun t => t z) (c'.w g)
  have hc' := (Types.isColimit_iff_coconeTypesIsColimit c).1 ⟨hc⟩
  -- if two points of the sum of the `F i` are related, so are two points above them
  have key (p q : Σ i, F.obj i) (h : Relation.EqvGen F.ColimitTypeRel p q) (y : c'.pt) :
      c.ι.app p.1 p.2 = c.ι.app q.1 q.2 ∧
      ∀ (x : F'.obj p.1) (x' : F'.obj q.1), α.app _ x = p.2 → α.app _ x' = q.2 →
        c'.ι.app _ x = y → c'.ι.app _ x' = y → F'.ιColimitType _ x = F'.ιColimitType _ x' := by
    induction h with
    | rel p q h =>
      obtain ⟨g, h⟩ := h
      refine ⟨by rw [h, hmap], fun x x' hx hx' hy hy' => ?_⟩
      have : F'.map g x = x' := huniq q.1 _ _ ((hmap' g x).trans (hy.trans hy'.symm)) (by
        rw [hx', h, ← hx]
        exact congrArg (fun t => t x) (α.naturality g))
      rw [← this, F'.ιColimitType_map]
    | refl p => exact ⟨rfl, fun x x' hx hx' hy hy' =>
        congrArg _ (huniq _ _ _ (hy.trans hy'.symm) (hx.trans hx'.symm))⟩
    | symm p q _ ih => exact ⟨ih.1.symm, fun x x' hx hx' hy hy' => (ih.2 x' x hx' hx hy' hy).symm⟩
    | trans p q r _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun x x' hx hx' hy hy' => ?_⟩
      obtain ⟨t, ht₁, ht₂⟩ := hex q.1 y q.2 (by
        rw [← ih₁.1, ← hx, hw, hy])
      exact (ih₁.2 x t hx ht₂ hy ht₁).trans (ih₂.2 t x' ht₂ hx' ht₁ hy')
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨⟨fun a b hab => ?_, fun y => ?_⟩⟩
  · obtain ⟨i, x, rfl⟩ := F'.ιColimitType_jointly_surjective a
    obtain ⟨j, x', rfl⟩ := F'.ιColimitType_jointly_surjective b
    have hab' : c'.ι.app i x = c'.ι.app j x' := hab
    have h : F.ιColimitType i (α.app i x) = F.ιColimitType j (α.app j x') := by
      refine hc'.bijective.injective ?_
      change c.ι.app i (α.app i x) = c.ι.app j (α.app j x')
      rw [hw, hw, hab']
    exact (key _ _ ((F.ιColimitType_eq_iff _ _).1 h) _).2 x x' rfl rfl rfl hab'.symm
  · obtain ⟨i, z, hz⟩ := Types.jointly_surjective_of_isColimit hc (f y)
    obtain ⟨x, hx, -⟩ := hex i y z hz.symm
    exact ⟨F'.ιColimitType i x, hx⟩

variable {C : Type u'} [Category.{v'} C]

/-- A cocone in a category of functors is a universal colimit as soon as it is so at every
object. -/
theorem isUniversalColimit_of_evaluation {D : Type*} [Category* D] {F : I ⥤ C ⥤ D}
    [HasPullbacks D] (c : Cocone F)
    (hc : ∀ x : C, IsUniversalColimit (((evaluation C D).obj x).mapCocone c)) :
    IsUniversalColimit c := by
  intro F' c' α f e hα hpb
  exact ⟨evaluationJointlyReflectsColimits _ fun x =>
    (hc x (((evaluation C D).obj x).mapCocone c') (Functor.whiskerRight α _)
      (((evaluation C D).obj x).map f)
      (by
        ext y : 2
        exact congrArg (fun t => t.app x) (NatTrans.congr_app e y))
      (hα.whiskerRight _) fun j => (hpb j).map ((evaluation C D).obj x)).some⟩

/-- I.3.3: every colimit of presheaves of sets (computed object by object) is universal. For small
`I` every colimit of presheaves is of this kind. -/
theorem presheaf_isUniversalColimit [HasColimitsOfShape I (Type w)] {F : I ⥤ Cᵒᵖ ⥤ Type w}
    {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit_of_evaluation c fun x =>
    type_isUniversalColimit (isColimitOfPreserves ((evaluation Cᵒᵖ (Type w)).obj x) hc)

end Universal

section Presheaves

variable {C : Type u'} [Category.{v'} C]

/-- I.3.3: a morphism of presheaves that is a monomorphism and an epimorphism is an isomorphism. -/
theorem presheaf_balanced : Balanced (Cᵒᵖ ⥤ Type w) :=
  inferInstance

/-- I.3.3: a morphism of presheaves is an epimorphism followed by a monomorphism. -/
theorem exists_epi_mono_factorization {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) :
    ∃ (R : Cᵒᵖ ⥤ Type w) (p : P ⟶ R) (i : R ⟶ Q), Epi p ∧ Mono i ∧ p ≫ i = f :=
  ⟨_, Subfunctor.toRange f, (Subfunctor.range f).ι, inferInstance, inferInstance, rfl⟩

/-- I.3.3: the factorization into an epimorphism and a monomorphism is unique up to a unique
isomorphism. -/
theorem existsUnique_iso_of_factorization {P Q R R' : Cᵒᵖ ⥤ Type w} (p : P ⟶ R) (i : R ⟶ Q)
    (p' : P ⟶ R') (i' : R' ⟶ Q) [Epi p] [Mono i] [Epi p'] [Mono i'] (h : p ≫ i = p' ≫ i') :
    ∃! e : R ≅ R', p ≫ e.hom = p' ∧ e.hom ≫ i' = i := by
  have : StrongMono i := strongMono_of_mono i
  have : StrongMono i' := strongMono_of_mono i'
  have sq : CommSq p' p i' i := ⟨h.symm⟩
  have sq' : CommSq p p' i i' := ⟨h⟩
  let a : R ⟶ R' := sq.lift
  let b : R' ⟶ R := sq'.lift
  have ha : p ≫ a = p' := CommSq.fac_left _
  have ha' : a ≫ i' = i := CommSq.fac_right _
  have hb : p' ≫ b = p := CommSq.fac_left _
  refine ⟨⟨a, b, ?_, ?_⟩, ⟨ha, ha'⟩, fun e he => ?_⟩
  · rw [← cancel_epi p, reassoc_of% ha, hb, Category.comp_id]
  · rw [← cancel_epi p', reassoc_of% hb, ha, Category.comp_id]
  · ext1
    rw [← cancel_epi p, he.1, ha]

/-- I.3.3: filtered colimits of presheaves commute with finite limits. -/
theorem presheaf_hasExactColimitsOfShape (K : Type w) [SmallCategory K] [IsFiltered K] :
    HasExactColimitsOfShape K (Cᵒᵖ ⥤ Type w) :=
  have : HasExactColimitsOfShape K (Type w) :=
    ⟨filtered_colim_preservesFiniteLimits_of_types.{w, w, w}⟩
  inferInstance

/-- I.3.3: the functor `C → Ĉ` commutes with the limits that exist. -/
theorem yoneda_preservesLimits : PreservesLimitsOfSize.{w, w'} (yoneda : C ⥤ Cᵒᵖ ⥤ Type v') :=
  inferInstance

/-- An object of `C/F`, as a morphism of presheaves. -/
abbrev overHom {F : Cᵒᵖ ⥤ Type v'} (X : CostructuredArrow yoneda F) : yoneda.obj X.left ⟶ F :=
  X.hom

/-- I.3.5: `Hom(F, H)` is the limit of the `H(X)`, over the pairs of an object `X` and a morphism
`u : X → F`. A family of elements `s(X, u) ∈ H(X)` in the limit is a compatible family
(`Functor.sections`); a morphism `φ` corresponds to the family of the `φ ∘ u`. -/
def homEquivSections (F H : Cᵒᵖ ⥤ Type v') :
    (F ⟶ H) ≃ ((CostructuredArrow.proj yoneda F).op ⋙ H).sections where
  toFun φ := ⟨fun X => (yonedaEquiv (overHom X.unop ≫ φ) : H.obj (op X.unop.left)), by
    intro X Y f
    have h : yoneda.map f.unop.left ≫ overHom X.unop = overHom Y.unop :=
      CostructuredArrow.w f.unop
    change H.map f.unop.left.op (yonedaEquiv (overHom X.unop ≫ φ)) = yonedaEquiv _
    rw [yonedaEquiv_naturality, ← Category.assoc, h]⟩
  invFun s :=
    { app := fun X => ↾fun x => s.1 (op (CostructuredArrow.mk (yonedaEquiv.symm x)))
      naturality := by
        intro X Y f
        ext x
        have h : yoneda.map f.unop ≫ yonedaEquiv.symm x = yonedaEquiv.symm (F.map f x) := by
          rw [yonedaEquiv_symm_map]
        exact (s.2 (CostructuredArrow.homMk f.unop h : CostructuredArrow.mk
          (yonedaEquiv.symm (F.map f x)) ⟶ CostructuredArrow.mk (yonedaEquiv.symm x)).op).symm }
  left_inv φ := by
    ext X x
    change yonedaEquiv (yonedaEquiv.symm x ≫ φ) = _
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  right_inv s := by
    refine Subtype.ext (funext fun X => ?_)
    change yonedaEquiv (overHom X.unop ≫ _) = _
    rw [yonedaEquiv_comp]
    change s.1 (op (CostructuredArrow.mk (yonedaEquiv.symm (yonedaEquiv (overHom X.unop))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- I.3.6: for universes `𝒰 ⊂ 𝒱`, the inclusion of the presheaves of `𝒰`-sets in the presheaves of
`𝒱`-sets commutes with limits and colimits. -/
theorem whiskeringRight_uliftFunctor_preserves :
    PreservesLimitsOfSize.{w, w} ((Functor.whiskeringRight Cᵒᵖ (Type w) (Type (max w w'))).obj
        uliftFunctor.{w'}) ∧
      PreservesColimitsOfSize.{w, w} ((Functor.whiskeringRight Cᵒᵖ (Type w) (Type (max w w'))).obj
        uliftFunctor.{w'}) :=
  ⟨⟨fun {_} _ => inferInstance⟩, ⟨fun {_} _ => inferInstance⟩⟩

/-- I.3.6: for universes `𝒰 ⊂ 𝒱`, a presheaf of `𝒰`-sets has the same subobjects among the
presheaves of `𝒱`-sets. -/
def subfunctorULift (F : Cᵒᵖ ⥤ Type w) :
    Subfunctor F ≃o Subfunctor (F ⋙ uliftFunctor.{w'}) where
  toFun G := { obj := fun X => {x | x.down ∈ G.obj X}, map := fun f _ hx => G.map f hx }
  invFun G := { obj := fun X => {x | ULift.up x ∈ G.obj X}, map := fun f _ hx => G.map f hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h X x hx => h X (a := ULift.up x) hx, fun h X _ hx => h X hx⟩

/-- I.3.6: the bijection on subobjects. -/
noncomputable def subobjectULift (F : Cᵒᵖ ⥤ Type w) :
    Subobject F ≃o Subobject (F ⋙ uliftFunctor.{w'}) :=
  (Subfunctor.orderIsoSubobject F).symm.trans
    ((subfunctorULift F).trans (Subfunctor.orderIsoSubobject _))

end Presheaves

end SGA.SGA4.ExposeI
