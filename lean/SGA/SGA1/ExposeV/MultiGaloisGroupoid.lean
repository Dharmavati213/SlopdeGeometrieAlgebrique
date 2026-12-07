/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FundamentalGroupCovering
import SGA.SGA1.ExposeV.GaloisCategories
import SGA.SGA1.ExposeV.MultiGaloisLocallyConnected
import SGA.SGA1.ExposeV.QuotientHasQuotients

/-!
# SGA 1, Exposé V, §9: étale coverings as functors on a groupoid of geometric points

V.9 says that V.5.8 and V.5.10 generalize to a scheme `S` with several connected components. Let
`(a_t)` be a family of geometric points of `S`, with at least one in each component. Then the étale
coverings of `S` are the functors `ξ` from the groupoid of the `a_t` to finite sets such that the
group of each `a_t` acts continuously on `ξ(t)`. The arrows from `t` to `t'` in this groupoid are
the morphisms `F_t → F_{t'}` of fibre functors; there are none if `a_t` and `a_{t'}` lie in
different components.

* `MultiGaloisData`: the general situation, a category which is a product of Galois categories, with
  a family of fibre functors.
* `MultiGaloisData.isEquivalence_toLocalSystems`: V.9 in this situation.
* `FEt.isEquivalence_toLocalSystems`: V.9 for a scheme whose connected components are open, for
  instance a locally noetherian scheme.
-/

universe u v₁ u₁ w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor PreGaloisCategory
  AlgebraicGeometry

namespace SGA.SGA1.ExposeV

open scoped FintypeCatDiscrete

section General

variable {C : Type u₁} [Category.{v₁} C] {E : Type*} (F : E → C ⥤ FintypeCat.{w})

/-- The groupoid of a family of functors `F_t`, with `Hom(t, t') = Hom(F_t, F_{t'})`. -/
abbrev FunctorGroupoid : Type _ := InducedCategory (C ⥤ FintypeCat.{w}) F

/-- The functor `X ↦ (t ↦ F_t(X))`. -/
def groupoidEvaluation : C ⥤ (FunctorGroupoid F ⥤ FintypeCat.{w}) :=
  evaluation C FintypeCat.{w} ⋙ (whiskeringLeft _ _ FintypeCat.{w}).obj (inducedFunctor F)

@[simp]
lemma groupoidEvaluation_obj_obj (X : C) (t : E) :
    ((groupoidEvaluation F).obj X).obj t = (F t).obj X := rfl

@[simp]
lemma groupoidEvaluation_obj_map (X : C) {t t' : FunctorGroupoid F} (α : t ⟶ t') :
    ((groupoidEvaluation F).obj X).map α = α.hom.app X := rfl

@[simp]
lemma groupoidEvaluation_map_app {X Y : C} (f : X ⟶ Y) (t : E) :
    ((groupoidEvaluation F).map f).app t = (F t).map f := rfl

/-- The finite set `ξ(t)` with the action of `Aut(F_t)`. -/
def groupoidEvaluationAction (ξ : FunctorGroupoid F ⥤ FintypeCat.{w}) (t : E) :
    Action FintypeCat.{w} (Aut (F t)) where
  V := ξ.obj t
  ρ :=
    { toFun σ := ξ.map (InducedCategory.homMk σ.hom)
      map_one' := by
        change ξ.map (InducedCategory.homMk (𝟙 (F t))) = 𝟙 _
        rw [← ξ.map_id]
        rfl
      map_mul' σ τ := by
        change ξ.map (InducedCategory.homMk (τ.hom ≫ σ.hom)) =
          ξ.map (InducedCategory.homMk τ.hom) ≫ ξ.map (InducedCategory.homMk σ.hom)
        rw [← ξ.map_comp]
        rfl }

/-- V.9: the group `Aut(F_t)` acts continuously on `ξ(t)`, for every `t`. -/
def IsContinuousOnGroupoid (ξ : FunctorGroupoid F ⥤ FintypeCat.{w}) : Prop :=
  ∀ t, (groupoidEvaluationAction F ξ t).IsContinuous

end General

/-- V.9, the general situation: a category `C` with functors `R i` to Galois categories `D i`, such
that `C` is the product of the `D i`; and a family of functors `F t` from `C` to finite sets, each
of which comes from a fibre functor of `D i`, for `i = idx t`. The functor `L i` is the inclusion of
`D i` in `C` ("extension by the empty covering"). -/
structure MultiGaloisData (C : Type u₁) [Category.{v₁} C] (E : Type*) (ι : Type*) where
  /-- The factors. -/
  D : ι → Type u₁
  [category : ∀ i, Category.{v₁} (D i)]
  [galois : ∀ i, GaloisCategory (D i)]
  /-- The projections to the factors. -/
  R : ∀ i, C ⥤ D i
  faithful : ∀ {X Y : C} (f g : X ⟶ Y), (∀ i, (R i).map f = (R i).map g) → f = g
  full : ∀ {X Y : C} (f : ∀ i, (R i).obj X ⟶ (R i).obj Y), ∃ g : X ⟶ Y, ∀ i, (R i).map g = f i
  essSurj : ∀ Z : ∀ i, D i, ∃ X : C, ∀ i, Nonempty ((R i).obj X ≅ Z i)
  /-- The inclusions of the factors. -/
  L : ∀ i, D i ⥤ C
  /-- The inclusions are left adjoint to the projections. -/
  adj : ∀ i, L i ⊣ R i
  isIso_unit : ∀ i, IsIso (adj i).unit
  /-- The functors to finite sets. -/
  F : E → C ⥤ FintypeCat.{w}
  /-- The index of the factor of `F t`. -/
  idx : E → ι
  surjective_idx : Function.Surjective idx
  /-- The fibre functor on the factor. -/
  Φ : ∀ i, {t // idx t = i} → FiberFunctors.{u₁, v₁, w} (D i)
  /-- `F t` comes from the fibre functor on the factor. -/
  e : ∀ i (t : {t // idx t = i}), R i ⋙ (Φ i t).obj ≅ F t.1
  isEmpty_hom : ∀ t t', idx t ≠ idx t' → IsEmpty (F t ⟶ F t')

namespace MultiGaloisData

attribute [instance] category galois

variable {C : Type u₁} [Category.{v₁} C] {E : Type*} {ι : Type*}
  (M : MultiGaloisData.{v₁, u₁, w} C E ι)

/-- The groupoid of the fibre functors of one factor maps to the whole groupoid. -/
def ρ (i : ι) : InducedCategory _ (M.Φ i) ⥤ FunctorGroupoid M.F where
  obj t := t.1
  map {t t'} α := InducedCategory.homMk
    ((M.e i t).inv ≫ whiskerLeft (M.R i) α.hom.hom ≫ (M.e i t').hom)
  map_id t := by
    apply InducedCategory.hom_ext
    change (M.e i t).inv ≫ whiskerLeft (M.R i) (𝟙 (M.Φ i t).obj) ≫ (M.e i t).hom = 𝟙 _
    rw [whiskerLeft_id', Category.id_comp, Iso.inv_hom_id]
  map_comp {t t' t''} α β := by
    apply InducedCategory.hom_ext
    change (M.e i t).inv ≫ whiskerLeft (M.R i) (α.hom.hom ≫ β.hom.hom) ≫ (M.e i t'').hom =
      ((M.e i t).inv ≫ whiskerLeft (M.R i) α.hom.hom ≫ (M.e i t').hom) ≫
        (M.e i t').inv ≫ whiskerLeft (M.R i) β.hom.hom ≫ (M.e i t'').hom
    rw [whiskerLeft_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma ρ_map_hom (i : ι) {t t' : InducedCategory _ (M.Φ i)} (α : t ⟶ t') :
    ((M.ρ i).map α).hom =
      (M.e i t).inv ≫ whiskerLeft (M.R i) α.hom.hom ≫ (M.e i t').hom := rfl

/-- On one factor, the values `F_t(X)` are the values of the fibre functors at `R_i(X)`. -/
def κ (i : ι) (X : C) : M.ρ i ⋙ (groupoidEvaluation M.F).obj X ≅
    (familyEvaluation (M.Φ i)).obj ((M.R i).obj X) :=
  NatIso.ofComponents (fun t ↦ ((M.e i t).app X).symm) fun {t t'} α ↦ by
    change ((M.e i t).inv.app X ≫ α.hom.hom.app ((M.R i).obj X) ≫ (M.e i t').hom.app X) ≫
      (M.e i t').inv.app X = (M.e i t).inv.app X ≫ α.hom.hom.app ((M.R i).obj X)
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app]
    exact congrArg _ (Category.comp_id _)

lemma exists_idx (i : ι) : Nonempty {t // M.idx t = i} := by
  obtain ⟨t, ht⟩ := M.surjective_idx i
  exact ⟨⟨t, ht⟩⟩

/-- `R_i` is fully faithful on natural transformations: every `F_t → F_{t'}` comes from a morphism
of fibre functors on the factor. -/
lemma exists_ρ_map_eq (i : ι) (t t' : InducedCategory _ (M.Φ i))
    (α : (M.ρ i).obj t ⟶ (M.ρ i).obj t') : ∃ β : t ⟶ t', (M.ρ i).map β = α := by
  have := M.isIso_unit i
  let G := (M.Φ i t).obj
  let G' := (M.Φ i t').obj
  let α₀ : M.F t.1 ⟶ M.F t'.1 := α.hom
  let α' : M.R i ⋙ G ⟶ M.R i ⋙ G' := (M.e i t).hom ≫ α₀ ≫ (M.e i t').inv
  let η := asIso (M.adj i).unit
  let β : G ⟶ G' :=
    { app := fun Y ↦ G.map (η.hom.app Y) ≫ α'.app ((M.L i).obj Y) ≫ G'.map (η.inv.app Y)
      naturality := fun Y Y' f ↦ by
        have h₁ : f ≫ η.hom.app Y' = η.hom.app Y ≫ (M.R i).map ((M.L i).map f) :=
          η.hom.naturality f
        have h₂ : (M.R i).map ((M.L i).map f) ≫ η.inv.app Y' = η.inv.app Y ≫ f :=
          η.inv.naturality f
        have h₃ : G.map ((M.R i).map ((M.L i).map f)) ≫ α'.app ((M.L i).obj Y') =
            α'.app ((M.L i).obj Y) ≫ G'.map ((M.R i).map ((M.L i).map f)) :=
          α'.naturality ((M.L i).map f)
        rw [← Category.assoc, ← G.map_comp, h₁, G.map_comp, Category.assoc, reassoc_of% h₃,
          ← G'.map_comp, h₂, G'.map_comp]
        simp only [Category.assoc] }
  have hβ : whiskerLeft (M.R i) β = α' := by
    ext X : 2
    change G.map (η.hom.app ((M.R i).obj X)) ≫ α'.app ((M.L i).obj ((M.R i).obj X)) ≫
      G'.map (η.inv.app ((M.R i).obj X)) = α'.app X
    have htri : η.hom.app ((M.R i).obj X) ≫ (M.R i).map ((M.adj i).counit.app X) = 𝟙 _ :=
      (M.adj i).right_triangle_components X
    have hinv : η.inv.app ((M.R i).obj X) = (M.R i).map ((M.adj i).counit.app X) := by
      rw [← Category.comp_id (η.inv.app _), ← htri, Iso.inv_hom_id_app_assoc]
    have hnat : G.map ((M.R i).map ((M.adj i).counit.app X)) ≫ α'.app X =
        α'.app ((M.L i).obj ((M.R i).obj X)) ≫ G'.map ((M.R i).map ((M.adj i).counit.app X)) :=
      α'.naturality ((M.adj i).counit.app X)
    rw [hinv, ← hnat, ← Category.assoc, ← G.map_comp, htri, G.map_id]
    exact Category.id_comp _
  refine ⟨InducedCategory.homMk (ObjectProperty.homMk β), InducedCategory.hom_ext ?_⟩
  rw [ρ_map_hom]
  change (M.e i t).inv ≫ whiskerLeft (M.R i) β ≫ (M.e i t').hom = α₀
  rw [hβ]
  simp only [α', Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- V.9: the functor `X ↦ (t ↦ F_t(X))` is faithful. -/
lemma faithful_groupoidEvaluation : (groupoidEvaluation M.F).Faithful where
  map_injective {X Y} f g h := by
    refine M.faithful f g fun i ↦ ?_
    obtain ⟨t⟩ := M.exists_idx i
    apply (M.Φ i t).obj.map_injective
    have ht : (M.F t.1).map f = (M.F t.1).map g := congrArg (fun k ↦ k.app t.1) h
    have hn (k : X ⟶ Y) : (M.Φ i t).obj.map ((M.R i).map k) =
        (M.e i t).hom.app X ≫ (M.F t.1).map k ≫ (M.e i t).inv.app Y := by
      have := (M.e i t).hom.naturality k
      rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [hn, hn, ht]

/-- V.9: the functor `X ↦ (t ↦ F_t(X))` is full. -/
lemma full_groupoidEvaluation : (groupoidEvaluation M.F).Full where
  map_surjective {X Y} η := by
    have key (i : ι) : ∃ f : (M.R i).obj X ⟶ (M.R i).obj Y,
        (familyEvaluation (M.Φ i)).map f =
          (M.κ i X).inv ≫ whiskerLeft (M.ρ i) η ≫ (M.κ i Y).hom := by
      have := M.exists_idx i
      exact (familyEvaluation (M.Φ i)).map_surjective _
    choose f hf using key
    obtain ⟨g, hg⟩ := M.full f
    refine ⟨g, NatTrans.ext (funext fun t ↦ ?_)⟩
    let t' : {s // M.idx s = M.idx t} := ⟨t, rfl⟩
    have h := congrArg (fun k ↦ k.app t') (hf (M.idx t))
    let η' : (M.F t).obj X ⟶ (M.F t).obj Y := η.app t
    change (M.Φ _ t').obj.map (f (M.idx t)) =
      (M.e _ t').hom.app X ≫ η' ≫ (M.e _ t').inv.app Y at h
    change (M.F t).map g = η'
    have hn := (M.e _ t').hom.naturality g
    change (M.Φ _ t').obj.map ((M.R _).map g) ≫ (M.e _ t').hom.app Y =
      (M.e _ t').hom.app X ≫ (M.F t).map g at hn
    rw [hg, h] at hn
    refine (cancel_epi ((M.e _ t').hom.app X)).1 (hn.symm.trans ?_)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id _)

/-- The action of the group of a fibre functor on `ξ(t)` is the restriction of the action of
`Aut(F_t)`. -/
lemma isOpen_stabilizer_iff (ξ : FunctorGroupoid M.F ⥤ FintypeCat.{w}) (i : ι)
    (t : {t // M.idx t = i}) (x : ξ.obj t.1)
    (h : IsOpen (MulAction.stabilizer (Aut (M.F t.1))
      (show (groupoidEvaluationAction M.F ξ t.1).V from x) : Set (Aut (M.F t.1)))) :
    IsOpen (MulAction.stabilizer (Aut (M.Φ i t).obj)
      (show (familyActionObj (M.Φ i) (M.ρ i ⋙ ξ) t).V from x) : Set (Aut (M.Φ i t).obj)) :=
  h.preimage (continuous_autMap (M.R i) (M.e i t))

/-- V.9: if `Aut(F_t)` acts continuously on `ξ(t)` for every `t`, then `ξ` is continuous on every
factor. -/
lemma isContinuousFamilyLocalSystem_of (ξ : FunctorGroupoid M.F ⥤ FintypeCat.{w})
    (hξ : IsContinuousOnGroupoid M.F ξ) (i : ι) :
    IsContinuousFamilyLocalSystem (M.D i) (M.Φ i) (M.ρ i ⋙ ξ) := by
  intro t
  rw [isContinuous_iff_isOpen_stabilizer]
  intro x
  exact M.isOpen_stabilizer_iff ξ i t x ((isContinuous_iff_isOpen_stabilizer _).1 (hξ t.1) x)

/-- V.9: the functors `t ↦ F_t(X)` are continuous. -/
lemma isContinuousOnGroupoid_groupoidEvaluation (X : C) :
    IsContinuousOnGroupoid M.F ((groupoidEvaluation M.F).obj X) := by
  intro t
  rw [isContinuous_iff_isOpen_stabilizer]
  intro x
  exact stabilizer_isOpen (Aut (M.F t)) (show (M.F t).obj X from x)

/-- V.9: every continuous functor `ξ` on the groupoid is of the form `t ↦ F_t(X)`. -/
lemma exists_iso_of_isContinuous (ξ : FunctorGroupoid M.F ⥤ FintypeCat.{w})
    (hξ : IsContinuousOnGroupoid M.F ξ) :
    ∃ X : C, Nonempty ((groupoidEvaluation M.F).obj X ≅ ξ) := by
  have key (i : ι) : ∃ Z : M.D i,
      Nonempty ((familyEvaluation (M.Φ i)).obj Z ≅ M.ρ i ⋙ ξ) := by
    have := M.exists_idx i
    exact (mem_essImage_familyEvaluation_iff (M.Φ i) _).2
      (M.isContinuousFamilyLocalSystem_of ξ hξ i)
  choose Z hZ using key
  obtain ⟨X, hX⟩ := M.essSurj Z
  -- the isomorphism on each factor
  let a (i : ι) : M.ρ i ⋙ (groupoidEvaluation M.F).obj X ≅ M.ρ i ⋙ ξ :=
    M.κ i X ≪≫ (familyEvaluation (M.Φ i)).mapIso (hX i).some ≪≫ (hZ i).some
  refine ⟨X, ⟨NatIso.ofComponents
    (fun t ↦ (a (M.idx t)).app (⟨t, rfl⟩ : {s // M.idx s = M.idx t})) fun {t t'} α ↦ ?_⟩⟩
  by_cases h : M.idx t = M.idx t'
  · -- both points are in the same factor
    obtain ⟨i, hi⟩ : ∃ i, M.idx t' = i := ⟨_, rfl⟩
    have hmem (s : E) (hs : M.idx s = i) :
        (a (M.idx s)).hom.app (⟨s, rfl⟩ : {s' // M.idx s' = M.idx s}) =
          (a i).hom.app (⟨s, hs⟩ : {s' // M.idx s' = i}) := by
      subst hs
      rfl
    change ((groupoidEvaluation M.F).obj X).map α ≫ (a (M.idx t')).hom.app ⟨t', rfl⟩ =
      (a (M.idx t)).hom.app ⟨t, rfl⟩ ≫ ξ.map α
    rw [hmem t (h.trans hi), hmem t' hi]
    obtain ⟨β, hβ⟩ := M.exists_ρ_map_eq i ⟨t, h.trans hi⟩ ⟨t', hi⟩ α
    have hn := (a i).hom.naturality β
    rw [Functor.comp_map, Functor.comp_map, hβ] at hn
    exact hn
  · exact ((M.isEmpty_hom t t' h).false α.hom).elim

/-- V.9: the functor from `C` to the continuous functors on the groupoid. -/
def toLocalSystems : C ⥤ ObjectProperty.FullSubcategory (IsContinuousOnGroupoid M.F) :=
  ObjectProperty.lift _ (groupoidEvaluation M.F) M.isContinuousOnGroupoid_groupoidEvaluation

/-- **V.9**: if `C` is a product of Galois categories, with a family of fibre functors which meets
every factor, then `C` is equivalent to the category of continuous functors from the groupoid of the
family to finite sets. -/
theorem isEquivalence_toLocalSystems : M.toLocalSystems.IsEquivalence := by
  have := M.faithful_groupoidEvaluation
  have := M.full_groupoidEvaluation
  have : M.toLocalSystems.EssSurj := ⟨fun ξ ↦ by
    obtain ⟨X, ⟨i⟩⟩ := M.exists_iso_of_isContinuous ξ.obj ξ.property
    exact ⟨X, ⟨ObjectProperty.isoMk _ i⟩⟩⟩
  have : M.toLocalSystems.Faithful := inferInstanceAs (ObjectProperty.lift _ _ _).Faithful
  have : M.toLocalSystems.Full := inferInstanceAs (ObjectProperty.lift _ _ _).Full
  exact { }

end MultiGaloisData

section Scheme

variable (S : Scheme.{u}) [LocallyConnectedSpace S]

/-- The inclusion of a connected component is finite and étale, if the components are open. -/
lemma finiteEtaleHom_componentOpens_ι (c : ConnectedComponents S) :
    finiteEtaleHom (componentOpens S c).ι := by
  have hcl : IsClosed (componentOpens S c : Set S) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [coe_componentOpens_mk]
    exact isClosed_connectedComponent
  have : IsClosedImmersion (componentOpens S c).ι :=
    .of_isPreimmersion _ (by rwa [Scheme.Opens.range_ι])
  exact ⟨inferInstance, inferInstance⟩

variable {E : Type*} (Ω : E → Type u) [∀ t, Field (Ω t)]
  (a : ∀ t, Spec (.of (Ω t)) ⟶ S)

/-- The point of `S` under a geometric point. -/
noncomputable def pointUnder (t : E) : S :=
  a t (show Spec (.of (Ω t)) from IsLocalRing.closedPoint (Ω t))

/-- The connected component of a geometric point. -/
noncomputable def componentOf (t : E) : ConnectedComponents S :=
  ConnectedComponents.mk (pointUnder S Ω a t)

lemma range_subset_componentOpens (t : E) (c : ConnectedComponents S)
    (h : componentOf S Ω a t = c) :
    Set.range (a t) ⊆ Set.range (componentOpens S c).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  obtain rfl : z = IsLocalRing.closedPoint (Ω t) := Subsingleton.elim _ _
  exact (mem_componentOpens_iff S c _).2 h

/-- A geometric point of `S`, as a geometric point of its connected component. -/
noncomputable def pointInComponent (t : E) (c : ConnectedComponents S)
    (h : componentOf S Ω a t = c) :
    Spec (.of (Ω t)) ⟶ componentOpens S c :=
  IsOpenImmersion.lift (componentOpens S c).ι (a t) (range_subset_componentOpens S Ω a t c h)

lemma pointInComponent_ι (t : E) (c : ConnectedComponents S) (h : componentOf S Ω a t = c) :
    pointInComponent S Ω a t c h ≫ (componentOpens S c).ι = a t :=
  IsOpenImmersion.lift_fac _ _ _

/-- The fibre functor at `a_t` of the coverings of `S` is the one of its component. -/
noncomputable def componentFiberIso (t : E) (c : ConnectedComponents S)
    (h : componentOf S Ω a t = c) :
    FEt.pullback (componentOpens S c).ι ⋙ FEt.fiber (Ω t) (pointInComponent S Ω a t c h) ≅
      FEt.fiber (Ω t) (a t) :=
  FEt.pullbackFiberIso (Ω t) (componentOpens S c).ι (pointInComponent S Ω a t c h) ≪≫
    FEt.fiberCongr (Ω t) (pointInComponent_ι S Ω a t c h)

omit [LocallyConnectedSpace S] in
/-- A covering with a point over `a_t` contains the point under `a_t` in its image. -/
lemma pointUnder_mem_range (t : E) (X : FEt S) (f : X.left ⟶ S) (hf : X.hom = f)
    (y : (FEt.fiber (Ω t) (a t)).obj X) : pointUnder S Ω a t ∈ Set.range f := by
  obtain ⟨q, hq⟩ : ∃ q : Spec (.of (Ω t)) ⟶ X.left, q ≫ f = a t :=
    ⟨FEt.fiberPoint (Ω t) y, by rw [← hf]; exact FEt.fiberPoint_comp (Ω t) y⟩
  rw [pointUnder, ← hq]
  exact ⟨_, (Scheme.Hom.comp_apply q f _).symm⟩

omit [LocallyConnectedSpace S] in
/-- A geometric point of a covering over `a_t` gives an element of its fibre. -/
lemma nonempty_fiber_of_comp_eq (t : E) (X : FEt S) (z : Spec (.of (Ω t)) ⟶ X.left)
    (hz : z ≫ X.hom = a t) : Nonempty ((FEt.fiber (Ω t) (a t)).obj X) :=
  ⟨((FEt.fiberInclIso (Ω t) (a t)).app X).toEquiv.symm (Over.homMk z hz)⟩

/-- The component of `a_t`, as a covering of `S`, has a point over `a_t`. -/
lemma exists_covering_of_component (t : E) (c : ConnectedComponents S)
    (hc : componentOf S Ω a t = c) : ∃ (X : FEt S) (f : X.left ⟶ S), X.hom = f ∧
      Set.range f ⊆ componentOpens S c ∧ Nonempty ((FEt.fiber (Ω t) (a t)).obj X) := by
  obtain ⟨Z, j, hj, hr, z, hz⟩ : ∃ (Z : Scheme.{u}) (j : Z ⟶ S), finiteEtaleHom j ∧
      Set.range j ⊆ componentOpens S c ∧ ∃ z : Spec (.of (Ω t)) ⟶ Z, z ≫ j = a t :=
    ⟨_, (componentOpens S c).ι, finiteEtaleHom_componentOpens_ι S c, (Scheme.Opens.range_ι _).le,
      pointInComponent S Ω a t c hc, pointInComponent_ι S Ω a t c hc⟩
  exact ⟨MorphismProperty.Over.mk ⊤ j hj, j, rfl, hr, nonempty_fiber_of_comp_eq S Ω a t _ z hz⟩

/-- V.9: there are no morphisms between the fibre functors at points of different components. -/
lemma isEmpty_fiber_hom (t t' : E) (h : componentOf S Ω a t ≠ componentOf S Ω a t') :
    IsEmpty (FEt.fiber (Ω t) (a t) ⟶ FEt.fiber (Ω t') (a t')) := by
  obtain ⟨X, f, hf, hrange, ⟨x⟩⟩ :=
    exists_covering_of_component S Ω a t (componentOf S Ω a t) rfl
  refine ⟨fun α ↦ h ?_⟩
  have hmem := hrange (pointUnder_mem_range S Ω a t' X f hf ((α.app X).hom x))
  exact ((mem_componentOpens_iff S _ _).1 hmem).symm

omit [LocallyConnectedSpace S] in
/-- Composing with a finite étale monomorphism `j` and restricting back changes nothing. -/
lemma isIso_mapPullbackAdj_unit {T : Scheme.{u}} (j : T ⟶ S) (hj : finiteEtaleHom j) [Mono j] :
    IsIso (MorphismProperty.Over.mapPullbackAdj finiteEtaleHom ⊤ j hj trivial).unit := by
  have happ (A : FEt T) :
      IsIso ((MorphismProperty.Over.mapPullbackAdj finiteEtaleHom ⊤ j hj trivial).unit.app A) := by
    let a : A.left ⟶ T := A.hom
    let l : A.left ⟶ pullback (a ≫ j) j := pullback.lift (𝟙 _) a (by simp)
    have h₁ : l ≫ pullback.fst (a ≫ j) j = 𝟙 _ := pullback.lift_fst _ _ _
    have h₂ : pullback.fst (a ≫ j) j ≫ l = 𝟙 _ := by
      rw [← cancel_mono (pullback.fst (a ≫ j) j), Category.assoc, h₁, Category.id_comp,
        Category.comp_id]
    have h₃ : l ≫ pullback.snd (a ≫ j) j = a := pullback.lift_snd _ _ _
    let e : A ≅ (FEt.pullback j).obj ((FEt.postcomp j hj).obj A) :=
      MorphismProperty.Over.isoMk ⟨l, pullback.fst (a ≫ j) j, h₁, h₂⟩ h₃
    have he : (MorphismProperty.Over.mapPullbackAdj finiteEtaleHom ⊤ j hj trivial).unit.app A =
        e.hom := rfl
    rw [he]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- V.9 for a scheme `S` whose connected components are open, with a family of geometric points that
meets every component. -/
noncomputable def FEt.multiGaloisData [∀ t, IsSepClosed (Ω t)]
    (ha : Function.Surjective (componentOf S Ω a)) :
    MultiGaloisData.{u, u + 1, u} (FEt S) E (ConnectedComponents S) where
  D c := FEt (componentOpens S c)
  R c := FEt.pullback (componentOpens S c).ι
  faithful f g h := by
    have := FEt.restrictFamily_faithful (iSup_componentOpens S)
    exact (FEt.restrictFamily (componentOpens S)).map_injective (funext h)
  full f := by
    have := FEt.restrictFamily_full (iSup_componentOpens S) (pairwise_disjoint_componentOpens S)
    obtain ⟨g, hg⟩ := (FEt.restrictFamily (componentOpens S)).map_surjective f
    exact ⟨g, fun c ↦ congrFun hg c⟩
  essSurj Z := by
    have := FEt.restrictFamily_essSurj_of_pairwise_disjoint (iSup_componentOpens S)
      (pairwise_disjoint_componentOpens S)
    obtain ⟨X, ⟨i⟩⟩ := this.mem_essImage Z
    exact ⟨X, fun c ↦ ⟨Pi.isoApp i c⟩⟩
  L c := FEt.postcomp (componentOpens S c).ι (finiteEtaleHom_componentOpens_ι S c)
  adj c := MorphismProperty.Over.mapPullbackAdj finiteEtaleHom ⊤ (componentOpens S c).ι
    (finiteEtaleHom_componentOpens_ι S c) trivial
  isIso_unit c := isIso_mapPullbackAdj_unit S _ _
  F t := FEt.fiber (Ω t) (a t)
  idx := componentOf S Ω a
  surjective_idx := ha
  Φ c t := ⟨FEt.fiber (Ω t.1) (pointInComponent S Ω a t.1 c t.2), inferInstance⟩
  e c t := componentFiberIso S Ω a t.1 c t.2
  isEmpty_hom t t' h := isEmpty_fiber_hom S Ω a t t' h

/-- **V.9** for a scheme `S` whose connected components are open, for instance a locally noetherian
scheme (`locallyConnectedSpace_of_isLocallyNoetherian`). Let `(a_t)` be a family of geometric points
of `S` with at least one in each connected component. Then the étale coverings of `S` are equivalent
to the functors `ξ` from the groupoid of the `a_t` to finite sets such that the group of `a_t` acts
continuously on `ξ(t)` for every `t`.

All the fields of the geometric points are in the universe of `S`. -/
theorem FEt.isEquivalence_toLocalSystems [∀ t, IsSepClosed (Ω t)]
    (ha : Function.Surjective (componentOf S Ω a)) :
    (FEt.multiGaloisData S Ω a ha).toLocalSystems.IsEquivalence :=
  (FEt.multiGaloisData S Ω a ha).isEquivalence_toLocalSystems

end Scheme

end SGA.SGA1.ExposeV
