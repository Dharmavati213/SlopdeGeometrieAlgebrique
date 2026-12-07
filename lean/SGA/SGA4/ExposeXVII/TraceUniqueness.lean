/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/WeightedTrace/WeightedTraceBaseChangeCore.lean
-- They were changed for this repository.
import SGA.SGA4.ExposeXVII.TraceComposition
import SGA.SGA4.ExposeXVII.TraceNormalization
import StacksFrontier.AlgebraicGeometry.Etale.FShriekOpenCoverComplex

/-!
# SGA 4, Exposé XVII, 6.2.3: the trace is unique

There is exactly one way to choose a trace `f_! f^* F → F`, for all flat quasi-finite `f` and all `F`,
such that (Var 1) to (Var 4) hold (`nonempty_unique_traceFamily`).

The proof follows SGA. Compare two choices at one point `x` of a fibre of `f`.

* After an étale base change, an open neighbourhood of `x` is finite over the base, and `x` is its only
  point in the fibre (Stacks). By (Var 2) this base change is allowed.
* By (Var 3) it is enough to treat the open immersion of the neighbourhood, and the finite map.
* For the finite map, (Var 4) fixes the trace: with one point in the fibre, `F → f_! f^* F` is surjective
  on the stalk.
* For the open immersion, a base change along itself makes it the identity.

Differences with SGA: those of `TraceQuasiFinite`. All schemes lie in one big étale site `B`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open AlgebraicGeometry.SmallEtale.OpenCoverShriek (openScheme openSchemeι)

namespace SGA.SGA4.ExposeXVII

section AtPoint

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]

/-- Two maps out of `f_! G` agree on the part of the stalk at `s` that belongs to the point `x` of the
fibre. -/
def AgreeAt {G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}}
    {H : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}}
    (τ₁ τ₂ : (fShriekFunctor.{u, u + 1} B f).obj G ⟶ H)
    (s : GeometricPoint Y.obj) (x : GeometricFiberPoint B f s) : Prop :=
  ∀ z : ↑(etaleStalk B X.obj X.property (x.toGeometricPoint B f s) G.obj),
    ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ₁.hom)
        ((fShriekStalkIso.{u, u + 1} B f s G).inv (fiberStalkOf.{u, u + 1} B f s G x z)) =
      ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ₂.hom)
        ((fShriekStalkIso.{u, u + 1} B f s G).inv (fiberStalkOf.{u, u + 1} B f s G x z))

variable {B f}
variable {G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}}
  {H : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}}
  {τ₁ τ₂ : (fShriekFunctor.{u, u + 1} B f).obj G ⟶ H}

/-- If two maps agree at all points of the fibre over `s`, they agree on the stalk at `s`. -/
theorem stalk_eq_of_agreeAt {s : GeometricPoint Y.obj}
    (h : ∀ x : GeometricFiberPoint B f s, AgreeAt B f τ₁ τ₂ s x) :
    (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ₁.hom =
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ₂.hom := by
  refine (Iso.cancel_iso_inv_left (fShriekStalkIso.{u, u + 1} B f s G) _ _).1 ?_
  exact fiberStalks_hom_ext.{u, u + 1} B f s fun x z => h x z

/-- Two maps that agree at all points are equal. -/
theorem eq_of_agreeAt (h : ∀ s x, AgreeAt B f τ₁ τ₂ s x) : τ₁ = τ₂ :=
  (jointlyFaithful_etaleStalkSheafFiber.{u, u + 1} B Y.obj Y.property).map_injective
    fun s => stalk_eq_of_agreeAt (h s)

omit [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)] in
/-- It is enough to look at the points `f ∘ q`, for the geometric points `q` of `X`. -/
theorem forall_geometricFiberPoint {P : ∀ s : GeometricPoint Y.obj, GeometricFiberPoint B f s → Prop}
    (h : ∀ q : GeometricPoint X.obj, P (q.map (B.inclusion.map f)) ⟨q.hom, rfl⟩)
    (s : GeometricPoint Y.obj) (x : GeometricFiberPoint B f s) : P s x := by
  obtain ⟨k, hom⟩ := s
  obtain ⟨p, hp⟩ := x
  revert hp p
  intro (p : Spec (CommRingCat.of k) ⟶ X.obj) (hp : p ≫ B.inclusion.map f = hom)
  subst hp
  exact h ⟨k, p⟩

omit [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)] in
/-- Moving a statement along equal points. -/
theorem geometricFiberPoint_congr {P : ∀ s : GeometricPoint Y.obj, GeometricFiberPoint B f s → Prop}
    {k : Type u} [Field k] [IsAlgClosed k] {a b : Spec (CommRingCat.of k) ⟶ Y.obj}
    {xa xb : Spec (CommRingCat.of k) ⟶ X.obj} (hx : xa = xb)
    (ha : xa ≫ B.inclusion.map f = a) (hb : xb ≫ B.inclusion.map f = b)
    (h : P ⟨k, a⟩ ⟨xa, ha⟩) : P ⟨k, b⟩ ⟨xb, hb⟩ := by
  subst hx ha hb
  exact h

end AtPoint

section BaseChange

variable {B : BigEtaleSite.{u}} {X Y X' Y' : B.Scheme} (p : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (g : Y' ⟶ Y) (sq : IsPullback p f' f g)
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]
  [LocallyOfFiniteType (B.inclusion.map f')] [LocallyQuasiFinite (B.inclusion.map f')]
  (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1})

/-- `τ'` is the base change of `τ` along `g`. -/
def IsBaseChangeOf
    (τ' : (fShriekFunctor.{u, u + 1} B f').obj
      ((abPullback.{u, u + 1} B f').obj ((abPullback.{u, u + 1} B g).obj F)) ⟶
        (abPullback.{u, u + 1} B g).obj F)
    (τ : (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F) : Prop :=
  (fShriekBaseChangeNatIso.{u} B p f' f g sq).hom.app ((abPullback.{u, u + 1} B f).obj F) ≫
      (fShriekFunctor.{u, u + 1} B f').map ((inverseImageSquareIso.{u} B p f' f g sq).hom.app F) ≫
        τ' = (abPullback.{u, u + 1} B g).map τ

variable {p f' f g sq F}
variable {τ' : (fShriekFunctor.{u, u + 1} B f').obj
      ((abPullback.{u, u + 1} B f').obj ((abPullback.{u, u + 1} B g).obj F)) ⟶
        (abPullback.{u, u + 1} B g).obj F}
    {τ : (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F}

/-- The base change of `τ` at a point of the fibre. -/
theorem IsBaseChangeOf.stalk_apply (h : IsBaseChangeOf p f' f g sq F τ' τ)
    (t : GeometricPoint Y'.obj) (x : GeometricFiberPoint B f' t)
    (ζ : ↑(etaleStalk B X'.obj X'.property (x.toGeometricPoint B f' t)
      ((abPullback.{u, u + 1} B p).obj ((abPullback.{u, u + 1} B f).obj F)).obj)) :
    ((etaleStalkPresheafFunctor B Y'.obj Y'.property t AddCommGrpCat.{u + 1}).map τ'.hom)
      ((fShriekStalkIso.{u, u + 1} B f' t _).inv
        (fiberStalkOf.{u, u + 1} B f' t _ x
          ((colim.map (Functor.whiskerLeft (CategoryOfElements.π
            (geometricPointFiber B X'.obj X'.property (x.toGeometricPoint B f' t))).op
              ((inverseImageSquareIso.{u} B p f' f g sq).hom.app F).1)) ζ))) =
      (etaleStalkSmallEtalePullObjIso B g t AddCommGrpCat.{u + 1} F).inv
        (((etaleStalkPresheafFunctor B Y.obj Y.property (t.map (B.inclusion.map g))
          AddCommGrpCat.{u + 1}).map τ.hom)
          ((fShriekStalkIso.{u, u + 1} B f (t.map (B.inclusion.map g)) _).inv
            (fiberStalkOf.{u, u + 1} B f (t.map (B.inclusion.map g)) _
              (fiberPointBaseChange B p f' f g sq t x)
              ((fiberStalkBaseChangeIso.{u, u + 1} B p f' f g sq t
                ((abPullback.{u, u + 1} B f).obj F) x).inv ζ)))) := by
  have h' : (fShriekFunctor.{u, u + 1} B f').map
      ((inverseImageSquareIso.{u} B p f' f g sq).hom.app F) ≫ τ' =
      (fShriekBaseChangeNatIso.{u} B p f' f g sq).inv.app ((abPullback.{u, u + 1} B f).obj F) ≫
        (abPullback.{u, u + 1} B g).map τ := by
    rw [← h, Iso.inv_hom_id_app_assoc]
  have e := congrArg (fun k => (etaleStalkPresheafFunctor B Y'.obj Y'.property t
    AddCommGrpCat.{u + 1}).map k.hom
      ((fShriekStalkIso.{u, u + 1} B f' t _).inv (fiberStalkOf.{u, u + 1} B f' t _ x ζ))) h'
  have hbc := fShriekBaseChangeNatIso_inv_fiberStalkOf.{u} B p f' f g sq t
    ((abPullback.{u, u + 1} B f).obj F) x ζ
  have hnat := etaleStalkSmallEtalePullObjIso_inv_naturality_apply B g t τ
    ((fShriekStalkIso.{u, u + 1} B f (t.map (B.inclusion.map g))
        ((abPullback.{u, u + 1} B f).obj F)).inv
      (fiberStalkOf.{u, u + 1} B f (t.map (B.inclusion.map g))
        ((abPullback.{u, u + 1} B f).obj F) (fiberPointBaseChange B p f' f g sq t x)
        ((fiberStalkBaseChangeIso.{u, u + 1} B p f' f g sq t
          ((abPullback.{u, u + 1} B f).obj F) x).inv ζ)))
  have hmap : ∀ {K L M : Sheaf (SmallEtale.topology B Y'.obj Y'.property) AddCommGrpCat.{u + 1}}
      (a : K ⟶ L) (b : L ⟶ M) (z : ↑(etaleStalk B Y'.obj Y'.property t K.obj)),
      (etaleStalkPresheafFunctor B Y'.obj Y'.property t AddCommGrpCat.{u + 1}).map (a ≫ b).hom z =
        (etaleStalkPresheafFunctor B Y'.obj Y'.property t AddCommGrpCat.{u + 1}).map b.hom
          ((etaleStalkPresheafFunctor B Y'.obj Y'.property t AddCommGrpCat.{u + 1}).map a.hom z) :=
    fun a b z => (ConcreteCategory.congr_hom
      ((etaleStalkPresheafFunctor B Y'.obj Y'.property t AddCommGrpCat.{u + 1}).map_comp
        a.hom b.hom) z).trans (ConcreteCategory.comp_apply _ _ _)
  have hfirst := fShriekStalkIso_inv_natural_apply.{u} B f' t
    ((inverseImageSquareIso.{u} B p f' f g sq).hom.app F) (fiberStalkOf.{u, u + 1} B f' t _ x ζ)
  have hsummand := fiberStalksMap_fiberStalkOf.{u, u + 1} B f' t
    ((inverseImageSquareIso.{u} B p f' f g sq).hom.app F) x ζ
  refine Eq.trans (Eq.symm ?_) ((e.trans (hmap _ _ _)).trans ((congrArg _ hbc).trans hnat))
  refine (hmap _ _ _).trans ?_
  exact congrArg _ (hfirst.trans (congrArg _ hsummand))

/-- If two maps agree at a point after base change, they agree at its image. -/
theorem AgreeAt.of_baseChange
    {τ₁' τ₂' : (fShriekFunctor.{u, u + 1} B f').obj
      ((abPullback.{u, u + 1} B f').obj ((abPullback.{u, u + 1} B g).obj F)) ⟶
        (abPullback.{u, u + 1} B g).obj F}
    {τ₁ τ₂ : (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F}
    (h₁ : IsBaseChangeOf p f' f g sq F τ₁' τ₁) (h₂ : IsBaseChangeOf p f' f g sq F τ₂' τ₂)
    {t : GeometricPoint Y'.obj} {x : GeometricFiberPoint B f' t}
    (h : AgreeAt B f' τ₁' τ₂' t x) :
    AgreeAt B f τ₁ τ₂ (t.map (B.inclusion.map g)) (fiberPointBaseChange B p f' f g sq t x) := by
  intro z
  let ζ := (fiberStalkBaseChangeIso.{u, u + 1} B p f' f g sq t
    ((abPullback.{u, u + 1} B f).obj F) x).hom z
  have hz : (fiberStalkBaseChangeIso.{u, u + 1} B p f' f g sq t
      ((abPullback.{u, u + 1} B f).obj F) x).inv ζ = z := by
    simp only [ζ, Iso.hom_inv_id_apply]
  have e₁ := h₁.stalk_apply t x ζ
  have e₂ := h₂.stalk_apply t x ζ
  rw [hz] at e₁ e₂
  have hinj := (ConcreteCategory.bijective_of_isIso
    (etaleStalkSmallEtalePullObjIso B g t AddCommGrpCat.{u + 1} F).inv).1
  exact hinj (e₁.symm.trans ((h _).trans e₂))

end BaseChange

section Finite

variable {B : BigEtaleSite.{u}} {X Y : B.Scheme} (f : X ⟶ Y) [IsFinite (B.inclusion.map f)]
  [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]
  {F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}}

/-- If the fibre of a finite map over `s` has at most one point, then `F → f_! f^* F` is surjective on the
stalk at `s`. -/
theorem stalk_toLowerShriek_surjective (s : GeometricPoint Y.obj)
    [Subsingleton (GeometricFiberPoint B f s)] (F : Sheaf (SmallEtale.topology B Y.obj Y.property)
      AddCommGrpCat.{u + 1}) (x : GeometricFiberPoint B f s) :
    Function.Surjective ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map
      (toLowerShriek.{u, u + 1} B f F).hom) := by
  intro y
  let d : fiberStalks.{u, u + 1} B f s ((abPullback.{u, u + 1} B f).obj F) :=
    (fShriekStalkIso.{u, u + 1} B f s ((abPullback.{u, u + 1} B f).obj F)).hom y
  obtain ⟨V, u₀, a, ha⟩ := exists_etaleGerm_eq.{u, u + 1} B Y.obj Y.property s F.obj
    ((fiberPointPullbackStalkIso.{u, u + 1} B f s F x).hom (d x))
  refine ⟨etaleGerm B Y.obj Y.property s F.obj V u₀ a, ?_⟩
  refine (etaleStalkPresheafFunctor_map_etaleGerm.{u, u + 1} B Y.obj Y.property s
    (toLowerShriek.{u, u + 1} B f F).hom V u₀ a).trans ?_
  refine (ConcreteCategory.bijective_of_isIso
    (fShriekStalkIso.{u, u + 1} B f s ((abPullback.{u, u + 1} B f).obj F)).hom).1 ?_
  refine DFinsupp.ext fun x' => ?_
  obtain rfl : x' = x := Subsingleton.elim _ _
  rw [toLowerShriek_app]
  refine (fShriekStalkIso_univShriekSection.{u, u + 1} B f V s u₀ _ _ x').trans ?_
  refine (ConcreteCategory.bijective_of_isIso
    (fiberPointPullbackStalkIso.{u, u + 1} B f s F x').hom).1 ?_
  exact (fiberPointPullbackStalkIso_hom_etaleGerm.{u, u + 1} B f s F V u₀ a x').trans ha

variable {f}

/-- Two maps with the same normalization agree at `s`, if the fibre over `s` has at most one point. -/
theorem agreeAt_of_toLowerShriek_comp
    {τ₁ τ₂ : (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F}
    (h : toLowerShriek.{u, u + 1} B f F ≫ τ₁ = toLowerShriek.{u, u + 1} B f F ≫ τ₂)
    (s : GeometricPoint Y.obj) [Subsingleton (GeometricFiberPoint B f s)]
    (x : GeometricFiberPoint B f s) : AgreeAt B f τ₁ τ₂ s x := by
  intro z
  obtain ⟨y, hy⟩ := stalk_toLowerShriek_surjective f s F x
    ((fShriekStalkIso.{u, u + 1} B f s _).inv (fiberStalkOf.{u, u + 1} B f s _ x z))
  rw [← hy]
  have hmap : ∀ τ : (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F,
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ.hom
        ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map
          (toLowerShriek.{u, u + 1} B f F).hom y) =
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map
        (toLowerShriek.{u, u + 1} B f F ≫ τ).hom y := fun τ =>
    ((ConcreteCategory.congr_hom
      ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map_comp
        (toLowerShriek.{u, u + 1} B f F).hom τ.hom) y).trans
        (ConcreteCategory.comp_apply _ _ _)).symm
  rw [hmap, hmap, h]

end Finite

section Family

/-- The morphisms that have a trace in XVII.6.2.3: separated, flat, of finite presentation and
quasi-finite. -/
class IsTraceMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  isSeparated : IsSeparated f
  flat : Flat f
  locallyOfFinitePresentation : LocallyOfFinitePresentation f
  quasiCompact : QuasiCompact f
  locallyQuasiFinite : LocallyQuasiFinite f

attribute [instance 50] IsTraceMorphism.isSeparated IsTraceMorphism.flat
  IsTraceMorphism.locallyOfFinitePresentation IsTraceMorphism.quasiCompact
  IsTraceMorphism.locallyQuasiFinite

/-- A composite of such morphisms is one. -/
theorem isTraceMorphism_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsTraceMorphism f]
    [IsTraceMorphism g] : IsTraceMorphism (f ≫ g) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A base change of such a morphism is one. -/
theorem isTraceMorphism_of_isPullback {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback p f' f g) [IsTraceMorphism f] :
    IsTraceMorphism f' :=
  ⟨MorphismProperty.of_isPullback sq inferInstance, MorphismProperty.of_isPullback sq inferInstance,
    MorphismProperty.of_isPullback sq inferInstance, MorphismProperty.of_isPullback sq inferInstance,
    MorphismProperty.of_isPullback sq inferInstance⟩

/-- A choice of a trace for each flat quasi-finite morphism and each sheaf, with the conditions (Var 1)
to (Var 4) of XVII.6.2.3. -/
structure TraceFamily (B : BigEtaleSite.{u}) where
  /-- The trace of `f` on `F`. -/
  tr : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsTraceMorphism (B.inclusion.map f)]
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}),
    (fShriekFunctor.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B f).obj F) ⟶ F
  /-- (Var 1): the trace is functorial in `F`. -/
  naturality : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsTraceMorphism (B.inclusion.map f)]
    {F G : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}} (φ : F ⟶ G),
    (fShriekFunctor.{u, u + 1} B f).map ((abPullback.{u, u + 1} B f).map φ) ≫ tr f G = tr f F ≫ φ
  /-- (Var 2): the trace is compatible with base change. -/
  baseChange : ∀ {X Y X' Y' : B.Scheme} (p : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback p f' f g) [IsTraceMorphism (B.inclusion.map f)]
    [IsTraceMorphism (B.inclusion.map f')]
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}),
    IsBaseChangeOf p f' f g sq F (tr f' ((abPullback.{u, u + 1} B g).obj F)) (tr f F)
  /-- (Var 3): the trace is compatible with composition. -/
  comp : ∀ {X Y Z : B.Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) [IsTraceMorphism (B.inclusion.map f)]
    [IsTraceMorphism (B.inclusion.map g)] [IsTraceMorphism (B.inclusion.map (f ≫ g))]
    (F : Sheaf (SmallEtale.topology B Z.obj Z.property) AddCommGrpCat.{u + 1}),
    tr (f ≫ g) F =
      (fShriekFunctor.{u, u + 1} B (f ≫ g)).map ((compPullbackIso.{u, u + 1} B f g).inv.app F) ≫
        (fShriekCompIso.{u, u + 1} B f g).hom.app
          ((abPullback.{u, u + 1} B f).obj ((abPullback.{u, u + 1} B g).obj F)) ≫
        (fShriekFunctor.{u, u + 1} B g).map (tr f ((abPullback.{u, u + 1} B g).obj F)) ≫ tr g F
  /-- (Var 4): for finite `f` of constant rank `n`, the map `F → f_* f^* F = f_! f^* F → F` is
  multiplication by `n`. -/
  normalization : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsTraceMorphism (B.inclusion.map f)]
    [IsFinite (B.inclusion.map f)] (n : ℕ) (_ : ∀ y : Y.obj, (B.inclusion.map f).finrank y = n)
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}),
    toLowerShriek.{u, u + 1} B f F ≫ tr f F = n • 𝟙 F

/-- XVII.6.2.3, existence: the traces `flatTrace` satisfy (Var 1) to (Var 4). -/
noncomputable def flatTraceFamily (B : BigEtaleSite.{u}) : TraceFamily B where
  tr f _ F := flatTrace.{u, u + 1} B f F
  naturality f _ _ _ φ := flatTrace_naturality B f φ
  baseChange p f' f g sq _ _ F := flatTrace_baseChange B f p f' g sq F
  comp f g _ _ _ F := flatTrace_comp B f g F
  normalization f _ _ n hn F := toLowerShriek_comp_flatTrace B f n hn F

end Family

section Uniqueness

variable {B : BigEtaleSite.{u}} (T : TraceFamily B)

/-- A quasi-compact open immersion is one. -/
instance isTraceMorphism_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [QuasiCompact f] : IsTraceMorphism f :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The traces agree for an identity map. -/
theorem TraceFamily.tr_id (X : B.Scheme) [IsTraceMorphism (B.inclusion.map (𝟙 X))]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) :
    T.tr (𝟙 X) F = flatTrace.{u, u + 1} B (𝟙 X) F := by
  have hiso : IsIso (B.inclusion.map (𝟙 X)) := inferInstance
  have hfin : IsFinite (B.inclusion.map (𝟙 X)) := inferInstance
  refine eq_of_agreeAt fun s x => ?_
  have : Subsingleton (GeometricFiberPoint B (𝟙 X) s) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    exact (cancel_mono (B.inclusion.map (𝟙 X))).1 (a.2.trans b.2.symm)
  refine agreeAt_of_toLowerShriek_comp ?_ s x
  have hrank : ∀ y : X.obj, (B.inclusion.map (𝟙 X)).finrank y = 1 := fun y => by
    rw [Scheme.Hom.finrank_eq_one_of_isIso]
    rfl
  exact (T.normalization (𝟙 X) 1 hrank F).trans
    (toLowerShriek_comp_flatTrace B (𝟙 X) 1 hrank F).symm

/-- The traces agree for an open immersion. -/
theorem TraceFamily.tr_openImmersion {W X : B.Scheme} (j : W ⟶ X)
    [IsOpenImmersion (B.inclusion.map j)] [QuasiCompact (B.inclusion.map j)]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1}) :
    T.tr j F = flatTrace.{u, u + 1} B j F := by
  have : Mono j := B.inclusion.mono_of_mono_map inferInstance
  have sq : IsPullback (𝟙 W) (𝟙 W) j j := IsKernelPair.id_of_mono j
  have hid : B.inclusion.map (𝟙 W) = 𝟙 W.obj := B.inclusion.map_id W
  have hiso : IsIso (B.inclusion.map (𝟙 W)) := inferInstance
  refine eq_of_agreeAt (forall_geometricFiberPoint fun q => ?_)
  let t : GeometricPoint W.obj := q
  let x : GeometricFiberPoint B (𝟙 W) t := ⟨q.hom, by rw [hid]; exact Category.comp_id _⟩
  have h1 : AgreeAt B (𝟙 W) (T.tr (𝟙 W) ((abPullback.{u, u + 1} B j).obj F))
      (flatTrace.{u, u + 1} B (𝟙 W) ((abPullback.{u, u + 1} B j).obj F)) t x := by
    rw [T.tr_id]
    exact fun z => rfl
  have h2 := AgreeAt.of_baseChange (T.baseChange (𝟙 W) (𝟙 W) j j sq F)
    (flatTrace_baseChange B j (𝟙 W) (𝟙 W) j sq F) h1
  refine geometricFiberPoint_congr (P := fun s x => AgreeAt B j (T.tr j F)
    (flatTrace.{u, u + 1} B j F) s x) ?_ _ _ h2
  change q.hom ≫ B.inclusion.map (𝟙 W) = q.hom
  rw [hid, Category.comp_id]

/-- The traces agree for a finite map, over a geometric point whose fibre has at most one point. -/
theorem TraceFamily.agreeAt_of_isFinite {W V : B.Scheme} (g : W ⟶ V) [IsFinite (B.inclusion.map g)]
    [IsTraceMorphism (B.inclusion.map g)]
    (F : Sheaf (SmallEtale.topology B V.obj V.property) AddCommGrpCat.{u + 1})
    (t : GeometricPoint V.obj) [Subsingleton (GeometricFiberPoint B g t)]
    (x : GeometricFiberPoint B g t) : AgreeAt B g (T.tr g F) (flatTrace.{u, u + 1} B g F) t x := by
  obtain ⟨n, hn⟩ : ∃ n, (B.inclusion.map g).finrank (t.hom.base default) = n := ⟨_, rfl⟩
  let V₀ : (B.inclusion.obj V).Opens := ⟨{y | (B.inclusion.map g).finrank y = n},
    (Scheme.Hom.isLocallyConstant_finrank (B.inclusion.map g)).isOpen_fiber n⟩
  let ι : openScheme B V₀ ⟶ V := openSchemeι B V₀
  obtain ⟨t', rfl⟩ : ∃ t' : GeometricPoint (openScheme B V₀).obj,
      t'.map (B.inclusion.map ι) = t := by
    have hr : Set.range t.hom.base ⊆ Set.range (B.inclusion.map ι).base := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z default]
      have h1 : Set.range (B.inclusion.map ι).base = (V₀ : Set (B.inclusion.obj V)) :=
        Scheme.Opens.range_ι V₀
      rw [h1]
      exact hn
    refine ⟨⟨t.residueField, IsOpenImmersion.lift (B.inclusion.map ι) t.hom hr⟩, ?_⟩
    exact congrArg (fun m => ({ residueField := t.residueField, hom := m } : GeometricPoint V.obj))
      (IsOpenImmersion.lift_fac (B.inclusion.map ι) t.hom hr)
  have sq : IsPullback (pullback.fst g ι) (pullback.snd g ι) g ι := IsPullback.of_hasPullback g ι
  have hsq := sq.map B.inclusion
  have h1 : IsFinite (B.inclusion.map (pullback.snd g ι)) :=
    MorphismProperty.of_isPullback hsq inferInstance
  have h2 : IsTraceMorphism (B.inclusion.map (pullback.snd g ι)) :=
    isTraceMorphism_of_isPullback hsq
  have hbij := fiberPointBaseChange_bijective B (pullback.fst g ι) (pullback.snd g ι) g ι sq t'
  obtain ⟨x', rfl⟩ := hbij.2 x
  have h3 : Subsingleton (GeometricFiberPoint B (pullback.snd g ι) t') := hbij.1.subsingleton
  refine AgreeAt.of_baseChange (T.baseChange _ _ g ι sq F) (flatTrace_baseChange B g _ _ ι sq F)
    (agreeAt_of_toLowerShriek_comp ?_ t' x')
  have hrank : ∀ y : (openScheme B V₀).obj,
      (B.inclusion.map (pullback.snd g ι)).finrank y = n := fun y => by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq]
    exact y.2
  exact (T.normalization _ n hrank _).trans (toLowerShriek_comp_flatTrace B _ n hrank _).symm

/-- The maps on stalks of a composite. -/
theorem stalk_comp_apply {Y : B.Scheme}
    {K L M : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}}
    (s : GeometricPoint Y.obj) (a : K ⟶ L) (b : L ⟶ M) (z : ↑(etaleStalk B Y.obj Y.property s K.obj)) :
    (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map (a ≫ b).hom z =
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map b.hom
        ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map a.hom z) :=
  (ConcreteCategory.congr_hom
    ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map_comp
      a.hom b.hom) z).trans (ConcreteCategory.comp_apply _ _ _)

/-- An isomorphism of sheaves is surjective on stalks. -/
theorem stalk_iso_surjective {Y : B.Scheme}
    {K L : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}}
    (s : GeometricPoint Y.obj) (a : K ⟶ L) [IsIso a] : Function.Surjective
      ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map a.hom) := by
  have : IsIso a.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map a))
  exact (ConcreteCategory.bijective_of_isIso
    ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map a.hom)).2

/-- The trace of an open immersion is surjective on the stalk at a point of the open set. -/
theorem stalk_flatTrace_openImmersion_surjective {W X : B.Scheme} (j : W ⟶ X)
    [IsOpenImmersion (B.inclusion.map j)] [QuasiCompact (B.inclusion.map j)]
    (G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})
    (q : GeometricPoint X.obj) (r : GeometricFiberPoint B j q) : Function.Surjective
      ((etaleStalkPresheafFunctor B X.obj X.property q AddCommGrpCat.{u + 1}).map
        (flatTrace.{u, u + 1} B j G).hom) := by
  intro ζ
  refine ⟨(fShriekStalkIso.{u, u + 1} B j q _).inv (fiberStalkOf.{u, u + 1} B j q _ r
    ((fiberPointPullbackStalkIso.{u, u + 1} B j q G r).inv ζ)), ?_⟩
  refine (hasWeightedTraceStalks_fiberStalkOf.{u, u + 1} B j _ G
    (flatTrace_hasWeightedTraceStalks.{u, u + 1} B j G) q r _).trans ?_
  rw [flatQuasiFiniteWeight_eq_one_of_etale, one_smul]
  exact Iso.inv_hom_id_apply _ ζ

/-- The formal part of the next proof. If two maps `τ₁, τ₂` agree after composition with isomorphisms
`a`, `b` and a map `c`, they agree on the image of `c`. -/
theorem stalk_eq_of_comp {Y : B.Scheme}
    {K₂ K₁ K K' L : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}}
    (s : GeometricPoint Y.obj) (a : K₂ ⟶ K₁) [IsIso a] (b : K₁ ⟶ K) [IsIso b] (c : K ⟶ K')
    (τ₁ τ₂ : K' ⟶ L) (T₁ T₂ : K₂ ⟶ L) (e₁ : T₁ = a ≫ b ≫ c ≫ τ₁) (e₂ : T₂ = a ≫ b ≫ c ≫ τ₂)
    (h : (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map T₁.hom =
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map T₂.hom)
    (y : ↑(etaleStalk B Y.obj Y.property s K.obj)) :
    (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ₁.hom
        ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map c.hom y) =
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ₂.hom
        ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map c.hom y) := by
  obtain ⟨y₁, rfl⟩ := stalk_iso_surjective s b y
  obtain ⟨y₂, rfl⟩ := stalk_iso_surjective s a y₁
  have key : ∀ τ : K' ⟶ L,
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map
        (a ≫ b ≫ c ≫ τ).hom y₂ =
      (etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map τ.hom
        ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map c.hom
          ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map b.hom
            ((etaleStalkPresheafFunctor B Y.obj Y.property s AddCommGrpCat.{u + 1}).map
              a.hom y₂))) := fun τ =>
    (stalk_comp_apply s _ _ y₂).trans ((stalk_comp_apply s _ _ _).trans (stalk_comp_apply s _ _ _))
  refine (key τ₁).symm.trans (Eq.trans ?_ (key τ₂))
  rw [← e₁, ← e₂]
  exact ConcreteCategory.congr_hom h y₂

/-- The map `f_! j_! j^* G → f_! G` is surjective at a point of `W`. -/
theorem exists_stalk_map_flatTrace_eq {W X Y : B.Scheme} (j : W ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion (B.inclusion.map j)] [QuasiCompact (B.inclusion.map j)]
    [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)]
    (G : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})
    (t : GeometricPoint Y.obj) (x : GeometricFiberPoint B f t)
    (r : GeometricFiberPoint B j (x.toGeometricPoint B f t))
    (ζ : ↑(etaleStalk B X.obj X.property (x.toGeometricPoint B f t) G.obj)) :
    ∃ y, (etaleStalkPresheafFunctor B Y.obj Y.property t AddCommGrpCat.{u + 1}).map
        ((fShriekFunctor.{u, u + 1} B f).map (flatTrace.{u, u + 1} B j G)).hom y =
      (fShriekStalkIso.{u, u + 1} B f t G).inv (fiberStalkOf.{u, u + 1} B f t G x ζ) := by
  obtain ⟨η, hη⟩ := stalk_flatTrace_openImmersion_surjective j G (x.toGeometricPoint B f t) r ζ
  refine ⟨(fShriekStalkIso.{u, u + 1} B f t _).inv (fiberStalkOf.{u, u + 1} B f t
    ((fShriekFunctor.{u, u + 1} B j).obj ((abPullback.{u, u + 1} B j).obj G)) x η), ?_⟩
  refine (fShriekStalkIso_inv_natural_apply.{u} B f t (flatTrace.{u, u + 1} B j G) _).trans ?_
  refine congrArg _ ((fiberStalksMap_fiberStalkOf.{u, u + 1} B f t
    (flatTrace.{u, u + 1} B j G) x η).trans ?_)
  exact congrArg _ hη

/-- Let `j : W → X` be a quasi-compact open immersion such that the composite of `j` and `f : X → Y` is
finite with at most one point over `t`. Then the traces of `f` agree at the points of `W` over `t`. -/
theorem TraceFamily.agreeAt_of_openImmersion {W X Y : B.Scheme} (j : W ⟶ X) (f : X ⟶ Y)
    [IsOpenImmersion (B.inclusion.map j)] [QuasiCompact (B.inclusion.map j)]
    [IsTraceMorphism (B.inclusion.map f)] [IsTraceMorphism (B.inclusion.map (j ≫ f))]
    [IsFinite (B.inclusion.map (j ≫ f))]
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1})
    (t : GeometricPoint Y.obj) [Subsingleton (GeometricFiberPoint B (j ≫ f) t)]
    (x : GeometricFiberPoint B f t) (r : GeometricFiberPoint B j (x.toGeometricPoint B f t)) :
    AgreeAt B f (T.tr f F) (flatTrace.{u, u + 1} B f F) t x := by
  intro ζ
  obtain ⟨y, hy⟩ := exists_stalk_map_flatTrace_eq j f ((abPullback.{u, u + 1} B f).obj F) t x r ζ
  rw [← hy]
  have e₁ := T.comp j f F
  rw [T.tr_openImmersion j] at e₁
  exact stalk_eq_of_comp t _ _ _ _ _ _ _ e₁ (flatTrace_comp B j f F)
    (stalk_eq_of_agreeAt fun x => T.agreeAt_of_isFinite (j ≫ f) F t x) y

/-- The inclusion of an open subscheme is an open immersion. -/
theorem isOpenImmersion_openSchemeι (X : B.Scheme) (V : (B.inclusion.obj X).Opens) :
    IsOpenImmersion (B.inclusion.map (openSchemeι B V)) :=
  inferInstance

/-- XVII.6.2.3, uniqueness: a choice of traces with (Var 1) to (Var 4) is the one given by the canonical
weights. -/
theorem TraceFamily.tr_eq_flatTrace {X Y : B.Scheme} (f : X ⟶ Y)
    [IsTraceMorphism (B.inclusion.map f)]
    (F : Sheaf (SmallEtale.topology B Y.obj Y.property) AddCommGrpCat.{u + 1}) :
    T.tr f F = flatTrace.{u, u + 1} B f F := by
  refine eq_of_agreeAt (forall_geometricFiberPoint fun q => ?_)
  let s : GeometricPoint Y.obj := q.map (B.inclusion.map f)
  let x : GeometricFiberPoint B f s := ⟨q.hom, rfl⟩
  -- an étale neighbourhood `V` of `s` and an open `O ⊆ X_V`, finite over `V`, through `x`
  let N : (geometricPointFiber B X.obj X.property (x.toGeometricPoint B f s)).Elements :=
    ⟨⟨Over.mk (𝟙 X), (inferInstance : Etale (B.inclusion.map (𝟙 X)))⟩,
      ⟨q.hom, by
        change q.hom ≫ B.inclusion.map (𝟙 X) = q.hom
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _⟩⟩
  obtain ⟨U, O, r, t, hfin, hr, hrt, huniq⟩ := exists_finite_open_neighborhood B f s x N
  let g := U.1.obj.hom
  let f' := pullback.fst g f
  let p := pullback.snd g f
  have sq : IsPullback p f' f g := (IsPullback.of_hasPullback g f).flip
  let W : B.Scheme := openScheme B (X := pullback g f) O
  let j : W ⟶ pullback g f := openSchemeι B (X := pullback g f) O
  have hj : IsOpenImmersion (B.inclusion.map j) :=
    isOpenImmersion_openSchemeι (pullback g f) O
  have hf' : IsTraceMorphism (B.inclusion.map f') :=
    isTraceMorphism_of_isPullback (sq.map B.inclusion)
  have hcomp : B.inclusion.map (j ≫ f') = B.inclusion.map j ≫ B.inclusion.map f' :=
    B.inclusion.map_comp j f'
  have hfin' : IsFinite (B.inclusion.map j ≫ B.inclusion.map f') := hfin
  have hqc : QuasiCompact (B.inclusion.map j) :=
    QuasiCompact.of_comp (B.inclusion.map j) (B.inclusion.map f')
  have hfin'' : IsFinite (B.inclusion.map (j ≫ f')) := by rw [hcomp]; exact hfin'
  have htr : IsTraceMorphism (B.inclusion.map (j ≫ f')) := by
    rw [hcomp]
    exact isTraceMorphism_comp _ _
  let tg : GeometricPoint U.1.obj.left.obj := ⟨s.residueField, U.2.1⟩
  let x' : GeometricFiberPoint B f' tg :=
    ⟨r ≫ B.inclusion.map j, (Category.assoc _ _ _).trans hr⟩
  let r' : GeometricFiberPoint B j (x'.toGeometricPoint B f' tg) := ⟨r, rfl⟩
  have hsub : Subsingleton (GeometricFiberPoint B (j ≫ f') tg) := by
    have key : ∀ a : GeometricFiberPoint B (j ≫ f') tg, a.1 = r := fun a =>
      huniq a.1 ((congrArg (a.1 ≫ ·) hcomp.symm).trans a.2)
    exact ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩
  have h1 := T.agreeAt_of_openImmersion j f' ((abPullback.{u, u + 1} B g).obj F) tg x' r'
  have h2 := AgreeAt.of_baseChange (T.baseChange p f' f g sq F)
    (flatTrace_baseChange B f p f' g sq F) h1
  refine geometricFiberPoint_congr (P := fun s x => AgreeAt B f (T.tr f F)
    (flatTrace.{u, u + 1} B f F) s x) ?_ _ _ h2
  -- the point `r` of `O` lies over the point `q` of `X`
  have hw := congrArg B.inclusion.map (Over.w t.hom)
  have hw' := congrArg B.inclusion.map
    (Over.w (openObjectι B X.obj X.property (SmallEtale.baseChange B f U.1) O).hom)
  have hι := openObjectι_map B X.obj X.property (SmallEtale.baseChange B f U.1) O
  have hstep : B.inclusion.map j ≫ B.inclusion.map p =
      (SmallEtale.toScheme B X.obj X.property).map t := by
    refine Eq.trans ?_ (hw.symm.trans (congrArg B.inclusion.map (Category.comp_id t.hom.left)))
    refine Eq.trans ?_ hw'
    refine Eq.trans ?_ (B.inclusion.map_comp _ _).symm
    exact congrArg (· ≫ B.inclusion.map p) hι.symm
  exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hstep).trans hrt)

/-- XVII.6.2.3: there is one and only one choice of traces with (Var 1) to (Var 4). -/
theorem nonempty_unique_traceFamily (B : BigEtaleSite.{u}) :
    Nonempty (Unique (TraceFamily B)) := by
  refine ⟨⟨⟨flatTraceFamily B⟩, fun T => ?_⟩⟩
  have h : ∀ {X Y : B.Scheme} (f : X ⟶ Y) [IsTraceMorphism (B.inclusion.map f)] (F),
      T.tr f F = (flatTraceFamily B).tr f F := fun f _ F => T.tr_eq_flatTrace f F
  obtain ⟨tr, _, _, _, _⟩ := T
  have h' : @tr = @(flatTraceFamily B).tr := by
    funext X Y f _ F
    exact h f F
  subst h'
  rfl

end Uniqueness

end SGA.SGA4.ExposeXVII
