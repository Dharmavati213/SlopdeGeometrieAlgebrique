/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Basic.Finite.Sigma
import Mathlib.CategoryTheory.FinCategory.AsType
import Mathlib.CategoryTheory.PEmpty
import SGA.Foundations.Ind.FunctorCategory

/-!
# Finite categories without loops are admissible

A category `J` is admissible for `C` if every functor `J ⥤ Ind C` is a filtered colimit of functors
`J ⥤ C`. We prove that a finite category in which every endomorphism is an identity is admissible.

## Main results

* `final_toCostructuredArrow_of_isColimit`: if `x = colim c(X_i)`, the functor `i ↦ (c(X_i) ⟶ x)` is
  final in the category of all `c(X) ⟶ x`, provided that the `c(X)` are finitely presentable.
* `Ind.isAdmissible_of_split`: if `J` is made of two full subcategories that are admissible, and no
  arrow goes from the second one to the first one, then `J` is admissible.
* `Ind.isAdmissible_of_rigid`: finite categories without loops are admissible.
-/

universe w v u v' u' v'' u''

namespace CategoryTheory

open Limits

/-! ### A final functor -/

section

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E] {I : Type w}
  [SmallCategory I] [IsFiltered I] (c : D ⥤ E) [c.Full] [c.Faithful] (K : I ⥤ D)
  {s : Cocone (K ⋙ c)}

/-- If `x` is the colimit of the `c(K_i)`, `I` is filtered and the objects `c(X)` are finitely
presentable, then the functor `i ↦ (c(K_i) ⟶ x)` is final. -/
theorem final_toCostructuredArrow_of_isColimit (hs : IsColimit s)
    (hc : ∀ X, IsFinitelyPresentable.{w} (c.obj X)) :
    (s.toCostructuredArrow ⋙ CostructuredArrow.pre K c s.pt).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun d ↦ ?_) (fun {d i} a b ↦ ?_)
  · have := hc d.left
    obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs d.hom
    obtain ⟨q, rfl⟩ := c.map_surjective (X := d.left) (Y := K.obj i) p
    exact ⟨i, ⟨CostructuredArrow.homMk q hp⟩⟩
  · have := hc d.left
    obtain ⟨j, t, t', ht⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs (i := i) (j := i)
      (c.map a.left) (c.map b.left) ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
    refine ⟨IsFiltered.coeq t t', t ≫ IsFiltered.coeqHom t t', ?_⟩
    refine CostructuredArrow.hom_ext _ _ (c.map_injective ?_)
    have key (p q : d.left ⟶ K.obj i)
        (hpq : c.map p ≫ c.map (K.map t) = c.map q ≫ c.map (K.map t')) :
        p ≫ K.map (t ≫ IsFiltered.coeqHom t t') = q ≫ K.map (t ≫ IsFiltered.coeqHom t t') := by
      have h : p ≫ K.map t = q ≫ K.map t' := c.map_injective (by simpa using hpq)
      conv_rhs => rw [IsFiltered.coeq_condition]
      rw [K.map_comp, K.map_comp, reassoc_of% h]
    exact congrArg c.map (key a.left b.left ht)

end

/-! ### Categories made of two full subcategories -/

namespace ObjectProperty

variable {J : Type u} [Category.{v} J] (P Q : ObjectProperty J) {E : Type u'} [Category.{v'} E]

/-- The category whose objects are the objects of `J` with `P` together with those with `Q`. -/
def Split : Type u := P.FullSubcategory ⊕ Q.FullSubcategory

namespace Split

variable {P Q}

/-- The object of `J` below an object of `Split P Q`. -/
def base : Split P Q → J := Sum.elim (·.obj) (·.obj)

instance : Category.{v} (Split P Q) where
  Hom x y := base x ⟶ base y
  id x := 𝟙 (base x)
  comp f g := (f ≫ g : _ ⟶ _)

variable (P Q) in
/-- The projection to `J`. -/
def toBase : Split P Q ⥤ J where
  obj := base
  map f := f

instance : (toBase P Q).Full := ⟨fun f ↦ ⟨f, rfl⟩⟩
instance : (toBase P Q).Faithful := ⟨fun h ↦ h⟩

variable (P Q) in
/-- The first full subcategory. -/
def inlFunctor : P.FullSubcategory ⥤ Split P Q where
  obj := Sum.inl
  map f := f.hom

variable (P Q) in
/-- The second full subcategory. -/
def inrFunctor : Q.FullSubcategory ⥤ Split P Q where
  obj := Sum.inr
  map f := f.hom

variable (h : ∀ a b, P a → Q b → IsEmpty (b ⟶ a))

section

variable (F : P.FullSubcategory ⥤ E) (G : Q.FullSubcategory ⥤ E)
  (τ : Comma.fst P.ι Q.ι ⋙ F ⟶ Comma.snd P.ι Q.ι ⋙ G)

omit h in
theorem glue_aux₁ {a a' : P.FullSubcategory} {b : Q.FullSubcategory} (f : a.obj ⟶ a'.obj)
    (g : a'.obj ⟶ b.obj) : τ.app ⟨a, b, (f ≫ g : a.obj ⟶ b.obj)⟩ =
      F.map (ObjectProperty.homMk f) ≫ τ.app ⟨a', b, g⟩ := by
  have := τ.naturality (X := ⟨a, b, f ≫ g⟩) (Y := ⟨a', b, g⟩)
    ⟨ObjectProperty.homMk f, 𝟙 b, by cat_disch⟩
  simpa using this.symm

omit h in
theorem glue_aux₂ {a : P.FullSubcategory} {b b' : Q.FullSubcategory} (f : a.obj ⟶ b.obj)
    (g : b.obj ⟶ b'.obj) : τ.app ⟨a, b', (f ≫ g : a.obj ⟶ b'.obj)⟩ =
      τ.app ⟨a, b, f⟩ ≫ G.map (ObjectProperty.homMk g) := by
  have := τ.naturality (X := ⟨a, b, f⟩) (Y := ⟨a, b', f ≫ g⟩)
    ⟨𝟙 a, ObjectProperty.homMk g, by cat_disch⟩
  simpa using this

/-- A functor on `Split P Q` from functors on the two parts and the values on the arrows from the
first part to the second one. -/
def glue : Split P Q ⥤ E where
  obj x := Sum.casesOn x F.obj G.obj
  map {x y} f := match x, y, f with
    | Sum.inl _, Sum.inl _, f => F.map (ObjectProperty.homMk f)
    | Sum.inl a, Sum.inr b, f => τ.app ⟨a, b, f⟩
    | Sum.inr b, Sum.inl a, f => (h a.obj b.obj a.property b.property).elim f
    | Sum.inr _, Sum.inr _, f => G.map (ObjectProperty.homMk f)
  map_id x := match x with
    | Sum.inl a => F.map_id a
    | Sum.inr b => G.map_id b
  map_comp {x y z} f g := match x, y, z, f, g with
    | Sum.inl _, Sum.inl _, Sum.inl _, f, g =>
      F.map_comp (ObjectProperty.homMk f) (ObjectProperty.homMk g)
    | Sum.inl _, Sum.inl _, Sum.inr _, f, g => glue_aux₁ F G τ f g
    | Sum.inl _, Sum.inr _, Sum.inr _, f, g => glue_aux₂ F G τ f g
    | Sum.inr _, Sum.inr _, Sum.inr _, f, g =>
      G.map_comp (ObjectProperty.homMk f) (ObjectProperty.homMk g)
    | Sum.inr b, Sum.inl a, _, f, _ => (h a.obj b.obj a.property b.property).elim f
    | _, Sum.inr b, Sum.inl a, _, g => (h a.obj b.obj a.property b.property).elim g

end

/-- A map between functors on `Split P Q`, given on the two parts. -/
def homMk {A B : Split P Q ⥤ E} (e : inlFunctor P Q ⋙ A ⟶ inlFunctor P Q ⋙ B)
    (e' : inrFunctor P Q ⋙ A ⟶ inrFunctor P Q ⋙ B)
    (w : ∀ (a : P.FullSubcategory) (b : Q.FullSubcategory)
      (f : (inlFunctor P Q).obj a ⟶ (inrFunctor P Q).obj b),
      A.map f ≫ e'.app b = e.app a ≫ B.map f) : A ⟶ B where
  app x := match x with
    | Sum.inl a => e.app a
    | Sum.inr b => e'.app b
  naturality x y f := match x, y, f with
    | Sum.inl _, Sum.inl _, f => e.naturality (ObjectProperty.homMk f)
    | Sum.inl a, Sum.inr b, f => w a b f
    | Sum.inr b, Sum.inl a, f => (h a.obj b.obj a.property b.property).elim f
    | Sum.inr _, Sum.inr _, f => e'.naturality (ObjectProperty.homMk f)

end Split

end ObjectProperty

/-! ### Diagrams of ind-objects -/

namespace Ind

variable {C : Type u} [Category.{v} C]

section

variable (C) (J : Type u') [Category.{v'} J]

/-- Diagrams in `C` as diagrams in `Ind C`. -/
noncomputable abbrev constDiagram : (J ⥤ C) ⥤ (J ⥤ Ind C) :=
  (Functor.whiskeringRight J C (Ind C)).obj Ind.yoneda

variable {C J}

/-- A diagram `φ` of ind-objects is indexed: it is a small filtered colimit of diagrams in `C`. -/
def IsIndexed (φ : J ⥤ Ind C) : Prop :=
  ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I) (K : I ⥤ J ⥤ C)
    (ι : K ⋙ constDiagram C J ⟶ (Functor.const I).obj φ), Nonempty (IsColimit (Cocone.mk φ ι))

theorem isIndexed_iff (φ : J ⥤ Ind C) : IsIndexed φ ↔
    ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I) (Φ : J ⥤ I ⥤ C),
      Nonempty (Φ ⋙ Ind.lim I ≅ φ) := by
  constructor
  · rintro ⟨I, _, _, K, ι, ⟨h⟩⟩
    refine ⟨I, inferInstance, inferInstance, K.flip, ⟨?_⟩⟩
    exact (colimitIsoFlipCompColim (K ⋙ constDiagram C J)).symm ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso h
  · rintro ⟨I, _, _, Φ, ⟨e⟩⟩
    let e' : colimit (Φ.flip ⋙ constDiagram C J) ≅ φ :=
      colimitIsoFlipCompColim (Φ.flip ⋙ constDiagram C J) ≪≫ e
    exact ⟨I, inferInstance, inferInstance, Φ.flip,
      ((colimit.cocone _).extend e'.hom).ι, ⟨(colimit.isColimit _).extendIso e'.hom⟩⟩

theorem isAdmissible_iff : IsAdmissible C J ↔ ∀ φ : J ⥤ Ind C, IsIndexed φ :=
  forall_congr' fun φ ↦ (isIndexed_iff φ).symm

end

section

variable {J : Type v} [SmallCategory J] [FinCategory J] (P Q : ObjectProperty J)
  (h : ∀ a b, P a → Q b → IsEmpty (b ⟶ a))

theorem isFinitelyPresentable_constDiagram (X : J ⥤ C) :
    IsFinitelyPresentable.{v} ((constDiagram C J).obj X) :=
  have (j : J) : IsFinitelyPresentable.{v} (((constDiagram C J).obj X).obj j) :=
    inferInstanceAs (IsFinitelyPresentable.{v} (Ind.yoneda.obj (X.obj j)))
  isFinitelyPresentable_functor.{v} _

theorem nonempty_finCategory_comma : Nonempty (FinCategory (Comma P.ι Q.ι)) := by
  have hfin (X : ObjectProperty J) : Finite X.FullSubcategory :=
    Finite.of_injective (fun a ↦ a.obj) fun a b hab ↦ by cases a; cases b; cases hab; rfl
  have hP := hfin P
  have hQ := hfin Q
  have : Finite (Comma P.ι Q.ι) := by
    refine Finite.of_injective (β := Σ (a : P.FullSubcategory) (b : Q.FullSubcategory),
      (a.obj ⟶ b.obj)) (fun x ↦ ⟨x.left, x.right, x.hom⟩) fun x y hxy ↦ ?_
    cases x; cases y; cases hxy; rfl
  have (x y : Comma P.ι Q.ι) : Finite (x ⟶ y) := by
    refine Finite.of_injective (β := (x.left.obj ⟶ y.left.obj) × (x.right.obj ⟶ y.right.obj))
      (fun f ↦ ⟨f.left.hom, f.right.hom⟩) fun f g hfg ↦ ?_
    rw [Prod.mk.injEq] at hfg
    exact CommaMorphism.ext (ObjectProperty.hom_ext _ hfg.1) (ObjectProperty.hom_ext _ hfg.2)
  exact ⟨⟨Fintype.ofFinite _, fun _ _ ↦ Fintype.ofFinite _⟩⟩

include h in
theorem isAdmissible_split (hP : IsAdmissible C P.FullSubcategory)
    (hQ : IsAdmissible C Q.FullSubcategory) : IsAdmissible C (ObjectProperty.Split P Q) := by
  rw [isAdmissible_iff] at hP hQ ⊢
  intro φ
  obtain ⟨_⟩ := nonempty_finCategory_comma P Q
  obtain ⟨I, _, _, K, ι, ⟨hι⟩⟩ := hP (ObjectProperty.Split.inlFunctor P Q ⋙ φ)
  obtain ⟨I', _, _, K', ι', ⟨hι'⟩⟩ := hQ (ObjectProperty.Split.inrFunctor P Q ⋙ φ)
  let p := Comma.fst P.ι Q.ι
  let q := Comma.snd P.ι Q.ι
  let W := Comma P.ι Q.ι
  -- the diagrams on the category of arrows from the first part to the second one
  let L₀ : I ⥤ W ⥤ C := K ⋙ (Functor.whiskeringLeft _ _ C).obj p
  let R₀ : I' ⥤ W ⥤ C := K' ⋙ (Functor.whiskeringLeft _ _ C).obj q
  let φP : W ⥤ Ind C := p ⋙ ObjectProperty.Split.inlFunctor P Q ⋙ φ
  let φQ : W ⥤ Ind C := q ⋙ ObjectProperty.Split.inrFunctor P Q ⋙ φ
  let α : φP ⟶ φQ :=
    { app := fun w ↦ φ.map (X := (ObjectProperty.Split.inlFunctor P Q).obj w.left)
        (Y := (ObjectProperty.Split.inrFunctor P Q).obj w.right) w.hom
      naturality := fun w w' f ↦
        (φ.map_comp _ _).symm.trans ((congrArg φ.map f.w).trans (φ.map_comp _ _)) }
  let sL : Cocone (L₀ ⋙ constDiagram C W) :=
    ⟨φP, { app := fun i ↦ Functor.whiskerLeft p (ι.app i)
           naturality := fun i i' t ↦ congrArg (Functor.whiskerLeft p) (ι.naturality t) }⟩
  let sR : Cocone (R₀ ⋙ constDiagram C W) :=
    ⟨φQ, { app := fun i ↦ Functor.whiskerLeft q (ι'.app i)
           naturality := fun i i' t ↦ congrArg (Functor.whiskerLeft q) (ι'.naturality t) }⟩
  have hP' (a : P.FullSubcategory) :
      IsColimit (((evaluation _ _).obj a).mapCocone (Cocone.mk _ ι)) :=
    isColimitOfPreserves _ hι
  have hQ' (b : Q.FullSubcategory) :
      IsColimit (((evaluation _ _).obj b).mapCocone (Cocone.mk _ ι')) :=
    isColimitOfPreserves _ hι'
  have hsR : IsColimit sR := evaluationJointlyReflectsColimits _ fun w ↦ hQ' w.right
  let L : I ⥤ CostructuredArrow (constDiagram C W) φQ :=
    sL.toCostructuredArrow ⋙ CostructuredArrow.pre L₀ _ _ ⋙ CostructuredArrow.map α
  let R : I' ⥤ CostructuredArrow (constDiagram C W) φQ :=
    sR.toCostructuredArrow ⋙ CostructuredArrow.pre R₀ _ _
  have : R.Final := final_toCostructuredArrow_of_isColimit _ _ hsR
    isFinitelyPresentable_constDiagram
  let Z := Comma L R
  let T (z : Z) := ObjectProperty.Split.glue h (K.obj z.left) (K'.obj z.right) z.hom.left
  let KZ : Z ⥤ ObjectProperty.Split P Q ⥤ C :=
    { obj := T
      map := fun {z z'} t ↦ ObjectProperty.Split.homMk h (A := T z) (B := T z')
        (K.map t.left) (K'.map t.right) fun a b f ↦ by
          have := congr_app (congrArg CommaMorphism.left t.w) ⟨a, b, f⟩
          exact this.symm
      map_id := fun z ↦ by
        ext x
        cases x
        · exact congr_app (K.map_id z.left) _
        · exact congr_app (K'.map_id z.right) _
      map_comp := fun t t' ↦ by
        ext x
        cases x
        · exact congr_app (K.map_comp t.left t'.left) _
        · exact congr_app (K'.map_comp t.right t'.right) _ }
  let ιZ : KZ ⋙ constDiagram C _ ⟶ (Functor.const Z).obj φ :=
    { app := fun z ↦ ObjectProperty.Split.homMk h (A := T z ⋙ Ind.yoneda) (B := φ)
        (ι.app z.left) (ι'.app z.right) fun a b f ↦
          congr_app (CostructuredArrow.w z.hom) ⟨a, b, f⟩
      naturality := fun z z' t ↦ by
        ext x
        cases x with
        | inl a => exact congr_app (ι.naturality t.left) a
        | inr b => exact congr_app (ι'.naturality t.right) b }
  refine ⟨Z, inferInstance, inferInstance, KZ, ιZ, ⟨evaluationJointlyReflectsColimits _ fun x ↦ ?_⟩⟩
  cases x with
  | inl a => exact (Functor.Final.isColimitWhiskerEquiv (Comma.fst L R) _).symm (hP' a)
  | inr b => exact (Functor.Final.isColimitWhiskerEquiv (Comma.snd L R) _).symm (hQ' b)

include h in
/-- If every object of the finite category `J` is in one of two full subcategories, if no arrow goes
from the second one to the first one, and if both are admissible, then `J` is admissible. -/
theorem isAdmissible_of_split (hPQ : ∀ j, P j ∨ Q j) (hP : IsAdmissible C P.FullSubcategory)
    (hQ : IsAdmissible C Q.FullSubcategory) : IsAdmissible C J := by
  have : (ObjectProperty.Split.toBase P Q).EssSurj := ⟨fun j ↦ by
    obtain hj | hj := hPQ j
    · exact ⟨(ObjectProperty.Split.inlFunctor P Q).obj ⟨j, hj⟩, ⟨Iso.refl _⟩⟩
    · exact ⟨(ObjectProperty.Split.inrFunctor P Q).obj ⟨j, hj⟩, ⟨Iso.refl _⟩⟩⟩
  have : (ObjectProperty.Split.toBase P Q).IsEquivalence := { }
  exact (isAdmissible_split P Q h hP hQ).of_equivalence
    (ObjectProperty.Split.toBase P Q).asEquivalence

end

/-- A category is rigid if every endomorphism is an identity. -/
def IsRigidCategory (J : Type u') [Category.{v'} J] : Prop :=
  ∀ (j : J) (f : j ⟶ j), f = 𝟙 j

theorem isAdmissible_of_isEmpty (J : Type u') [Category.{v'} J] [IsEmpty J] : IsAdmissible C J :=
  (isAdmissible_discrete PEmpty.{v + 1}).of_equivalence (equivalenceOfIsEmpty _ _)

namespace IsRigidCategory

theorem of_equivalence {J : Type u'} [Category.{v'} J] {J' : Type u''} [Category.{v''} J']
    (e : J' ≌ J) (h : IsRigidCategory J) : IsRigidCategory J' := fun j f ↦
  e.functor.map_injective (by rw [h _ (e.functor.map f), e.functor.map_id])

variable {J : Type v} [SmallCategory J] (h : IsRigidCategory J)

include h in
theorem nonempty_iso {a b : J} (f : a ⟶ b) (g : b ⟶ a) : Nonempty (a ≅ b) :=
  ⟨⟨f, g, h _ _, h _ _⟩⟩

include h in
/-- In a rigid category the objects isomorphic to a given one form a category that is equivalent to
a point. -/
theorem isAdmissible_iso (j₀ : J) :
    IsAdmissible C (ObjectProperty.FullSubcategory fun j : J ↦ Nonempty (j ≅ j₀)) := by
  let Q : ObjectProperty J := fun j ↦ Nonempty (j ≅ j₀)
  let F : Discrete PUnit.{v + 1} ⥤ Q.FullSubcategory :=
    Discrete.functor fun _ ↦ ⟨j₀, ⟨Iso.refl _⟩⟩
  have : F.Full := ⟨fun {x y} f ↦ ⟨eqToHom (by cases x; cases y; rfl),
    ObjectProperty.hom_ext _ ((h j₀ _).trans (h j₀ f.hom).symm)⟩⟩
  have : F.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : F.EssSurj := ⟨fun j ↦ ⟨⟨PUnit.unit⟩, j.property.map fun e ↦ Q.isoMk e.symm⟩⟩
  have : F.IsEquivalence := { }
  exact isAdmissible_punit.of_equivalence F.asEquivalence

end IsRigidCategory

theorem isAdmissible_of_rigid_aux (n : ℕ) : ∀ (J : Type v) [SmallCategory J] [FinCategory J],
    IsRigidCategory J → Fintype.card J = n → IsAdmissible C J := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J _ _ hJ hn
    obtain hJe | hJn := isEmpty_or_nonempty J
    · exact isAdmissible_of_isEmpty J
    let _ : Preorder J :=
      { le := fun a b ↦ Nonempty (a ⟶ b)
        le_refl := fun a ↦ ⟨𝟙 a⟩
        le_trans := fun a b c ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩ }
    obtain ⟨j₀, hj₀⟩ := Set.finite_univ.exists_maximal (s := (Set.univ : Set J)) Set.univ_nonempty
    have hmax (j : J) (f : j₀ ⟶ j) : Nonempty (j ≅ j₀) := by
      obtain ⟨g⟩ : j ≤ j₀ := hj₀.2 (Set.mem_univ j) ⟨f⟩
      exact hJ.nonempty_iso g f
    let Q : ObjectProperty J := fun j ↦ Nonempty (j ≅ j₀)
    let P : ObjectProperty J := fun j ↦ ¬ Nonempty (j ≅ j₀)
    have hinj : Function.Injective fun a : P.FullSubcategory ↦ a.obj := fun a b hab ↦ by
      cases a; cases b; cases hab; rfl
    have : Finite P.FullSubcategory := Finite.of_injective _ hinj
    let _ : FinCategory P.FullSubcategory :=
      ⟨Fintype.ofFinite _, fun a b ↦ @Fintype.ofFinite _ (Finite.of_injective
        (fun f : a ⟶ b ↦ f.hom) fun _ _ ↦ ObjectProperty.hom_ext _)⟩
    refine isAdmissible_of_split P Q (fun a b ha ⟨e⟩ ↦ ⟨fun f ↦ ha (hmax a (e.inv ≫ f))⟩)
      (fun j ↦ (em (Q j)).symm) (ih (Fintype.card P.FullSubcategory) ?_ P.FullSubcategory
        (fun a f ↦ ObjectProperty.hom_ext _ (hJ a.obj f.hom)) rfl) (hJ.isAdmissible_iso j₀)
    rw [← hn]
    exact Fintype.card_lt_of_injective_of_notMem (fun a : P.FullSubcategory ↦ a.obj) hinj (b := j₀)
      fun ⟨a, ha⟩ ↦ a.property (ha ▸ ⟨Iso.refl _⟩)

/-- A finite category in which all endomorphisms are identities is admissible for every category.
Here `J` only has to be equivalent to a finite category. -/
theorem isAdmissible_of_rigid {J : Type u'} [Category.{v'} J] {J' : Type w} [SmallCategory J']
    [FinCategory J'] (e : J' ≌ J) (hJ : IsRigidCategory J) : IsAdmissible C J := by
  let e' : ULiftHom.{v} (ULift.{v} (FinCategory.AsType J')) ≌ J :=
    (ULiftHomULiftCategory.equiv _).symm.trans ((FinCategory.equivAsType J').trans e)
  exact (isAdmissible_of_rigid_aux _ _ (hJ.of_equivalence e') rfl).of_equivalence e'

end Ind

end CategoryTheory
