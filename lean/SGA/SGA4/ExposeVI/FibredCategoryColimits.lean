/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# SGA 4 VI 6.1–6.5: the inductive limit of a fibred category

Let `p : F ⥤ E` be a fibred category. Its inductive limit over `Eᵒᵖ` is the category `FibredColimit p` obtained
from `F` by inverting the cartesian arrows.

* VI.6.2: functors `F ⥤ C` that invert the cartesian arrows are the same as cartesian `E`-functors
  `F ⥤ C × E`, and they are the same as functors `FibredColimit p ⥤ C`.
* VI.6.4: under `L1`, `L2` the cartesian arrows have a calculus of fractions.
* VI.6.5: the category of fractions, for any class of arrows with Fr 1), Fr 2), Fr 3).
-/

universe w v u v' u' v'' u''

open CategoryTheory Limits Functor

namespace SGA.SGA4.ExposeVI

/-! ### 6.5: categories of fractions -/

section Fractions

variable {F : Type u} [Category.{v} F] (S : MorphismProperty F)

/-- VI.6.5: for each object `X`, the category `S(X)` of the arrows of `S` with target `X` is cofiltered. SGA's
conditions Fr 1), Fr 2), Fr 3) are mathlib's `S.HasRightCalculusOfFractions`. -/
theorem isCofiltered_over [S.HasRightCalculusOfFractions] (X : F) : IsCofiltered (S.Over ⊤ X) where
  nonempty := ⟨.mk ⊤ (𝟙 X) (S.id_mem X)⟩
  cone_objs A B := by
    obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
      (MorphismProperty.LeftFraction.mk (W := S) A.hom B.hom B.prop)
    refine ⟨.mk ⊤ (ψ.s ≫ A.hom) (S.comp_mem _ _ ψ.hs A.prop),
      MorphismProperty.Over.homMk ψ.s rfl trivial, MorphismProperty.Over.homMk ψ.f hψ.symm trivial,
      trivial⟩
  cone_maps A B a b := by
    obtain ⟨W, t, ht, h⟩ := MorphismProperty.HasRightCalculusOfFractions.ext (W := S) a.left b.left B.hom B.prop
      ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)
    refine ⟨.mk ⊤ (t ≫ A.hom) (S.comp_mem _ _ ht A.prop), MorphismProperty.Over.homMk t rfl trivial, ?_⟩
    ext
    exact h

variable {D : Type u'} [Category.{v'} D] (Q : F ⥤ D) [Q.IsLocalization S]

/-- VI.6.5 b): the arrow of the category of fractions given by a fraction `X ← A → Y`. -/
noncomputable def fractionHom {X A Y : F} (s : A ⟶ X) (hs : S s) (f : A ⟶ Y) : Q.obj X ⟶ Q.obj Y :=
  have := Localization.inverts Q S s hs
  inv (Q.map s) ≫ Q.map f

@[reassoc]
theorem map_comp_fractionHom {X A Y : F} (s : A ⟶ X) (hs : S s) (f : A ⟶ Y) :
    Q.map s ≫ fractionHom S Q s hs f = Q.map f := by
  have := Localization.inverts Q S s hs
  simp [fractionHom]

theorem fractionHom_eq_iff_comp {X A Y : F} (s : A ⟶ X) (hs : S s) (f : A ⟶ Y)
    (g : Q.obj X ⟶ Q.obj Y) : fractionHom S Q s hs f = g ↔ Q.map f = Q.map s ≫ g := by
  have := Localization.inverts Q S s hs
  rw [fractionHom, IsIso.inv_comp_eq]

theorem fractionHom_comp_left {X A A' Y : F} (s : A ⟶ X) (hs : S s) (f : A ⟶ Y) (t : A' ⟶ A)
    (hts : S (t ≫ s)) : fractionHom S Q (t ≫ s) hts (t ≫ f) = fractionHom S Q s hs f := by
  rw [fractionHom_eq_iff_comp, Q.map_comp, Q.map_comp, Category.assoc, map_comp_fractionHom]

/-- VI.6.5 c): the composite of two fractions. -/
theorem fractionHom_comp {X A Y B Z D' : F} (t : A ⟶ X) (ht : S t) (f : A ⟶ Y) (t' : B ⟶ Y) (ht' : S t')
    (g : B ⟶ Z) (t'' : D' ⟶ A) (f'' : D' ⟶ B) (h : t'' ≫ f = f'' ≫ t')
    (hc : S (t'' ≫ t)) :
    fractionHom S Q t ht f ≫ fractionHom S Q t' ht' g = fractionHom S Q (t'' ≫ t) hc (f'' ≫ g) := by
  symm
  rw [fractionHom_eq_iff_comp, Q.map_comp, Q.map_comp, Category.assoc, map_comp_fractionHom_assoc,
    ← Q.map_comp_assoc, h, Q.map_comp_assoc, map_comp_fractionHom]

/-- VI.6.5 b): the diagram `(A → X) ↦ Hom(A, Y)` on `S(X)`. -/
def fractionDiagram (X Y : F) : (S.Over ⊤ X)ᵒᵖ ⥤ Type v :=
  (MorphismProperty.Over.forget S ⊤ X ⋙ Over.forget X).op ⋙ yoneda.obj Y

/-- VI.6.5 b): the maps `Hom(A, Y) → Hom(Q X, Q Y)`, with `A → X` in `S(X)`. -/
noncomputable def fractionCocone (X Y : F) :
    Cocone (fractionDiagram S X Y ⋙ uliftFunctor.{v'}) where
  pt := ULift.{v} (Q.obj X ⟶ Q.obj Y)
  ι :=
    { app A := TypeCat.ofHom fun f => ⟨fractionHom S Q A.unop.hom A.unop.prop f.down⟩
      naturality A B a := by
        ext ⟨f⟩
        refine ULift.ext _ _ ?_
        have hw : a.unop.left ≫ A.unop.hom = B.unop.hom := MorphismProperty.Over.w a.unop
        have := fractionHom_comp_left S Q A.unop.hom A.unop.prop f a.unop.left
          (by rw [hw]; exact B.unop.prop)
        simp only [hw] at this
        exact this }

/-- VI.6.5 b): `Hom(Q X, Q Y)` is the colimit of the sets `Hom(A, Y)`, over the arrows `A → X` in `S(X)`.
The objects of the category of fractions are those of `F` (6.5 a)) for the category `S.Localization` of mathlib.
Here `Q` can be any localization functor. -/
noncomputable def isColimitFractionCocone [S.HasRightCalculusOfFractions] (X Y : F) :
    IsColimit (fractionCocone S Q X Y) := by
  have := isCofiltered_over S X
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · rintro ⟨g⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q S g
    refine ⟨Opposite.op (.mk ⊤ φ.s φ.hs), ⟨φ.f⟩, ULift.ext _ _ ?_⟩
    exact hφ
  · rintro A ⟨f⟩ ⟨g⟩ h
    have h' : fractionHom S Q A.unop.hom A.unop.prop f = fractionHom S Q A.unop.hom A.unop.prop g :=
      congrArg ULift.down h
    replace h' : Q.map f = Q.map g :=
      ((fractionHom_eq_iff_comp S Q _ _ _ _).1 h').trans (map_comp_fractionHom S Q _ _ _)
    obtain ⟨W, t, ht, hfg⟩ := (MorphismProperty.map_eq_iff_precomp Q S f g).1 h'
    refine ⟨Opposite.op (.mk ⊤ (t ≫ A.unop.hom) (S.comp_mem _ _ ht A.unop.prop)),
      (MorphismProperty.Over.homMk t rfl trivial).op, ULift.ext _ _ ?_⟩
    exact hfg

/-- VI.6.5 d): presheaves on the category of fractions form a full subcategory of the presheaves on `F`. Here the
values are in any category. -/
theorem full_and_faithful_precomp (S : MorphismProperty F) [Q.IsLocalization S] (V : Type u'') [Category.{v''} V] :
    ((whiskeringLeft Fᵒᵖ Dᵒᵖ V).obj Q.op).Full ∧ ((whiskeringLeft Fᵒᵖ Dᵒᵖ V).obj Q.op).Faithful :=
  ⟨Localization.full_whiskeringLeft Q.op S.op V, Localization.faithful_whiskeringLeft Q.op S.op V⟩

/-- VI.6.5 d): the functor is injective on objects, for mathlib's construction `S.Localization`. -/
theorem injective_precomp_obj (V : Type u'') [Category.{v''} V] :
    Function.Injective ((whiskeringLeft Fᵒᵖ S.Localizationᵒᵖ V).obj S.Q.op).obj := by
  intro G H h
  have h' : S.Q ⋙ G.rightOp = S.Q ⋙ H.rightOp := congrArg Functor.rightOp h
  have := Localization.Construction.uniq _ _ h'
  exact congrArg Functor.leftOp this

include S in
/-- VI.6.5 e): the functor `F → S⁻¹F` is flat. -/
theorem representablyFlat_of_fractions [S.HasRightCalculusOfFractions] : RepresentablyFlat Q where
  cofiltered Y := by
    -- The objects of the localization are, up to isomorphism, the `Q X`.
    have := Localization.essSurj Q S
    let X := Q.objPreimage Y
    let e : Q.obj X ≅ Y := Q.objObjPreimageIso Y
    have key : ∀ {A : F} (a : Y ⟶ Q.obj A), ∃ (B : F) (s : B ⟶ X) (_ : S s) (f : B ⟶ A),
        Q.map s ≫ e.hom ≫ a = Q.map f := by
      intro A a
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q S (e.hom ≫ a)
      refine ⟨φ.X', φ.s, φ.hs, φ.f, ?_⟩
      rw [hφ]
      exact φ.map_s_comp_map Q _
    -- An arrow `s : B → X` in `S` gives an object of the category.
    let obj : ∀ {B : F} (s : B ⟶ X), S s → StructuredArrow Y Q := fun s hs =>
      have := Localization.inverts Q S s hs
      StructuredArrow.mk (e.inv ≫ inv (Q.map s))
    have hobj : ∀ {B : F} (s : B ⟶ X) (hs : S s) {A : F} (a : Y ⟶ Q.obj A) (f : B ⟶ A),
        Q.map s ≫ e.hom ≫ a = Q.map f → (obj s hs).hom ≫ Q.map f = a := by
      intro B s hs A a f h
      have := Localization.inverts Q S s hs
      change (e.inv ≫ inv (Q.map s)) ≫ Q.map f = a
      rw [← h]
      simp
    refine @IsCofiltered.mk _ _ ⟨?_, ?_⟩ ⟨obj (𝟙 X) (S.id_mem X)⟩
    · intro A B
      obtain ⟨A', s, hs, f, hf⟩ := key A.hom
      obtain ⟨B', s', hs', f', hf'⟩ := key B.hom
      obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
        (MorphismProperty.LeftFraction.mk (W := S) s s' hs')
      dsimp at hψ
      have hc : S (ψ.s ≫ s) := S.comp_mem _ _ ψ.hs hs
      refine ⟨obj (ψ.s ≫ s) hc, StructuredArrow.homMk (ψ.s ≫ f) (hobj _ hc _ _ ?_),
        StructuredArrow.homMk (ψ.f ≫ f') (hobj _ hc _ _ ?_), trivial⟩
      · rw [Q.map_comp, Q.map_comp, Category.assoc, hf]
      · have h2 : Q.map (ψ.s ≫ s) = Q.map (ψ.f ≫ s') := congrArg Q.map hψ
        rw [reassoc_of% h2, Q.map_comp, Q.map_comp, Category.assoc, hf']
    · intro A B a b
      obtain ⟨A', s, hs, f, hf⟩ := key A.hom
      have hab : Q.map (f ≫ a.right) = Q.map (f ≫ b.right) := by
        rw [Q.map_comp, Q.map_comp, ← hf]
        simp only [Category.assoc, StructuredArrow.w]
      obtain ⟨W, t, ht, h⟩ := (MorphismProperty.map_eq_iff_precomp Q S _ _).1 hab
      have hc : S (t ≫ s) := S.comp_mem _ _ ht hs
      refine ⟨obj (t ≫ s) hc, StructuredArrow.homMk (t ≫ f) (hobj _ hc _ _ ?_), ?_⟩
      · rw [Q.map_comp, Q.map_comp, Category.assoc, hf]
      · ext
        simpa using h

end Fractions

/-- VI.6.5 e): the functor `Q_!` on presheaves of sets is left exact. The category `F` is small, and `Q` goes to a small
category `D` in the same universe. -/
theorem preservesFiniteLimits_lan_of_fractions {F D : Type u} [SmallCategory F] [SmallCategory D]
    (S : MorphismProperty F) [S.HasRightCalculusOfFractions] (Q : F ⥤ D) [Q.IsLocalization S] :
    Nonempty (PreservesFiniteLimits (Q.op.lan : (Fᵒᵖ ⥤ Type u) ⥤ Dᵒᵖ ⥤ Type u)) := by
  have := representablyFlat_of_fractions S Q
  exact ⟨inferInstance⟩

/-- VI.6.5 e), last sentence: the functor `Q` keeps the finite limits that exist in `F`. Here `F` has all finite limits, as in
SGA. -/
theorem preservesFiniteLimits_of_fractions {F : Type u} [Category.{v} F] {D : Type u'} [Category.{v'} D]
    (S : MorphismProperty F) [S.HasRightCalculusOfFractions] (Q : F ⥤ D) [Q.IsLocalization S]
    [HasFiniteLimits F] : PreservesFiniteLimits Q := by
  have := representablyFlat_of_fractions S Q
  exact preservesFiniteLimits_of_flat Q

/-! ### 6.2–6.4: the inductive limit of a fibred category -/

section Fibred

variable {E : Type u} {F : Type u'} [Category.{v} E] [Category.{v'} F] (p : F ⥤ E)

/-- VI.6.4: the class `S` of the cartesian arrows of `F`. -/
def cartesianArrows : MorphismProperty F := fun _ _ m => p.IsCartesian (p.map m) m

/-- VI.6.3: the inductive limit of a fibred category `F` over `Eᵒᵖ`. -/
abbrev FibredColimit := (cartesianArrows p).Localization

/-- VI.6.2, the first remark of its proof: the cartesian arrows of `C × E` over `E` are the pairs `(m, f)` with `m` an
isomorphism. -/
theorem isCartesian_snd_iff {C : Type u''} [Category.{v''} C] {X Y : C × E} (m : X ⟶ Y) :
    (CategoryTheory.Prod.snd C E).IsCartesian m.2 m ↔ IsIso m.1 := by
  constructor
  · intro hm
    -- Lift the arrow `(𝟙, m.2)` and factor it through `m`.
    let m' : (Y.1, X.2) ⟶ Y := ⟨𝟙 Y.1, m.2⟩
    have : (CategoryTheory.Prod.snd C E).IsHomLift m.2 m' := IsHomLift.map (CategoryTheory.Prod.snd C E) m'
    let q := IsCartesian.map (CategoryTheory.Prod.snd C E) m.2 m m'
    have hq : q ≫ m = m' := IsCartesian.fac (CategoryTheory.Prod.snd C E) m.2 m m'
    have hq1 : q.1 ≫ m.1 = 𝟙 Y.1 := congrArg (fun k => k.1) hq
    let r : X ⟶ X := ⟨m.1 ≫ q.1, 𝟙 X.2⟩
    have : (CategoryTheory.Prod.snd C E).IsHomLift (𝟙 X.2) r := IsHomLift.map (CategoryTheory.Prod.snd C E) r
    have : (CategoryTheory.Prod.snd C E).IsHomLift (𝟙 X.2) (𝟙 X) := IsHomLift.map (CategoryTheory.Prod.snd C E) (𝟙 X)
    have hr : r = 𝟙 X := by
      refine IsCartesian.ext (CategoryTheory.Prod.snd C E) m.2 m r (𝟙 X) ?_
      refine Prod.ext ?_ ?_
      · change (m.1 ≫ q.1) ≫ m.1 = 𝟙 _ ≫ m.1
        rw [Category.assoc, hq1, Category.comp_id, Category.id_comp]
      · rfl
    exact ⟨q.1, congrArg (fun k => k.1) hr, hq1⟩
  · intro hm
    refine @IsCartesian.mk _ _ _ _ _ _ _ _ _ _ _ (IsHomLift.map (CategoryTheory.Prod.snd C E) m) ?_
    intro Z m' hm'
    obtain ⟨Z1, Z2⟩ := Z
    have hZ : Z2 = X.2 := IsHomLift.domain_eq (CategoryTheory.Prod.snd C E) m.2 m'
    subst hZ
    have hm2 : m'.2 = m.2 := by
      have := IsHomLift.fac (CategoryTheory.Prod.snd C E) m.2 m'
      simpa using this.symm
    refine ⟨⟨m'.1 ≫ inv m.1, 𝟙 _⟩, ⟨IsHomLift.map (CategoryTheory.Prod.snd C E) (a := (Z1, X.2)) (b := X)
      ⟨m'.1 ≫ inv m.1, 𝟙 _⟩, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · change (m'.1 ≫ inv m.1) ≫ m.1 = m'.1
        simp
      · change 𝟙 _ ≫ m.2 = m'.2
        rw [hm2, Category.id_comp]
    · rintro q ⟨hq, hqm⟩
      refine Prod.ext ?_ ?_
      · change q.1 = m'.1 ≫ inv m.1
        rw [← hqm]
        change q.1 = (q.1 ≫ m.1) ≫ inv m.1
        simp
      · have := IsHomLift.fac (CategoryTheory.Prod.snd C E) (𝟙 X.2) q
        change q.2 = 𝟙 _
        simpa using this.symm

/-- VI.6.2, first part: the functors `F ⥤ C` that invert the cartesian arrows are the same as the `E`-functors `F ⥤ C × E`
that send cartesian arrows to cartesian arrows. -/
def invertingEquivCartesian (C : Type u'') [Category.{v''} C] :
    {G : F ⥤ C // (cartesianArrows p).IsInvertedBy G} ≃
      {H : F ⥤ C × E // H ⋙ CategoryTheory.Prod.snd C E = p ∧
        ∀ ⦃X Y : F⦄ (m : X ⟶ Y), p.IsCartesian (p.map m) m →
          (CategoryTheory.Prod.snd C E).IsCartesian (H.map m).2 (H.map m)} where
  toFun G := ⟨G.1.prod' p, rfl, fun _ _ m hm => (isCartesian_snd_iff _).2 (G.2 m hm)⟩
  invFun H := ⟨H.1 ⋙ CategoryTheory.Prod.fst C E, fun _ _ m hm => (isCartesian_snd_iff _).1 (H.2.2 m hm)⟩
  left_inv G := rfl
  right_inv H := by
    obtain ⟨H, rfl, h⟩ := H
    rfl

/-- VI.6.2, second part, and 6.3: these functors are represented by the category `FibredColimit p`. -/
noncomputable def fibredColimitEquiv (C : Type u'') [Category.{v''} C] :
    (FibredColimit p ⥤ C) ≃ {G : F ⥤ C // (cartesianArrows p).IsInvertedBy G} where
  toFun G := ⟨(cartesianArrows p).Q ⋙ G, fun _ _ m hm => by
    have := (cartesianArrows p).Q_inverts m hm
    exact inferInstanceAs (IsIso (G.map ((cartesianArrows p).Q.map m)))⟩
  invFun G := Localization.Construction.lift G.1 G.2
  left_inv G := Localization.Construction.uniq _ _ (Localization.Construction.fac _ _)
  right_inv G := Subtype.ext (Localization.Construction.fac _ _)

variable [p.IsFibered]

/-- VI.6.4, Fr 1). -/
instance isMultiplicative_cartesianArrows : (cartesianArrows p).IsMultiplicative where
  id_mem X := by
    change p.IsCartesian (p.map (𝟙 X)) (𝟙 X)
    have : p.IsStronglyCartesian (p.map (𝟙 X)) (𝟙 X) := inferInstance
    infer_instance
  comp_mem f g hf hg := by
    change p.IsCartesian (p.map (f ≫ g)) (f ≫ g)
    have : p.IsCartesian (p.map f) f := hf
    have : p.IsCartesian (p.map g) g := hg
    rw [p.map_comp]
    infer_instance

/-- Above an arrow `e ⟶ p(X)` there is a cartesian arrow with target `X`. -/
theorem exists_cartesianArrow {X : F} {e : E} (f : e ⟶ p.obj X) :
    ∃ (X' : F) (t : X' ⟶ X) (h : p.obj X' = e), cartesianArrows p t ∧ p.map t = eqToHom h ≫ f := by
  obtain ⟨X', t, ht⟩ := IsPreFibered.exists_isCartesian' (p := p) f
  have h : p.obj X' = e := IsHomLift.domain_eq p f t
  subst h
  have hf : p.map t = f := by simpa using (IsHomLift.fac p f t).symm
  refine ⟨X', t, rfl, ?_, by simpa using hf⟩
  change p.IsCartesian (p.map t) t
  rw [hf]
  exact ht

/-- An arrow factors through a cartesian arrow as soon as its image does, in a unique way. -/
theorem existsUnique_factor_cartesianArrow {Z X Y : F} (m : X ⟶ Y) (hm : cartesianArrows p m) (f : Z ⟶ Y)
    (g : p.obj Z ⟶ p.obj X) (h : p.map f = g ≫ p.map m) : ∃! k : Z ⟶ X, p.map k = g ∧ k ≫ m = f := by
  have : p.IsCartesian (p.map m) m := hm
  have : p.IsHomLift (g ≫ p.map m) f := by rw [← h]; exact IsHomLift.map p f
  obtain ⟨k, ⟨hk, hkm⟩, hu⟩ := IsStronglyCartesian.universal_property' (p := p) (φ := m) (f := p.map m) g f
  refine ⟨k, ⟨by simpa using (IsHomLift.fac p g k).symm, hkm⟩, ?_⟩
  rintro k' ⟨hk', hkm'⟩
  refine hu k' ⟨?_, hkm'⟩
  rw [← hk']
  exact IsHomLift.map p k'

/-- VI.6.4: if `E` has the properties L1) and L2), then the cartesian arrows have the properties Fr 1), Fr 2) and
Fr 3). -/
theorem hasRightCalculusOfFractions_cartesianArrows
    (L1 : ∀ ⦃a b c : E⦄ (f : a ⟶ c) (g : b ⟶ c), ∃ (d : E) (f' : d ⟶ a) (g' : d ⟶ b), f' ≫ f = g' ≫ g)
    (L2 : ∀ ⦃a b c : E⦄ (f g : a ⟶ b) (t : b ⟶ c), f ≫ t = g ≫ t → ∃ (d : E) (w : d ⟶ a), w ≫ f = w ≫ g) :
    (cartesianArrows p).HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    obtain ⟨d, a, b, hab⟩ := L1 (p.map φ.f) (p.map φ.s)
    obtain ⟨X', t, h, ht, hpt⟩ := exists_cartesianArrow p a
    obtain ⟨k, ⟨-, hk⟩, -⟩ := existsUnique_factor_cartesianArrow p φ.s φ.hs (t ≫ φ.f) (eqToHom h ≫ b) (by
      rw [p.map_comp, hpt, Category.assoc, hab, Category.assoc])
    exact ⟨⟨t, ht, k⟩, hk.symm⟩
  ext X Y Y' f₁ f₂ s hs h := by
    obtain ⟨d, w, hw⟩ := L2 (p.map f₁) (p.map f₂) (p.map s) (by rw [← p.map_comp, h, p.map_comp])
    obtain ⟨X', t, e, ht, hpt⟩ := exists_cartesianArrow p w
    refine ⟨X', t, ht, ?_⟩
    refine (existsUnique_factor_cartesianArrow p s hs (t ≫ f₁ ≫ s) (p.map (t ≫ f₁))
      (by simp)).unique ⟨rfl, Category.assoc _ _ _⟩ ⟨?_, ?_⟩
    · rw [p.map_comp, p.map_comp, hpt, Category.assoc, Category.assoc, hw]
    · rw [Category.assoc, h]

/-- VI.6.4, the note in brackets: a cofiltered category has the properties L1) and L2). -/
instance hasRightCalculusOfFractions_of_isCofiltered [IsCofilteredOrEmpty E] :
    (cartesianArrows p).HasRightCalculusOfFractions := by
  refine hasRightCalculusOfFractions_cartesianArrows p (fun a b c f g => ?_) (fun a b c f g t _ => ?_)
  · obtain ⟨d, f', g', h⟩ := IsCofiltered.cospan f g
    exact ⟨d, f', g', h⟩
  · exact ⟨_, IsCofiltered.eqHom f g, IsCofiltered.eq_condition f g⟩

end Fibred

end SGA.SGA4.ExposeVI
