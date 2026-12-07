/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Filtered.Small
import SGA.Foundations.Ind.SplitDiagrams

/-!
# SGA 4 I 8.8.3–8.8.5, 8.9.7: diagrams of ind-objects with one index category

`Ind.IsIndexed φ` says that the diagram `φ : J → Ind C` is a small filtered colimit of diagrams in
`C` (SGA: "`φ` admits an indexed representation", with an essentially small index category).

* I 8.8.3: a criterion; 8.8.3.4: a small filtered subcategory.
* I 8.8.4: what is automatic if `C` has finite colimits.
* I 8.8.5.1, 8.8.5: a finite category without loops is admissible for every category.
* I 8.9.1 c), 8.9.5 b), 8.9.7 for finite categories without loops.
-/

universe w v u u' v' u''

open CategoryTheory Limits

namespace SGA.SGA4.ExposeI

/-! ### 8.8.3.4: small filtered subcategories -/

section

variable {I : Type u} [Category.{v} I] [IsFiltered I]

/-- If `f` is final and `I` is filtered, every arrow `f(a) → d` is the first half of some
`f(a → k)`. -/
theorem exists_map_eq_of_final {D : Type u'} [Category.{v'} D] (f : I ⥤ D) [f.Final] {a : I} {d : D}
    (t : f.obj a ⟶ d) : ∃ (k : I) (u : a ⟶ k) (w : d ⟶ f.obj k), f.map u = t ≫ w := by
  obtain ⟨h₁, h₂⟩ := f.final_iff_of_isFiltered.1 inferInstance
  obtain ⟨b, ⟨w⟩⟩ := h₁ d
  obtain ⟨k, p, hp⟩ := h₂ (f.map (IsFiltered.leftToMax a b))
    (t ≫ w ≫ f.map (IsFiltered.rightToMax a b))
  exact ⟨k, IsFiltered.leftToMax a b ≫ p, w ≫ f.map (IsFiltered.rightToMax a b) ≫ f.map p, by
    simpa using hp⟩

variable {J : Type v} {D : J → Type u'} [∀ j, Category.{v} (D j)] (f : ∀ j, I ⥤ D j)
  [∀ j, (f j).Final] (x : ∀ j, Set (D j))

/-- The objects that are needed to make a set `S` of objects of `I` filtered and cofinal in the
`D j`, in which the set `x j` is cofinal. -/
noncomputable def filteredClosureStep (S : Set I) : Set I :=
  S ∪ Set.range (fun p : S × S ↦ IsFiltered.max p.1.1 p.2.1) ∪
    Set.range (fun p : Σ (a : S) (b : S), (a.1 ⟶ b.1) × (a.1 ⟶ b.1) ↦
      IsFiltered.coeq p.2.2.1 p.2.2.2) ∪
    Set.range (fun p : Σ (j : J) (d : x j) (a : S), ((f j).obj a.1 ⟶ d.1) ↦
      (exists_map_eq_of_final (f p.1) p.2.2.2).choose)

/-- The union of the iterated steps. -/
def filteredClosure (S : Set I) : Set I := ⋃ n : ℕ, (filteredClosureStep f x)^[n] S

variable {f x}

instance small_filteredClosureStep [∀ j, Small.{v} (x j)] (S : Set I) [Small.{v} S] :
    Small.{v} (filteredClosureStep f x S) := by
  unfold filteredClosureStep
  infer_instance

theorem small_filteredClosure [∀ j, Small.{v} (x j)] (S : Set I) [Small.{v} S] :
    Small.{v} (filteredClosure f x S) := by
  have h (n : ℕ) : Small.{v} ((filteredClosureStep f x)^[n] S) := by
    induction n with
    | zero => assumption
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      infer_instance
  unfold filteredClosure
  infer_instance

theorem mem_filteredClosure_iff {S : Set I} {a : I} :
    a ∈ filteredClosure f x S ↔ ∃ n : ℕ, a ∈ (filteredClosureStep f x)^[n] S :=
  Set.mem_iUnion

theorem iterate_filteredClosureStep_mono (S : Set I) :
    Monotone fun n : ℕ ↦ (filteredClosureStep f x)^[n] S :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact fun a ha ↦ Or.inl (Or.inl (Or.inl ha))

variable (f) in
/-- I.8.8.3.4: a small family of final functors from a filtered category `I` to filtered categories
that are cofinally small stays final on some small filtered full subcategory of `I`. -/
theorem exists_small_filtered_subcategory [∀ j, FinallySmall.{v} (D j)] :
    ∃ P : ObjectProperty I, ObjectProperty.Small.{v} P ∧ IsFiltered P.FullSubcategory ∧
      ∀ j, (P.ι ⋙ f j).Final := by
  have hD (j : J) : IsFiltered (D j) := IsFiltered.of_final (f j)
  choose x hx hx' using fun j ↦
    (finallySmall_iff_exists_small_weakly_terminal_set (D j)).1 inferInstance
  obtain ⟨i₀⟩ : Nonempty I := IsFiltered.nonempty
  let S : Set I := filteredClosure f x {i₀}
  have hS : Small.{v} S := small_filteredClosure _
  have hmono := iterate_filteredClosureStep_mono (f := f) (x := x) {i₀}
  have hstep {n : ℕ} {a : I}
      (ha : a ∈ filteredClosureStep f x ((filteredClosureStep f x)^[n] {i₀})) : a ∈ S :=
    mem_filteredClosure_iff.2 ⟨n + 1, by rwa [Function.iterate_succ_apply']⟩
  let P : ObjectProperty I := fun a ↦ a ∈ S
  have hP : IsFiltered P.FullSubcategory :=
    { cocone_objs := fun a b ↦ by
        obtain ⟨n, hn⟩ := mem_filteredClosure_iff.1 a.property
        obtain ⟨m, hm⟩ := mem_filteredClosure_iff.1 b.property
        refine ⟨⟨IsFiltered.max a.obj b.obj, hstep (n := max n m) ?_⟩,
          ObjectProperty.homMk (IsFiltered.leftToMax _ _),
          ObjectProperty.homMk (IsFiltered.rightToMax _ _), trivial⟩
        exact Or.inl (Or.inl (Or.inr ⟨⟨⟨a.obj, hmono (le_max_left n m) hn⟩,
          ⟨b.obj, hmono (le_max_right n m) hm⟩⟩, rfl⟩))
      cocone_maps := fun a b s t ↦ by
        obtain ⟨n, hn⟩ := mem_filteredClosure_iff.1 a.property
        obtain ⟨m, hm⟩ := mem_filteredClosure_iff.1 b.property
        refine ⟨⟨IsFiltered.coeq s.hom t.hom, hstep (n := max n m) ?_⟩,
          ObjectProperty.homMk (IsFiltered.coeqHom _ _),
          ObjectProperty.hom_ext _ (IsFiltered.coeq_condition s.hom t.hom)⟩
        exact Or.inl (Or.inr ⟨⟨⟨a.obj, hmono (le_max_left n m) hn⟩,
          ⟨b.obj, hmono (le_max_right n m) hm⟩, s.hom, t.hom⟩, rfl⟩)
      nonempty := ⟨⟨i₀, mem_filteredClosure_iff.2 ⟨0, rfl⟩⟩⟩ }
  have key (j : J) {a : I} (ha : a ∈ S) {d : D j} (t : (f j).obj a ⟶ d) :
      ∃ (k : I) (_ : k ∈ S) (u : a ⟶ k) (w : d ⟶ (f j).obj k), (f j).map u = t ≫ w := by
    obtain ⟨n, hn⟩ := mem_filteredClosure_iff.1 ha
    obtain ⟨e, he, ⟨g⟩⟩ := hx' j d
    obtain ⟨u, w, hw⟩ := (exists_map_eq_of_final (f j) (t ≫ g)).choose_spec
    exact ⟨_, hstep (n := n) (Or.inr ⟨⟨j, ⟨e, he⟩, ⟨a, hn⟩, t ≫ g⟩, rfl⟩), u, g ≫ w, by
      rw [hw, Category.assoc]⟩
  refine ⟨P, hS, hP, fun j ↦ Functor.final_of_exists_of_isFiltered _ (fun d ↦ ?_)
    (fun {d a} s s' ↦ ?_)⟩
  · have hi₀ : i₀ ∈ S := mem_filteredClosure_iff.2 ⟨0, rfl⟩
    obtain ⟨k, hk, -, w, -⟩ := key j hi₀ (IsFiltered.leftToMax ((f j).obj i₀) d)
    exact ⟨⟨k, hk⟩, ⟨IsFiltered.rightToMax _ _ ≫ w⟩⟩
  · obtain ⟨k, hk, u, w, hw⟩ := key j a.property (IsFiltered.coeqHom s s')
    refine ⟨⟨k, hk⟩, ObjectProperty.homMk u, ?_⟩
    change s ≫ (f j).map u = s' ≫ (f j).map u
    rw [hw, IsFiltered.coeq_condition_assoc]

end

/-! ### 8.8.3: a criterion -/

section

variable {C : Type u} [Category.{v} C] {J : Type v} [SmallCategory J] (φ : J ⥤ Ind C)

/-- The category of maps from diagrams in `C` to the diagram `φ` of ind-objects (SGA:
`Hom(J, C)_{/φ}`). -/
abbrev DiagramsOver : Type (max u v) := CostructuredArrow (Ind.constDiagram C J) φ

/-- The functor `ψ ↦ ψ(j)` (SGA: 8.8.3.1). -/
noncomputable def DiagramsOver.eval (j : J) :
    DiagramsOver φ ⥤ CostructuredArrow (Ind.yoneda (C := C)) (φ.obj j) where
  obj x := CostructuredArrow.mk (Y := x.left.obj j) (x.hom.app j)
  map t := CostructuredArrow.homMk (t.left.app j) (congr_app (CostructuredArrow.w t) j)

instance finallySmall_costructuredArrow_yoneda (X : Ind C) :
    FinallySmall.{v} (CostructuredArrow (Ind.yoneda (C := C)) X) := by
  obtain ⟨I, _, _, K, ι, ⟨h⟩⟩ := Ind.exists_isColimit X
  have := final_toCostructuredArrow_of_isColimit Ind.yoneda K h fun _ ↦ inferInstance
  exact FinallySmall.mk'
    ((Cocone.mk X ι).toCostructuredArrow ⋙ CostructuredArrow.pre K Ind.yoneda X)

/-- I.8.8.3: `φ : J → Ind C` (`J` small) is indexed if the category `Hom(J, C)_{/φ}` is filtered and
the functors `ψ ↦ ψ(j)` from it to the `C_{/φ(j)}` are final. -/
theorem isIndexed_of_final [IsFiltered (DiagramsOver φ)]
    [∀ j, (DiagramsOver.eval φ j).Final] : Ind.IsIndexed φ := by
  obtain ⟨P, _, _, h⟩ := exists_small_filtered_subcategory (DiagramsOver.eval φ)
  let e := equivSmallModel.{v} P.FullSubcategory
  let G : SmallModel.{v} P.FullSubcategory ⥤ DiagramsOver φ := e.inverse ⋙ P.ι
  have : IsFiltered (SmallModel.{v} P.FullSubcategory) := IsFiltered.of_equivalence e
  let ι : (G ⋙ CostructuredArrow.proj _ _) ⋙ Ind.constDiagram C J ⟶ (Functor.const _).obj φ :=
    { app := fun i ↦ (G.obj i).hom
      naturality := fun i i' t ↦
        (CostructuredArrow.w (G.map t)).trans (Category.comp_id _).symm }
  refine ⟨SmallModel.{v} P.FullSubcategory, inferInstance, inferInstance, _, ι, ?_⟩
  refine ⟨evaluationJointlyReflectsColimits _ fun j ↦ ?_⟩
  have : (G ⋙ DiagramsOver.eval φ j).Final :=
    inferInstanceAs ((e.inverse ⋙ (P.ι ⋙ DiagramsOver.eval φ j)).Final)
  refine IsColimit.ofIsoColimit ((Functor.Final.isColimitWhiskerEquiv
    (G ⋙ DiagramsOver.eval φ j) _).symm ((Ind.yoneda (C := C)).denseAt (φ.obj j)))
    (Cocone.ext (Iso.refl _) fun i ↦ ?_)
  refine (Category.comp_id _).trans ?_
  exact Category.id_comp _

/-- I.8.8.3, the converse, for `J` finite, with I.8.8.4 a): then the category `Hom(J, C)_{/φ}` is
also cofinally small. (SGA: `J` equivalent to a finite category.) -/
theorem isFiltered_diagramsOver [FinCategory J] (h : Ind.IsIndexed φ) :
    IsFiltered (DiagramsOver φ) ∧ FinallySmall.{v} (DiagramsOver φ) ∧
      ∀ j, (DiagramsOver.eval φ j).Final := by
  obtain ⟨I, _, _, K, ι, ⟨hι⟩⟩ := h
  let G : I ⥤ DiagramsOver φ :=
    (Cocone.mk φ ι).toCostructuredArrow ⋙ CostructuredArrow.pre K (Ind.constDiagram C J) φ
  have hG : G.Final := final_toCostructuredArrow_of_isColimit (Ind.constDiagram C J) K hι
    Ind.isFinitelyPresentable_constDiagram
  refine ⟨IsFiltered.of_final G, FinallySmall.mk' G, fun j ↦ ?_⟩
  have hj : (G ⋙ DiagramsOver.eval φ j).Final :=
    final_toCostructuredArrow_of_isColimit Ind.yoneda (K ⋙ (evaluation J C).obj j)
      (s := ((evaluation J (Ind C)).obj j).mapCocone (Cocone.mk φ ι)) (isColimitOfPreserves _ hι)
      fun _ ↦ inferInstance
  exact Functor.final_of_final_comp G _

/-- I.8.8.3 and I.8.8.4 a), for `J` finite. -/
theorem isIndexed_iff_final [FinCategory J] : Ind.IsIndexed φ ↔
    IsFiltered (DiagramsOver φ) ∧ ∀ j, (DiagramsOver.eval φ j).Final :=
  ⟨fun h ↦ ⟨(isFiltered_diagramsOver φ h).1, (isFiltered_diagramsOver φ h).2.2⟩,
    fun ⟨_, _⟩ ↦ isIndexed_of_final φ⟩

/-- I.8.8.4 b): if `C` has finite colimits, the category `Hom(J, C)_{/φ}` is filtered for every
small `J`. -/
theorem isFiltered_diagramsOver_of_hasFiniteColimits [HasFiniteColimits C] :
    IsFiltered (DiagramsOver φ) :=
  have : PreservesFiniteColimits (Ind.constDiagram C J) :=
    ⟨fun _ _ _ ↦ ⟨fun {Φ} ↦ Ind.preservesColimit_whiskeringRight Ind.yoneda Φ⟩⟩
  have : HasFiniteColimits (DiagramsOver φ) := ⟨fun _ _ _ ↦ inferInstance⟩
  IsFiltered.of_hasFiniteColimits _

end

/-! ### 8.8.5, 8.9.7: finite categories without loops -/

section

variable {C : Type u} [Category.{v} C]

/-- I.8.8.5.1: let `J` be a finite category (here: with objects and arrows in SGA's universe) whose
objects are all in one of two full subcategories. If no arrow goes from the second one to the first
one, and both are admissible for `C`, then `J` is admissible for `C`. -/
theorem isAdmissible_of_two_subcategories {J : Type v} [SmallCategory J] [FinCategory J]
    (P Q : ObjectProperty J) (hPQ : ∀ j, P j ∨ Q j) (h : ∀ a b, P a → Q b → IsEmpty (b ⟶ a))
    (hP : Ind.IsAdmissible C P.FullSubcategory) (hQ : Ind.IsAdmissible C Q.FullSubcategory) :
    Ind.IsAdmissible C J :=
  Ind.isAdmissible_of_split P Q h hPQ hP hQ

/-- I.8.8.5: let `J` be a category that is equivalent to a finite category and rigid: every
endomorphism in `J` is an identity. Then `J` is admissible for every category `C`. -/
theorem isAdmissible_of_rigid {J : Type u'} [Category.{v'} J] {J' : Type w} [SmallCategory J']
    [FinCategory J'] (e : J' ≌ J) (hJ : ∀ (j : J) (f : j ⟶ j), f = 𝟙 j) : Ind.IsAdmissible C J :=
  Ind.isAdmissible_of_rigid e hJ

variable {J : Type w} [SmallCategory J] [FinCategory J] (hJ : ∀ (j : J) (f : j ⟶ j), f = 𝟙 j)

include hJ in
/-- I.8.9.1 c), 8.9.5 b): if `C` has limits (colimits) of type `J`, for `J` finite and rigid, so
does `Ind C`. -/
theorem ind_hasLimitsOfShape_of_rigid : (HasLimitsOfShape J C → HasLimitsOfShape J (Ind C)) ∧
    (HasColimitsOfShape J C → HasColimitsOfShape J (Ind C)) :=
  ⟨fun _ ↦ Ind.hasLimitsOfShape_of_isAdmissible (Ind.isAdmissible_of_rigid .refl hJ),
    fun _ ↦ Ind.hasColimitsOfShape_of_isAdmissible (Ind.isAdmissible_of_rigid .refl hJ)⟩

variable {C' : Type u''} [Category.{v} C'] (f : C ⥤ C')

include hJ in
/-- I.8.9.7: if `C` has limits (colimits) of type `J`, for `J` finite and rigid, and `f` commutes
with them, then so does `Ind(f)`. -/
theorem indMap_preservesLimitsOfShape_of_rigid :
    (∀ [HasLimitsOfShape J C] [PreservesLimitsOfShape J f], PreservesLimitsOfShape J (Ind.map f)) ∧
      (∀ [HasColimitsOfShape J C] [PreservesColimitsOfShape J f],
        PreservesColimitsOfShape J (Ind.map f)) :=
  ⟨Ind.preservesLimitsOfShape_map (Ind.isAdmissible_of_rigid .refl hJ) f,
    Ind.preservesColimitsOfShape_map (Ind.isAdmissible_of_rigid .refl hJ) f⟩

end

end SGA.SGA4.ExposeI
