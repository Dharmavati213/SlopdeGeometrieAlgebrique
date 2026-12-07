/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Ind.FullyFaithful
import SGA.Foundations.Ind.Indexed

/-!
# Ind-objects of a category of diagrams

Let `J` be a finite category.

* `isFinitelyPresentable_functor`: a diagram `J ⥤ E` of finitely presentable objects is finitely
  presentable in `J ⥤ E`.
* `Ind.diagramFunctor`: the functor `Ind (J ⥤ C) ⥤ (J ⥤ Ind C)`. It is fully faithful. It is an
  equivalence if and only if `J` is admissible for `C`.
-/

universe w v u v' u' v'' u''

namespace CategoryTheory

open Limits Opposite

section

variable {J : Type u'} [SmallCategory J] [FinCategory J] {E : Type u} [Category.{v} E]
  [HasFilteredColimitsOfSize.{w, w} E]

theorem isFinitelyPresentable_functor (X : J ⥤ E) [∀ j, IsFinitelyPresentable.{w} (X.obj j)] :
    IsFinitelyPresentable.{w} X := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  classical
  refine ⟨fun I _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  have hev (j : J) : IsColimit (((evaluation J E).obj j).mapCocone c) := isColimitOfPreserves _ hc
  refine Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ ?_) (fun i a b h ↦ ?_)
  · change X ⟶ c.pt at a
    choose i p hp using fun j ↦ IsFinitelyPresentable.exists_hom_of_isColimit (hev j) (a.app j)
    obtain ⟨i₀, hi₀⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
    have s (j : J) : i j ⟶ i₀ := (hi₀ (Finset.mem_image_of_mem i (Finset.mem_univ j))).some
    obtain ⟨q, hq⟩ : ∃ q : ∀ j : J, X.obj j ⟶ (K.obj i₀).obj j,
        ∀ j, q j ≫ (c.ι.app i₀).app j = a.app j := by
      refine ⟨fun j ↦ p j ≫ (K.map (s j)).app j, fun j ↦ ?_⟩
      have := congr_app (c.w (s j)) j
      rw [NatTrans.comp_app] at this
      rw [Category.assoc, this]
      exact hp j
    have key (u : Arrow J) : ∃ (k : I) (t : i₀ ⟶ k),
        (q u.left ≫ (K.obj i₀).map u.hom) ≫ (K.map t).app u.right =
          (X.map u.hom ≫ q u.right) ≫ (K.map t).app u.right := by
      obtain ⟨k, t, t', ht⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (hev u.right)
        (i := i₀) (j := i₀) (q u.left ≫ (K.obj i₀).map u.hom) (X.map u.hom ≫ q u.right) (by
          change (q u.left ≫ (K.obj i₀).map u.hom) ≫ (c.ι.app i₀).app u.right =
            (X.map u.hom ≫ q u.right) ≫ (c.ι.app i₀).app u.right
          rw [Category.assoc, Category.assoc, hq, NatTrans.naturality, ← Category.assoc, hq]
          exact (a.naturality u.hom).symm)
      refine ⟨IsFiltered.coeq t t', t ≫ IsFiltered.coeqHom t t', ?_⟩
      have h₁ : K.map (t ≫ IsFiltered.coeqHom t t') =
          K.map t' ≫ K.map (IsFiltered.coeqHom t t') := by
        rw [IsFiltered.coeq_condition, K.map_comp]
      conv_rhs => rw [h₁]
      rw [K.map_comp, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (K.map (IsFiltered.coeqHom t t')).app u.right) ht
    choose k t ht using key
    have : Finite (Arrow J) := inferInstance
    obtain ⟨l, r, z, hz⟩ := IsFiltered.wideSpan t
    let b : X ⟶ K.obj l :=
      { app := fun j ↦ q j ≫ (K.map r).app j
        naturality := fun j j' u ↦ by
          have h₁ := ht (Arrow.mk u)
          have h₂ := hz (Arrow.mk u)
          have h₃ : X.map u ≫ q j' ≫ (K.map r).app j' =
              (q j ≫ (K.obj i₀).map u) ≫ (K.map r).app j' := by
            rw [← h₂, K.map_comp, NatTrans.comp_app, ← Category.assoc, ← Category.assoc,
              ← Category.assoc]
            exact congrArg (· ≫ (K.map (z (Arrow.mk u))).app j') h₁.symm
          rw [h₃, Category.assoc, Category.assoc, NatTrans.naturality] }
    refine ⟨l, b, ?_⟩
    change a = b ≫ c.ι.app l
    ext j
    have h := congr_app (c.w r) j
    rw [NatTrans.comp_app] at h ⊢
    change a.app j = (q j ≫ (K.map r).app j) ≫ _
    rw [Category.assoc, h, hq]
  · change X ⟶ K.obj i at a b
    have h' : a ≫ c.ι.app i = b ≫ c.ι.app i := h
    have key (j : J) : ∃ (k : I) (t : i ⟶ k), a.app j ≫ (K.map t).app j =
        b.app j ≫ (K.map t).app j := by
      obtain ⟨k, t, t', ht⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (hev j)
        (i := i) (j := i) (a.app j) (b.app j) (congr_app h' j)
      refine ⟨IsFiltered.coeq t t', t ≫ IsFiltered.coeqHom t t', ?_⟩
      have h₁ : K.map (t ≫ IsFiltered.coeqHom t t') =
          K.map t' ≫ K.map (IsFiltered.coeqHom t t') := by
        rw [IsFiltered.coeq_condition, K.map_comp]
      conv_rhs => rw [h₁]
      rw [K.map_comp, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (K.map (IsFiltered.coeqHom t t')).app j) ht
    choose k t ht using key
    obtain ⟨l, r, z, hz⟩ := IsFiltered.wideSpan t
    refine ⟨l, r, ?_⟩
    change a ≫ K.map r = b ≫ K.map r
    ext j
    rw [NatTrans.comp_app, NatTrans.comp_app, ← hz j, K.map_comp, NatTrans.comp_app,
      ← Category.assoc, ← Category.assoc, ht]

end

namespace Ind

variable (C : Type u) [Category.{v} C] (J : Type v) [SmallCategory J]

/-- The functor `Ind (J ⥤ C) ⥤ (J ⥤ Ind C)`, `“colim” Φ_i ↦ (j ↦ “colim” Φ_i(j))`. -/
noncomputable def diagramFunctor : Ind (J ⥤ C) ⥤ (J ⥤ Ind C) :=
  extend ((Functor.whiskeringRight J C (Ind C)).obj Ind.yoneda)

instance : PreservesFilteredColimitsOfSize.{v, v} (diagramFunctor C J) :=
  inferInstanceAs (PreservesFilteredColimitsOfSize.{v, v}
    (extend ((Functor.whiskeringRight J C (Ind C)).obj Ind.yoneda)))

/-- The functor `Ind (J ⥤ C) ⥤ (J ⥤ Ind C)` is fully faithful for a finite category `J`. -/
theorem diagramFunctor_full_and_faithful [FinCategory J] :
    (diagramFunctor C J).Full ∧ (diagramFunctor C J).Faithful := by
  refine (extend_full_and_faithful_iff _).2 ⟨inferInstance, inferInstance, fun X ↦ ?_⟩
  have (j : J) : IsFinitelyPresentable.{v}
      ((((Functor.whiskeringRight J C (Ind C)).obj Ind.yoneda).obj X).obj j) :=
    inferInstanceAs (IsFinitelyPresentable.{v} (Ind.yoneda.obj (X.obj j)))
  have := isFinitelyPresentable_functor.{v}
    (((Functor.whiskeringRight J C (Ind C)).obj Ind.yoneda).obj X)
  infer_instance

/-- The functor `Ind (J ⥤ C) ⥤ (J ⥤ Ind C)` is essentially surjective if and only if `J` is
admissible for `C`. -/
theorem diagramFunctor_essSurj_iff : (diagramFunctor C J).EssSurj ↔ IsAdmissible C J := by
  let c := (Functor.whiskeringRight J C (Ind C)).obj Ind.yoneda
  have key (I : Type v) [SmallCategory I] [IsFiltered I] (Φ : I ⥤ J ⥤ C) :
      Nonempty ((diagramFunctor C J).obj ((Ind.lim I).obj Φ) ≅ Φ.flip ⋙ Ind.lim I) := by
    refine ⟨(limCompExtend c I).app Φ ≪≫ ?_⟩
    exact colimitIsoFlipCompColim (Φ ⋙ c)
  constructor
  · intro h φ
    obtain ⟨I, _, _, K, ι, ⟨hc⟩⟩ := exists_isColimit ((diagramFunctor C J).objPreimage φ)
    obtain ⟨e⟩ := key I K
    refine ⟨I, inferInstance, inferInstance, K.flip, ⟨e.symm ≪≫ (diagramFunctor C J).mapIso ?_ ≪≫
      (diagramFunctor C J).objObjPreimageIso φ⟩⟩
    exact (colimit.isColimit _).coconePointUniqueUpToIso hc
  · refine fun h ↦ ⟨fun φ ↦ ?_⟩
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := h φ
    obtain ⟨e'⟩ := key I Φ.flip
    exact ⟨(Ind.lim I).obj Φ.flip, ⟨e' ≪≫ e⟩⟩

end Ind

end CategoryTheory
