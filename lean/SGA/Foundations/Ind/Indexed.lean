/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.FullSubcategory
import SGA.Foundations.Ind.Extension
import SGA.Foundations.Ind.PreservesColimits

/-!
# Diagrams of ind-objects with one index category, and the exactness of `Ind(f)`

A functor `φ : J ⥤ Ind C` is *indexed* by a small filtered category `I` if it comes from a functor
`Φ : J ⥤ I ⥤ C`, that is, `φ(j) = “colim”_i Φ(j, i)`. The category `J` is *admissible* for `C` if
every functor `J ⥤ Ind C` can be indexed.

## Main results

* `Ind.isAdmissible_discrete`, `Ind.isAdmissible_walkingParallelPair`: small discrete categories and
  the parallel pair are admissible.
* `Ind.hasLimit_of_indexed`, `Ind.limitIso`, `Ind.hasColimit_of_indexed`, `Ind.colimitIso`: finite
  limits and colimits of indexed diagrams are computed at each index.
* `Ind.preservesLimitsOfShape_map`, `Ind.preservesColimitsOfShape_map`: if `f` commutes with
  limits (colimits) of a finite admissible shape, so does `Ind(f)`.
* `Ind.preservesFiniteLimits_map`, `Ind.preservesFiniteColimits_map`, `Ind.preservesColimits_map`.
-/

universe w v u v' u' v'' u''

namespace CategoryTheory

open Limits Opposite

namespace Ind

variable {C : Type u} [Category.{v} C] (J : Type u') [Category.{v'} J]

variable (C) in
/-- `J` is admissible for `C` if every functor `J ⥤ Ind C` comes from a functor `J ⥤ I ⥤ C` with `I`
small and filtered. -/
def IsAdmissible : Prop :=
  ∀ φ : J ⥤ Ind C, ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I) (Φ : J ⥤ I ⥤ C),
    Nonempty (Φ ⋙ Ind.lim I ≅ φ)

variable {J} in
theorem IsAdmissible.of_equivalence {J' : Type u''} [Category.{v''} J'] (e : J ≌ J')
    (h : IsAdmissible C J) : IsAdmissible C J' := by
  intro φ
  obtain ⟨I, _, _, Φ, ⟨α⟩⟩ := h (e.functor ⋙ φ)
  exact ⟨I, inferInstance, inferInstance, e.inverse ⋙ Φ,
    ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse α ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso φ ≪≫ φ.leftUnitor⟩⟩

/-- A small discrete category is admissible for every category. -/
theorem isAdmissible_discrete (α : Type v) : IsAdmissible C (Discrete α) := by
  intro F
  let I : α → Type v := fun s => (F.obj ⟨s⟩).presentation.I
  let G : ∀ s, I s ⥤ C := fun s => (F.obj ⟨s⟩).presentation.F
  refine ⟨∀ s, I s, inferInstance, inferInstance, Discrete.functor (fun s => Pi.eval I s ⋙ G s),
    ⟨Discrete.natIso (fun s => ?_)⟩⟩
  refine (Functor.Final.colimitIso (Pi.eval I s.as) (G s.as ⋙ Ind.yoneda)) ≪≫ ?_
  exact Ind.colimitPresentationCompYoneda _

/-- The parallel pair is admissible for every category. -/
theorem isAdmissible_walkingParallelPair : IsAdmissible C WalkingParallelPair := by
  intro F
  obtain ⟨P⟩ := nonempty_indParallelPairPresentation (F.obj WalkingParallelPair.zero).2
    (F.obj WalkingParallelPair.one).2 (Ind.inclusion _ |>.map <| F.map WalkingParallelPairHom.left)
    (Ind.inclusion _ |>.map <| F.map WalkingParallelPairHom.right)
  have := P.ℐ
  exact ⟨P.I, P.ℐ, P.hI, parallelPair P.φ P.ψ,
    ⟨(diagramIsoParallelPair F ≪≫ P.parallelPairIsoParallelPairCompIndYoneda).symm⟩⟩

/-- A category with one object and its identity is admissible. -/
theorem isAdmissible_punit : IsAdmissible C (Discrete PUnit.{w + 1}) :=
  (isAdmissible_discrete PUnit.{v + 1}).of_equivalence
    (Discrete.equivalence (Equiv.punitEquivPUnit))

/-! ### `Ind(f)` on an indexed object -/

/-- `Ind(f)(“colim” X_i) = “colim” f(X_i)`. -/
noncomputable def limCompMap {D : Type u''} [Category.{v} D] (f : C ⥤ D) (I : Type v)
    [SmallCategory I] [IsFiltered I] :
    Ind.lim I ⋙ map f ≅ (Functor.whiskeringRight I C D).obj f ⋙ Ind.lim I :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((Functor.whiskeringRight I C (Ind C)).obj Ind.yoneda)
      (preservesColimitNatIso (map f)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.whiskeringRightObjCompIso Ind.yoneda (map f) ≪≫
      (Functor.whiskeringRight I C (Ind D)).mapIso (mapIso f) ≪≫
      (Functor.whiskeringRightObjCompIso f Ind.yoneda).symm) colim ≪≫
    Functor.associator _ _ _

/-- The extension of `f` sends `“colim” X_i` to `colim f(X_i)`. -/
noncomputable def limCompExtend {E : Type u''} [Category.{v''} E]
    [HasFilteredColimitsOfSize.{v, v} E] (f : C ⥤ E) (I : Type v) [SmallCategory I] [IsFiltered I] :
    Ind.lim I ⋙ extend f ≅ (Functor.whiskeringRight I C E).obj f ⋙ colim :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((Functor.whiskeringRight I C (Ind C)).obj Ind.yoneda)
      (preservesColimitNatIso (extend f)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.whiskeringRightObjCompIso Ind.yoneda (extend f) ≪≫
      (Functor.whiskeringRight I C E).mapIso (extendIso f)) colim

/-! ### Limits and colimits of indexed diagrams -/

section

variable {J : Type w} [SmallCategory J] {I : Type v} [SmallCategory I]

theorem preservesLimit_whiskeringRight {D : Type u''} [Category.{v''} D] (f : C ⥤ D) (Φ : J ⥤ I ⥤ C)
    [∀ i, HasLimit (Φ.flip.obj i)] [∀ i, PreservesLimit (Φ.flip.obj i) f] :
    PreservesLimit Φ ((Functor.whiskeringRight I C D).obj f) :=
  preservesLimit_of_preserves_limit_cone (limit.isLimit Φ)
    (evaluationJointlyReflectsLimits _ fun i ↦
      have : PreservesLimit (Φ ⋙ (evaluation I C).obj i) f :=
        inferInstanceAs (PreservesLimit (Φ.flip.obj i) f)
      isLimitOfPreserves f (isLimitOfPreserves ((evaluation I C).obj i) (limit.isLimit Φ)))

theorem preservesColimit_whiskeringRight {D : Type u''} [Category.{v''} D] (f : C ⥤ D)
    (Φ : J ⥤ I ⥤ C) [∀ i, HasColimit (Φ.flip.obj i)] [∀ i, PreservesColimit (Φ.flip.obj i) f] :
    PreservesColimit Φ ((Functor.whiskeringRight I C D).obj f) :=
  preservesColimit_of_preserves_colimit_cocone (colimit.isColimit Φ)
    (evaluationJointlyReflectsColimits _ fun i ↦
      have : PreservesColimit (Φ ⋙ (evaluation I C).obj i) f :=
        inferInstanceAs (PreservesColimit (Φ.flip.obj i) f)
      isColimitOfPreserves f (isColimitOfPreserves ((evaluation I C).obj i) (colimit.isColimit Φ)))

variable [IsFiltered I] [FinCategory J] (Φ : J ⥤ I ⥤ C)

/-- The functor `(X_i) ↦ “colim” X_i` commutes with every finite limit that is computed at each
index. -/
instance preservesLimit_lim [∀ i, HasLimit (Φ.flip.obj i)] : PreservesLimit Φ (Ind.lim I) := by
  have : PreservesLimit Φ ((Functor.whiskeringRight I C (Cᵒᵖ ⥤ Type v)).obj
      CategoryTheory.yoneda ⋙ colim) := by
    have := preservesLimit_whiskeringRight CategoryTheory.yoneda Φ
    infer_instance
  have : PreservesLimit Φ (Ind.lim I ⋙ Ind.inclusion C) :=
    preservesLimit_of_natIso _ Ind.limCompInclusion.symm
  exact preservesLimit_of_reflects_of_preserves (Ind.lim I) (Ind.inclusion C)

/-- The functor `(X_i) ↦ “colim” X_i` commutes with every finite colimit that is computed at each
index. -/
instance preservesColimit_lim [∀ i, HasColimit (Φ.flip.obj i)] :
    PreservesColimit Φ (Ind.lim I) := by
  have := preservesColimit_whiskeringRight (Ind.yoneda (C := C)) Φ
  exact inferInstanceAs (PreservesColimit Φ
    ((Functor.whiskeringRight I C (Ind C)).obj Ind.yoneda ⋙ colim))

variable {Φ} {φ : J ⥤ Ind C} (e : Φ ⋙ Ind.lim I ≅ φ)

include e in
theorem hasLimit_of_indexed [∀ i, HasLimit (Φ.flip.obj i)] : HasLimit φ :=
  hasLimit_of_iso e

include e in
theorem hasColimit_of_indexed [∀ i, HasColimit (Φ.flip.obj i)] : HasColimit φ :=
  hasColimit_of_iso e.symm

/-- The limit of an indexed diagram is `“colim”_i lim_j Φ(j, i)`. -/
noncomputable def limitIso [∀ i, HasLimit (Φ.flip.obj i)] [HasLimit φ] :
    limit φ ≅ (Ind.lim I).obj (limit Φ) :=
  (HasLimit.isoOfNatIso e).symm ≪≫ (preservesLimitIso (Ind.lim I) Φ).symm

/-- The colimit of an indexed diagram is `“colim”_i colim_j Φ(j, i)`. -/
noncomputable def colimitIso [∀ i, HasColimit (Φ.flip.obj i)] [HasColimit φ] :
    colimit φ ≅ (Ind.lim I).obj (colimit Φ) :=
  HasColimit.isoOfNatIso e.symm ≪≫ (preservesColimitIso (Ind.lim I) Φ).symm

variable {D : Type u'} [Category.{v} D] (f : C ⥤ D)

include e in
theorem preservesLimit_map_of_indexed [∀ i, HasLimit (Φ.flip.obj i)]
    [∀ i, PreservesLimit (Φ.flip.obj i) f] : PreservesLimit φ (map f) := by
  have h₁ := preservesLimit_whiskeringRight f Φ
  have h₂ (i : I) : HasLimit ((Φ ⋙ (Functor.whiskeringRight I C D).obj f).flip.obj i) :=
    hasLimit_of_iso (F := Φ.flip.obj i ⋙ f) (Iso.refl _)
  have h₃ : PreservesLimit Φ ((Functor.whiskeringRight I C D).obj f ⋙ Ind.lim I) := inferInstance
  have h₄ : PreservesLimit Φ (Ind.lim I ⋙ map f) :=
    preservesLimit_of_natIso _ (limCompMap f I).symm
  have h₅ : PreservesLimit (Φ ⋙ Ind.lim I) (map f) :=
    preservesLimit_of_preserves_limit_cone (isLimitOfPreserves (Ind.lim I) (limit.isLimit Φ))
      (isLimitOfPreserves (Ind.lim I ⋙ map f) (limit.isLimit Φ))
  exact preservesLimit_of_iso_diagram _ e

include e in
theorem preservesColimit_map_of_indexed [∀ i, HasColimit (Φ.flip.obj i)]
    [∀ i, PreservesColimit (Φ.flip.obj i) f] : PreservesColimit φ (map f) := by
  have h₁ := preservesColimit_whiskeringRight f Φ
  have h₂ (i : I) : HasColimit ((Φ ⋙ (Functor.whiskeringRight I C D).obj f).flip.obj i) :=
    hasColimit_of_iso (G := Φ.flip.obj i ⋙ f) (Iso.refl _)
  have h₃ : PreservesColimit Φ ((Functor.whiskeringRight I C D).obj f ⋙ Ind.lim I) := inferInstance
  have h₄ : PreservesColimit Φ (Ind.lim I ⋙ map f) :=
    preservesColimit_of_natIso _ (limCompMap f I).symm
  have h₅ : PreservesColimit (Φ ⋙ Ind.lim I) (map f) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves (Ind.lim I) (colimit.isColimit Φ))
      (isColimitOfPreserves (Ind.lim I ⋙ map f) (colimit.isColimit Φ))
  exact preservesColimit_of_iso_diagram _ e

end

section

variable {J : Type w} [SmallCategory J] [FinCategory J] (hJ : IsAdmissible C J)
  {D : Type u'} [Category.{v} D] (f : C ⥤ D)

include hJ

theorem hasLimitsOfShape_of_isAdmissible [HasLimitsOfShape J C] : HasLimitsOfShape J (Ind C) :=
  ⟨fun φ ↦ by
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := hJ φ
    exact hasLimit_of_indexed e⟩

theorem hasColimitsOfShape_of_isAdmissible [HasColimitsOfShape J C] :
    HasColimitsOfShape J (Ind C) :=
  ⟨fun φ ↦ by
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := hJ φ
    exact hasColimit_of_indexed e⟩

/-- If `C` has limits of a finite admissible shape `J` and `f` commutes with them, then `Ind(f)`
commutes with limits of shape `J`. -/
theorem preservesLimitsOfShape_map [HasLimitsOfShape J C] [PreservesLimitsOfShape J f] :
    PreservesLimitsOfShape J (map f) :=
  ⟨fun {φ} ↦ by
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := hJ φ
    exact preservesLimit_map_of_indexed e f⟩

/-- If `C` has colimits of a finite admissible shape `J` and `f` commutes with them, then `Ind(f)`
commutes with colimits of shape `J`. -/
theorem preservesColimitsOfShape_map [HasColimitsOfShape J C] [PreservesColimitsOfShape J f] :
    PreservesColimitsOfShape J (map f) :=
  ⟨fun {φ} ↦ by
    obtain ⟨I, _, _, Φ, ⟨e⟩⟩ := hJ φ
    exact preservesColimit_map_of_indexed e f⟩

end

section

variable {D : Type u'} [Category.{v} D] (f : C ⥤ D)

theorem isAdmissible_fin (n : ℕ) : IsAdmissible C (Discrete (Fin n)) :=
  (isAdmissible_discrete (ULift.{v} (Fin n))).of_equivalence (Discrete.equivalence Equiv.ulift)

/-- If `C` has finite limits and `f` is left exact, then `Ind(f)` is left exact. -/
instance preservesFiniteLimits_map [HasFiniteLimits C] [PreservesFiniteLimits f] :
    PreservesFiniteLimits (map f) := by
  have : PreservesLimitsOfShape WalkingParallelPair (map f) :=
    preservesLimitsOfShape_map isAdmissible_walkingParallelPair f
  have : PreservesFiniteProducts (map f) :=
    ⟨fun n ↦ preservesLimitsOfShape_map (isAdmissible_fin n) f⟩
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (map f)

/-- If `C` has finite colimits and `f` is right exact, then `Ind(f)` is right exact. -/
instance preservesFiniteColimits_map [HasFiniteColimits C] [PreservesFiniteColimits f] :
    PreservesFiniteColimits (map f) := by
  have : PreservesColimitsOfShape WalkingParallelPair (map f) :=
    preservesColimitsOfShape_map isAdmissible_walkingParallelPair f
  have : PreservesFiniteCoproducts (map f) :=
    ⟨fun n ↦ preservesColimitsOfShape_map (isAdmissible_fin n) f⟩
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts (map f)

/-- If `C` has finite colimits and `f` is right exact, then `Ind(f)` commutes with all small
colimits. -/
instance preservesColimits_map [HasFiniteColimits C] [PreservesFiniteColimits f] :
    PreservesColimitsOfSize.{v, v} (map f) :=
  preservesColimitsOfSize_of_finite_and_filtered (map f)

end

end Ind

end CategoryTheory
