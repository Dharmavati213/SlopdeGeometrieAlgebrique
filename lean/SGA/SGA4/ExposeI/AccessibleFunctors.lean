/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# SGA 4 I 9.1–9.2: large ordered sets, the conditions `L_π`, accessible functors

* 9.1 a): a preordered set `I` is *large compared to* a cardinal `π` if it is filtered and every
  subset of cardinality `≤ π` has an upper bound (`IsLargeComparedTo`).
* 9.1.1: for `π ≥ 2` the second condition implies the first (`isLargeComparedTo_iff_of_two_le`);
  for finite `π`, large compared to `π` means filtered (`isLargeComparedTo_iff_of_finite`); and
  large compared to `π'` implies large compared to `π ≤ π'` (`IsLargeComparedTo.mono`).
* 9.1 b): a category satisfies `L_π` if it has colimits indexed by the small ordered sets large
  compared to `π` (`SatisfiesL`); 9.1.2: `L_π` implies `L_π'` for `π ≤ π'` (`SatisfiesL.mono`).
* 9.2: a functor is `κ`-preaccessible (resp. `κ`-accessible) if its source satisfies `L_κ` and, for
  every small ordered set `I` large compared to `κ`, the canonical map `colim f(Xᵢ) → f(colim Xᵢ)`
  is a monomorphism (resp. `f` preserves these colimits) (`IsPreaccessibleFor`, `IsAccessibleFor`;
  SGA writes `Π`); accessible implies preaccessible.
* 9.2.1: a functor that preserves small filtered colimits is `κ`-accessible as soon as its source
  satisfies `L_κ` (`isAccessible_of_preservesFilteredColimits`).
* 9.6 (i): colimits of `κ`-accessible functors are `κ`-accessible (`isAccessibleFor_colimit`); 9.7 for
  colimits, with "accessible" = `κ`-accessible for some `κ` (`IsAccessibleFunctor`,
  `isAccessibleFunctor_colimit`).
* 9.3, 9.3.1, 9.4: accessible objects (`IsAccessibleObject`), the subcategory `E_κ`
  (`accessibleObjects`), accessible categories (`IsAccessibleCategory`, "generating" read as
  separating).
* 9.5: a functor with a left adjoint, whose source has only accessible objects and whose target
  has a conservative family of accessible objects, is accessible (`isAccessibleFor_of_adjunction`;
  one cardinal throughout, where SGA lets each object have its own).

"Filtered" for a preordered set is "nonempty and directed". Small ordered sets are taken in the
universe `w` of the index types.
-/

universe w v v' u u'

open CategoryTheory Limits Cardinal

namespace SGA.SGA4.ExposeI

/-- **I.9.1 a)**: the preordered set `I` is large compared to the cardinal `π`: it is filtered, and
every subset of cardinality at most `π` has an upper bound. -/
def IsLargeComparedTo (I : Type w) [Preorder I] (π : Cardinal.{w}) : Prop :=
  (Nonempty I ∧ IsDirected I (· ≤ ·)) ∧ ∀ s : Set I, #s ≤ π → BddAbove s

/-- **I.9.1.1**: large compared to `π'` implies large compared to `π ≤ π'`. -/
theorem IsLargeComparedTo.mono {I : Type w} [Preorder I] {π π' : Cardinal.{w}}
    (h : IsLargeComparedTo I π') (hle : π ≤ π') : IsLargeComparedTo I π :=
  ⟨h.1, fun s hs ↦ h.2 s (hs.trans hle)⟩

/-- **I.9.1.1**: for `π ≥ 2`, `I` is large compared to `π` as soon as every subset of cardinality at
most `π` has an upper bound; filteredness follows. -/
theorem isLargeComparedTo_iff_of_two_le {I : Type w} [Preorder I] {π : Cardinal.{w}}
    (hπ : 2 ≤ π) : IsLargeComparedTo I π ↔ ∀ s : Set I, #s ≤ π → BddAbove s := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ⟨fun a b ↦ ?_⟩⟩, h⟩⟩
  · obtain ⟨c, -⟩ := h ∅ (by simp)
    exact ⟨c⟩
  · have h2 : #({a, b} : Set I) ≤ π := by
      rw [Set.insert_eq]
      refine (Cardinal.mk_union_le _ _).trans ?_
      rw [Cardinal.mk_singleton, Cardinal.mk_singleton, one_add_one_eq_two]
      exact hπ
    obtain ⟨c, hc⟩ := h {a, b} h2
    exact ⟨c, hc (by simp), hc (by simp)⟩

/-- **I.9.1.1**: for a finite cardinal `π`, `I` is large compared to `π` if and only if it is
filtered. -/
theorem isLargeComparedTo_iff_of_finite {I : Type w} [Preorder I] {π : Cardinal.{w}}
    (hπ : π < ℵ₀) : IsLargeComparedTo I π ↔ Nonempty I ∧ IsDirected I (· ≤ ·) := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s hs ↦ ?_⟩⟩
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp (hs.trans_lt hπ)
  obtain ⟨hne, hdir⟩ := h
  exact (Set.toFinite s).bddAbove

variable (E : Type u) [Category.{v} E]

/-- **I.9.1 b)**: the category `E` satisfies `L_π` if it has colimits indexed by every small
ordered set large compared to `π`. -/
def SatisfiesL (π : Cardinal.{w}) : Prop :=
  ∀ (I : Type w) [PartialOrder I], IsLargeComparedTo I π → HasColimitsOfShape I E

variable {E}

/-- **I.9.1.2**: `L_π` implies `L_π'` for `π ≤ π'`. -/
theorem SatisfiesL.mono {π π' : Cardinal.{w}} (h : SatisfiesL E π) (hle : π ≤ π') :
    SatisfiesL E π' :=
  fun I _ hI ↦ h I (hI.mono hle)

variable {F : Type u'} [Category.{v'} F]

/-- **I.9.2**: `f` is `κ`-preaccessible: its source satisfies `L_κ`, and for every small ordered
set `I` large compared to `κ` and every diagram `X` of type `I`, the canonical map
`colim f(Xᵢ) → f(colim Xᵢ)` is a monomorphism (SGA writes `Π` for `κ`). -/
def IsPreaccessibleFor (f : E ⥤ F) (κ : Cardinal.{w}) : Prop :=
  SatisfiesL E κ ∧ ∀ (I : Type w) [PartialOrder I], IsLargeComparedTo I κ →
    ∀ (X : I ⥤ E) [HasColimit X] [HasColimit (X ⋙ f)], Mono (colimit.post X f)

/-- **I.9.2**: `f` is `κ`-accessible: its source satisfies `L_κ`, and `f` preserves colimits indexed
by every small ordered set large compared to `κ`. -/
def IsAccessibleFor (f : E ⥤ F) (κ : Cardinal.{w}) : Prop :=
  SatisfiesL E κ ∧ ∀ (I : Type w) [PartialOrder I], IsLargeComparedTo I κ →
    PreservesColimitsOfShape I f


/-- `κ`-accessibility is inherited by larger cardinals (9.1.1, 9.1.2). -/
theorem IsAccessibleFor.mono {f : E ⥤ F} {κ κ' : Cardinal.{w}} (h : IsAccessibleFor f κ)
    (hle : κ ≤ κ') : IsAccessibleFor f κ' :=
  ⟨h.1.mono hle, fun I _ hI ↦ h.2 I (hI.mono hle)⟩

/-- **I.9.2**: `f` is accessible if it is `κ`-accessible for some cardinal `κ`. -/
def IsAccessibleFunctor (f : E ⥤ F) : Prop := ∃ κ : Cardinal.{w}, IsAccessibleFor f κ

/-- `κ`-accessibility is invariant under isomorphism of functors. -/
theorem IsAccessibleFor.of_iso {f g : E ⥤ F} {κ : Cardinal.{w}} (e : f ≅ g)
    (h : IsAccessibleFor f κ) : IsAccessibleFor g κ :=
  ⟨h.1, fun I _ hI ↦ by
    have := h.2 I hI
    exact preservesColimitsOfShape_of_natIso e⟩

/-- An ordered set large compared to some cardinal is a filtered category. -/
lemma IsLargeComparedTo.isFiltered {I : Type w} [PartialOrder I] {κ : Cardinal.{w}}
    (h : IsLargeComparedTo I κ) : IsFiltered I := by
  obtain ⟨⟨hne, hdir⟩, -⟩ := h
  infer_instance

/-- **I.9.2.1**: a functor that preserves small filtered colimits is `κ`-accessible as soon as its
source satisfies `L_κ`. -/
theorem isAccessible_of_preservesFilteredColimits (f : E ⥤ F) [PreservesFilteredColimitsOfSize.{w, w} f]
    {κ : Cardinal.{w}} (hE : SatisfiesL E κ) : IsAccessibleFor f κ :=
  ⟨hE, fun I _ hI ↦ by
    have := hI.isFiltered
    infer_instance⟩

/-- **I.9.2**: an accessible functor is preaccessible. -/
theorem IsAccessibleFor.isPreaccessibleFor {f : E ⥤ F} {κ : Cardinal.{w}} (h : IsAccessibleFor f κ) :
    IsPreaccessibleFor f κ :=
  ⟨h.1, fun I _ hI X _ _ ↦ by
    have := h.2 I hI
    have : IsIso (colimit.post X f) := inferInstance
    infer_instance⟩



/-- **I.9.6 (i)**: a colimit (computed in `F`) of `κ`-accessible functors `E ⥤ F` is `κ`-accessible. -/
theorem isAccessibleFor_colimit {K : Type w} [SmallCategory K] [HasColimitsOfShape K F]
    (D : K ⥤ E ⥤ F) {κ : Cardinal.{w}} (hE : SatisfiesL E κ) (hD : ∀ k, IsAccessibleFor (D.obj k) κ) :
    IsAccessibleFor (colimit D) κ := by
  refine ⟨hE, fun I _ hI ↦ ?_⟩
  have (k : K) : PreservesColimitsOfShape I (D.flip ⋙ (evaluation K F).obj k) := (hD k).2 I hI
  have : PreservesColimitsOfShape I D.flip := preservesColimitsOfShape_of_evaluation _ _ this
  exact preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim D).symm


/-- **I.9.7** for colimits: a small colimit (computed in `F`) of accessible functors `E ⥤ F` is
accessible, if the source satisfies some `L_κ` (automatic when the diagram is not empty). -/
theorem isAccessibleFunctor_colimit {K : Type w} [SmallCategory K] [HasColimitsOfShape K F]
    (D : K ⥤ E ⥤ F) {κ₀ : Cardinal.{w}} (hE : SatisfiesL E κ₀)
    (hD : ∀ k, IsAccessibleFunctor.{w} (D.obj k)) : IsAccessibleFunctor.{w} (colimit D) := by
  choose κ hκ using hD
  have hb : BddAbove (Set.range κ) := Cardinal.bddAbove_of_small
  refine ⟨max κ₀ (⨆ k, κ k), isAccessibleFor_colimit D (hE.mono (le_max_left _ _)) fun k ↦
    (hκ k).mono ((le_ciSup hb k).trans (le_max_right _ _))⟩

section Objects

open Opposite

variable (C : Type u) [Category.{w} C]

/-- **I.9.3**: `X` is a `κ`-accessible object if the functor `Hom(X, -)` it represents is
`κ`-accessible. -/
def IsAccessibleObject {C : Type u} [Category.{w} C] (X : C) (κ : Cardinal.{w}) : Prop :=
  IsAccessibleFor (coyoneda.obj (op X)) κ

/-- **I.9.3.1**: the full subcategory `E_κ` of the `κ`-accessible objects. -/
def accessibleObjects (κ : Cardinal.{w}) : ObjectProperty C := fun X ↦ IsAccessibleObject X κ

/-- **I.9.4**: `C` is a `κ`-accessible category if it has a small generating (separating) family of
`κ`-accessible objects. -/
def IsAccessibleCategory (κ : Cardinal.{w}) : Prop :=
  ∃ S : Set C, Small.{w} S ∧ ObjectProperty.IsSeparating (fun X ↦ X ∈ S) ∧
    ∀ X ∈ S, IsAccessibleObject X κ

variable {C} {D : Type u'} [Category.{w} D]

/-- **I.9.5**: let `f : C ⥤ D` have a left adjoint `L`, with every object of `C` `κ`-accessible,
and let `D` satisfy `L_κ` and have a family of `κ`-accessible objects `Gᵢ` whose functors
`Hom(Gᵢ, -)` are jointly conservative. Then `f` is `κ`-accessible. (SGA: "`D` accessible"; the
proof uses a conservative family of accessible representable functors.) -/
theorem isAccessibleFor_of_adjunction {L : D ⥤ C} {f : C ⥤ D} (adj : L ⊣ f) {κ : Cardinal.{w}}
    (hC : SatisfiesL C κ) (hD : SatisfiesL D κ) (hobj : ∀ X : C, IsAccessibleObject X κ)
    {ι : Type*} (G : ι → D) (hG : ∀ i, IsAccessibleObject (G i) κ)
    (hcons : ∀ {A B : D} (φ : A ⟶ B), (∀ i, IsIso ((coyoneda.obj (op (G i))).map φ)) → IsIso φ) :
    IsAccessibleFor f κ := by
  refine ⟨hC, fun I _ hI ↦ ⟨fun {X} ↦ ?_⟩⟩
  have := hC I hI
  have := hD I hI
  have : IsIso (colimit.post X f) := by
    refine hcons _ fun i ↦ ?_
    let h := coyoneda.obj (op (G i))
    have : PreservesColimitsOfShape I h := (hG i).2 I hI
    have : PreservesColimitsOfShape I ((L.op ⋙ coyoneda).obj (op (G i))) := (hobj _).2 I hI
    have : PreservesColimitsOfShape I (f ⋙ h) :=
      preservesColimitsOfShape_of_natIso ((adj.compCoyonedaIso).app (op (G i)))
    have e := colimit.post_post X f h
    have e' : h.map (colimit.post X f) =
        inv (colimit.post (X ⋙ f) h) ≫ colimit.post X (f ⋙ h) := by
      rw [← e, IsIso.inv_hom_id_assoc]
    rw [e']
    infer_instance
  exact preservesColimit_of_isIso_post f X

end Objects

end SGA.SGA4.ExposeI
