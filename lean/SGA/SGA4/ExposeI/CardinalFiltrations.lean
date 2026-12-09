/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.AccessibleFunctors
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# SGA 4, Exposé I, 9.12: cardinal filtrations

* `CardinalFiltration`: the definition 9.12. The subcategories `Filt^π(E)` are given for every
  cardinal `π`; the conditions only concern `π ≥ π₀`.
* `CardinalFiltration.exists_mem`: 9.12.1, every object lies in some `Filt^π(E)`.
* `setCardinalFiltration`: 9.12.2, the sets of cardinality at most `π` form a cardinal filtration
  of the category of sets, from `π₀ = ℵ₀`. Every set is the colimit of its subsets of cardinality
  at most `π` (`isColimitBoundedSubsetsCocone`), and these form an ordered set large compared to
  `π` (`isLargeComparedTo_boundedSubsets`) of cardinality at most `max #X ℵ₀ ^ π`.

* `CardinalFiltration.exists_map_filt_le_power`: 9.14, an accessible functor maps `Filt^π(E)` into
  `Filt^{π^{π₁}}(F)` for `π ≥ π₁`; `exists_map_filt_le_two_power`: 9.14.2, into `Filt^π(F)` for
  `π = 2^c`, `c ≥ π₁`.
* `CardinalFiltration.exists_filt_two_power_eq`: 9.15, two cardinal filtrations agree at the
  cardinals `2^c`, `c ≥ π₁`.

Missing: 9.13 (the filtration defined by a generating family), 9.16 on.
-/

universe w u u'

open CategoryTheory Limits Cardinal

namespace SGA.SGA4.ExposeI

/-- **I.9.12**: a cardinal filtration of `E`. It starts at an infinite cardinal `π₀`, and consists
of strictly full subcategories `Filt^π(E)`, increasing in `π ≥ π₀`, such that
a) each `Filt^π(E)` is essentially small;
b) `E` satisfies `L_{π₀}`, and `Filt^π(E)` is stable under colimits indexed by ordered sets large
compared to `π₀` of cardinality at most `π`;
c) every object is a colimit of objects of `Filt^π(E)` indexed by an ordered set large compared to
`π`, and for an object of `Filt^{π'}(E)`, `π' ≥ π`, one can take the index set of cardinality at
most `π'^π`. (SGA prints `Filt^π(E)` in the last sentence; its proof of 9.13 c) uses
`Filt^{π'}(E)`.) -/
structure CardinalFiltration (E : Type u) [Category.{w} E] where
  /-- The infinite cardinal `π₀` where the filtration starts. -/
  π₀ : Cardinal.{w}
  /-- `π₀` is infinite. -/
  aleph0_le : ℵ₀ ≤ π₀
  /-- The strictly full subcategories `Filt^π(E)`. -/
  filt : Cardinal.{w} → ObjectProperty E
  /-- The subcategories are strictly full. -/
  isClosedUnderIsomorphisms (π : Cardinal.{w}) : (filt π).IsClosedUnderIsomorphisms
  /-- The filtration is increasing. -/
  mono {π π' : Cardinal.{w}} : π₀ ≤ π → π ≤ π' → filt π ≤ filt π'
  /-- a): `Filt^π(E)` is essentially small. -/
  essentiallySmall {π : Cardinal.{w}} : π₀ ≤ π → ObjectProperty.EssentiallySmall.{w} (filt π)
  /-- b): `E` satisfies `L_{π₀}`. -/
  satisfiesL : SatisfiesL E π₀
  /-- b): `Filt^π(E)` is stable under colimits indexed by ordered sets large compared to `π₀`, of
  cardinality at most `π`. -/
  colimit_mem {π : Cardinal.{w}} : π₀ ≤ π → ∀ (I : Type w) [PartialOrder I],
    IsLargeComparedTo I π₀ → #I ≤ π → ∀ (X : I ⥤ E) [HasColimit X],
    (∀ i, filt π (X.obj i)) → filt π (colimit X)
  /-- c): every object is a colimit of objects of `Filt^π(E)`, indexed by an ordered set large
  compared to `π`. -/
  exists_isColimit {π : Cardinal.{w}} : π₀ ≤ π → ∀ X : E, ∃ (I : Type w) (_ : PartialOrder I)
    (D : I ⥤ E) (c : Cocone D), IsLargeComparedTo I π ∧ (∀ i, filt π (D.obj i)) ∧
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)
  /-- c): for an object of `Filt^{π'}(E)`, the index set can be taken of cardinality at most
  `π'^π`. -/
  exists_isColimit_card {π π' : Cardinal.{w}} : π₀ ≤ π → π ≤ π' → ∀ X : E, filt π' X →
    ∃ (I : Type w) (_ : PartialOrder I) (D : I ⥤ E) (c : Cocone D), IsLargeComparedTo I π ∧
      #I ≤ π' ^ π ∧ (∀ i, filt π (D.obj i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X)

namespace CardinalFiltration

variable {E : Type u} [Category.{w} E] (F : CardinalFiltration E)

/-- **I.9.12.1**: every object lies in some `Filt^π(E)`. -/
theorem exists_mem (X : E) : ∃ π, F.π₀ ≤ π ∧ F.filt π X := by
  obtain ⟨I, _, D, c, hI, hD, ⟨hc⟩, ⟨e⟩⟩ := F.exists_isColimit le_rfl X
  have : HasColimit D := ⟨⟨c, hc⟩⟩
  refine ⟨max F.π₀ #I, le_max_left _ _, ?_⟩
  have h := F.colimit_mem (le_max_left _ _) I hI (le_max_right _ _) D fun i ↦
    F.mono le_rfl (le_max_left _ _) _ (hD i)
  have := F.isClosedUnderIsomorphisms (max F.π₀ #I)
  exact (F.filt _).prop_of_iso ((colimit.isColimit D).coconePointUniqueUpToIso hc ≪≫ e) h

end CardinalFiltration

section Sets

/-- The sets of cardinality at most `π`. -/
def setFilt (π : Cardinal.{w}) : ObjectProperty (Type w) := fun X ↦ #X ≤ π

instance (π : Cardinal.{w}) : (setFilt π).IsClosedUnderIsomorphisms where
  of_iso e h := (mk_congr e.toEquiv).symm.le.trans h

/-- The sets of cardinality at most `π` form an essentially small category. -/
theorem setFilt_essentiallySmall (π : Cardinal.{w}) :
    ObjectProperty.EssentiallySmall.{w} (setFilt π) where
  exists_small_le' := ⟨ObjectProperty.ofObj (fun c : Set.Iic π ↦ c.1.out), inferInstance,
    fun X hX ↦ ⟨_, ObjectProperty.ofObj.mk ⟨#X, hX⟩, ⟨Cardinal.outMkEquiv.symm.toIso⟩⟩⟩

/-- A colimit of at most `π` sets of cardinality at most `π` has cardinality at most `π`. -/
theorem mk_colimit_le_of_mk_le {I : Type w} [SmallCategory I] (X : I ⥤ Type w) [HasColimit X]
    {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π) (hI : #I ≤ π) (hX : ∀ i, #(X.obj i) ≤ π) :
    #(colimit X) ≤ π := by
  have hs : Function.Surjective (fun p : Σ i, X.obj i ↦ colimit.ι X p.1 p.2) := fun x ↦ by
    obtain ⟨i, y, rfl⟩ := Types.jointly_surjective' x
    exact ⟨⟨i, y⟩, rfl⟩
  calc #(colimit X) ≤ #(Σ i, X.obj i) := mk_le_of_surjective hs
    _ = sum fun i ↦ #(X.obj i) := mk_sigma _
    _ ≤ sum fun _ : I ↦ π := sum_le_sum _ _ hX
    _ = #I * π := sum_const' _ _
    _ ≤ π * π := by gcongr
    _ = π := mul_eq_self hπ

/-- The subsets of `X` of cardinality at most `π`, ordered by inclusion. -/
abbrev BoundedSubsets (X : Type w) (π : Cardinal.{w}) := {t : Set X // #t ≤ π}

/-- The inclusions of the subsets of `X` of cardinality at most `π`. -/
def boundedSubsetsDiagram (X : Type w) (π : Cardinal.{w}) : BoundedSubsets X π ⥤ Type w where
  obj t := t.1
  map f := TypeCat.ofHom (Set.inclusion (leOfHom f))

/-- `X` is the union of its subsets of cardinality at most `π`. -/
def boundedSubsetsCocone (X : Type w) (π : Cardinal.{w}) : Cocone (boundedSubsetsDiagram X π) where
  pt := X
  ι := { app t := TypeCat.ofHom Subtype.val }

variable {X : Type w} {π : Cardinal.{w}}

/-- For `π ≥ ℵ₀`, the subsets of `X` of cardinality at most `π` form an ordered set large compared
to `π`: the union of at most `π` of them is one of them. -/
theorem isLargeComparedTo_boundedSubsets (hπ : ℵ₀ ≤ π) :
    IsLargeComparedTo (BoundedSubsets X π) π := by
  refine ⟨⟨⟨⟨∅, by simp⟩⟩, ⟨fun a b ↦ ⟨⟨a.1 ∪ b.1, ?_⟩, Set.subset_union_left,
    Set.subset_union_right⟩⟩⟩, fun s hs ↦ ?_⟩
  · exact (mk_union_le _ _).trans ((add_le_add a.2 b.2).trans (add_eq_self hπ).le)
  · refine ⟨⟨⋃ t ∈ s, t.1, ?_⟩, fun t ht ↦ Set.subset_biUnion_of_mem (u := fun t ↦ t.1) ht⟩
    calc #(⋃ t ∈ s, t.1 : Set X) ≤ #s * ⨆ t : s, #t.1.1 := mk_biUnion_le _ _
      _ ≤ π * π := by gcongr; exact ciSup_le' fun t ↦ t.1.2
      _ = π := mul_eq_self hπ

/-- For `π ≥ ℵ₀`, `X` is the colimit of its subsets of cardinality at most `π`. -/
noncomputable def isColimitBoundedSubsetsCocone (hπ : ℵ₀ ≤ π) :
    IsColimit (boundedSubsetsCocone X π) := by
  have := (isLargeComparedTo_boundedSubsets (X := X) hπ).1.2
  refine Types.FilteredColimit.isColimitOf _ _ (fun (x : X) ↦
    ⟨⟨({x} : Set X), (mk_singleton x).le.trans (one_le_aleph0.trans hπ)⟩, ⟨x, rfl⟩, rfl⟩)
    fun i j xi xj h ↦ ?_
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  exact ⟨k, homOfLE hik, homOfLE hjk, Subtype.ext h⟩

/-- **I.9.12.2**: the sets of cardinality at most `π` (`π ≥ ℵ₀`) form a cardinal filtration of the
category of sets. -/
noncomputable def setCardinalFiltration : CardinalFiltration (Type w) where
  π₀ := ℵ₀
  aleph0_le := le_rfl
  filt := setFilt
  isClosedUnderIsomorphisms _ := inferInstance
  mono _ h _ hX := hX.trans h
  essentiallySmall _ := setFilt_essentiallySmall _
  satisfiesL _ _ _ := inferInstance
  colimit_mem hπ _ _ _ hI X _ hX := mk_colimit_le_of_mk_le X hπ hI hX
  exists_isColimit {π} hπ X := ⟨BoundedSubsets X π, inferInstance, boundedSubsetsDiagram X π,
    boundedSubsetsCocone X π, isLargeComparedTo_boundedSubsets hπ, fun t ↦ t.2,
    ⟨isColimitBoundedSubsetsCocone hπ⟩, ⟨Iso.refl _⟩⟩
  exists_isColimit_card {π _} hπ hππ' X hX := ⟨BoundedSubsets X π, inferInstance,
    boundedSubsetsDiagram X π, boundedSubsetsCocone X π, isLargeComparedTo_boundedSubsets hπ,
    (mk_bounded_set_le X π).trans (power_le_power_right (max_le hX (hπ.trans hππ'))),
    fun t ↦ t.2, ⟨isColimitBoundedSubsetsCocone hπ⟩, ⟨Iso.refl _⟩⟩

end Sets

section Functors

namespace CardinalFiltration

variable {E : Type u} [Category.{w} E] {F : Type u'} [Category.{w} F]

/-- An essentially small family of objects lies in one `Filt^π(F)`: here, the image by any functor
of `Filt^c(E)`. -/
theorem exists_map_filt_le (FE : CardinalFiltration E) (FF : CardinalFiltration F) (f : E ⥤ F)
    {c : Cardinal.{w}} (hc : FE.π₀ ≤ c) :
    ∃ π₁, c ≤ π₁ ∧ FF.π₀ ≤ π₁ ∧ ∀ X, FE.filt c X → FF.filt π₁ (f.obj X) := by
  have := FE.essentiallySmall hc
  obtain ⟨Q, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le' (FE.filt c)
  have h : ∀ Y : Subtype Q, ∃ π, FF.π₀ ≤ π ∧ FF.filt π (f.obj Y.1) := fun Y ↦ FF.exists_mem _
  choose π hπ₀ hπ using h
  have hbdd : BddAbove (Set.range π) := bddAbove_of_small
  refine ⟨max c (max FF.π₀ (⨆ Y, π Y)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), fun X hX ↦ ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hQ X hX
  have := FF.isClosedUnderIsomorphisms (max c (max FF.π₀ (⨆ Y, π Y)))
  refine (FF.filt _).prop_of_iso (f.mapIso e).symm (FF.mono (hπ₀ ⟨Y, hY⟩) ?_ _ (hπ ⟨Y, hY⟩))
  exact (le_ciSup hbdd ⟨Y, hY⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **I.9.14**: let `f : E → F` be an accessible functor between categories with cardinal
filtrations. There is a cardinal `π₁ ≥ π₀(E), π₀(F)` such that `f(Filt^π(E)) ⊆ Filt^{π^{π₁}}(F)` for
every `π ≥ π₁` (SGA prints `π^{π'}` for `π^{π₁}`). -/
theorem exists_map_filt_le_power (FE : CardinalFiltration E) (FF : CardinalFiltration F)
    (f : E ⥤ F) (hf : IsAccessibleFunctor.{w} f) :
    ∃ π₁, FE.π₀ ≤ π₁ ∧ FF.π₀ ≤ π₁ ∧
      ∀ π, π₁ ≤ π → ∀ X, FE.filt π X → FF.filt (π ^ π₁) (f.obj X) := by
  obtain ⟨κ, hκ⟩ := hf
  set c := max (max FE.π₀ FF.π₀) κ
  have hEc : FE.π₀ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hFc : FF.π₀ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hfc : IsAccessibleFor f c := hκ.mono (le_max_right _ _)
  obtain ⟨π₁, hcπ₁, hFπ₁, hπ₁⟩ := exists_map_filt_le FE FF f hEc
  refine ⟨π₁, hEc.trans hcπ₁, hFπ₁, fun π hπ X hX ↦ ?_⟩
  have h1 : (1 : Cardinal.{w}) ≤ π₁ := one_le_aleph0.trans (FF.aleph0_le.trans hFπ₁)
  have hππ : π ≤ π ^ π₁ := self_le_power _ h1
  have hπ0 : π ≠ 0 := (zero_lt_one.trans_le (h1.trans hπ)).ne'
  obtain ⟨I, _, D, c', hI, hcard, hD, ⟨hc'⟩, ⟨e⟩⟩ :=
    FE.exists_isColimit_card hEc (hcπ₁.trans hπ) X hX
  have := hfc.2 I hI
  have hfc' : IsColimit (f.mapCocone c') := isColimitOfPreserves f hc'
  have : HasColimit (D ⋙ f) := ⟨⟨_, hfc'⟩⟩
  have hmem := FF.colimit_mem (hFπ₁.trans (hπ.trans hππ)) I (hI.mono hFc)
    (hcard.trans (power_le_power_left hπ0 hcπ₁)) (D ⋙ f)
    fun i ↦ FF.mono hFπ₁ (hπ.trans hππ) _ (hπ₁ _ (hD i))
  have := FF.isClosedUnderIsomorphisms (π ^ π₁)
  exact (FF.filt _).prop_of_iso
    ((colimit.isColimit (D ⋙ f)).coconePointUniqueUpToIso hfc' ≪≫ f.mapIso e) hmem

/-- **I.9.14.2**: with `π₁` as in 9.14, `f(Filt^π(E)) ⊆ Filt^π(F)` for `π = 2^c`, `c ≥ π₁`. -/
theorem exists_map_filt_le_two_power (FE : CardinalFiltration E) (FF : CardinalFiltration F)
    (f : E ⥤ F) (hf : IsAccessibleFunctor.{w} f) :
    ∃ π₁, FE.π₀ ≤ π₁ ∧ FF.π₀ ≤ π₁ ∧
      ∀ c, π₁ ≤ c → ∀ X, FE.filt (2 ^ c) X → FF.filt (2 ^ c) (f.obj X) := by
  obtain ⟨π₁, hE, hF, h⟩ := exists_map_filt_le_power FE FF f hf
  refine ⟨π₁, hE, hF, fun c hc X hX ↦ ?_⟩
  have hc0 : ℵ₀ ≤ c := FF.aleph0_le.trans (hF.trans hc)
  have hπ₁0 : π₁ ≠ 0 := (aleph0_pos.trans_le (FF.aleph0_le.trans hF)).ne'
  have := h (2 ^ c) (hc.trans (cantor c).le) X hX
  rwa [← power_mul, mul_eq_left hc0 hc hπ₁0] at this

/-- **I.9.15**: two cardinal filtrations of `E` agree from some point on, at the cardinals `2^c`:
there is `π₁ ≥ π₀, π₀'` with `Filt^{2^c}(E) = Filt'^{2^c}(E)` for every `c ≥ π₁`. -/
theorem exists_filt_two_power_eq (F₁ F₂ : CardinalFiltration E) :
    ∃ π₁, F₁.π₀ ≤ π₁ ∧ F₂.π₀ ≤ π₁ ∧ ∀ c, π₁ ≤ c → F₁.filt (2 ^ c) = F₂.filt (2 ^ c) := by
  have hid : ∀ F : CardinalFiltration E, IsAccessibleFunctor.{w} (𝟭 E) :=
    fun F ↦ ⟨F.π₀, F.satisfiesL, fun _ _ _ ↦ inferInstance⟩
  obtain ⟨a, ha₁, ha₂, ha⟩ := exists_map_filt_le_two_power F₁ F₂ (𝟭 E) (hid F₁)
  obtain ⟨b, hb₂, hb₁, hb⟩ := exists_map_filt_le_two_power F₂ F₁ (𝟭 E) (hid F₂)
  exact ⟨max a b, ha₁.trans (le_max_left _ _), hb₂.trans (le_max_right _ _), fun c hc ↦
    le_antisymm (fun X hX ↦ ha c ((le_max_left _ _).trans hc) X hX)
      (fun X hX ↦ hb c ((le_max_right _ _).trans hc) X hX)⟩

end CardinalFiltration

end Functors

end SGA.SGA4.ExposeI
