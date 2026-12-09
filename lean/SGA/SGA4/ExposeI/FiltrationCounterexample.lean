/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.FiltrationAccessibility
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# SGA 4, Exposé I, 9.16 and 9.16.2 are false for `π = π₀`

Lemma 9.16.2 says that a direct factor of an object of `Filt^π(E)` is in `Filt^π(E)`, for every
`π ≥ π₀`. SGA's proof uses an ordered set large compared to `π₀`, without greatest element, of
cardinality at most `π`; there is none for `π = π₀`. And the lemma fails there.

The counterexample (`RetractCounterexample.filtration`) is a cardinal filtration of the category of
sets: `Filt^{ℵ₀}` consists of the countable sets that are not singletons, `Filt^π` of the sets of
cardinality at most `π` for `π > ℵ₀`. Condition b) holds at `ℵ₀` because an ordered set large
compared to `ℵ₀` with at most `ℵ₀` elements has a greatest element; for c), a singleton is the
colimit of `Bool → Bool → ⋯` with constant transition maps, over the ordinal `ω₁`.

* `RetractCounterexample.exists_retract_not_filt`: a singleton is a retract of `Bool ∈ Filt^{ℵ₀}`
  and is not in `Filt^{ℵ₀}`.
* `RetractCounterexample.exists_not_accessibleObjects_le_filt`: 9.16 as printed is false. Every
  object of `Filt^{ℵ₀}` is `ℵ₀`-accessible, so `π₁ = π₀ = ℵ₀` is allowed, but the singleton is
  `ℵ₀`-accessible (`isAccessibleObject_punit`) and not in `Filt^{ℵ₀}`, so `E_{π₁} ⊄ Filt^{π₁}`.

The proved forms (`FiltrationAccessibility`) ask for `π > π₀`; 9.17 is not affected.
-/

universe w

open CategoryTheory Limits Cardinal Opposite

namespace SGA.SGA4.ExposeI

/-- A one-point set is `κ`-accessible for every `κ`: `Hom(pt, -)` is the identity functor. -/
theorem isAccessibleObject_punit (κ : Cardinal.{w}) : IsAccessibleObject (PUnit.{w + 1}) κ :=
  IsAccessibleFor.of_iso Coyoneda.punitIso.symm
    ⟨fun _ _ _ ↦ inferInstance, fun _ _ _ ↦ inferInstance⟩

/-- A countable set is `ℵ₀`-accessible (9.9: it is a sum of at most `ℵ₀` points). -/
theorem isAccessibleObject_of_mk_le_aleph0 (X : Type w) (hX : #X ≤ ℵ₀) :
    IsAccessibleObject X ℵ₀ := by
  have hacc := isAccessibleObject_colimit (Discrete.functor fun _ : X ↦ (PUnit.{w + 1} : Type w))
    (fun _ _ _ ↦ inferInstance) (fun _ ↦ isAccessibleObject_punit ℵ₀) ?_
  · exact IsAccessibleObject.of_iso
      (Types.coproductIso (fun _ : X ↦ (PUnit.{w + 1} : Type w)) ≪≫
        (Equiv.sigmaPUnit X).toIso) hacc
  · refine (mk_le_of_injective (f := fun p : Σ (a b : Discrete X), a ⟶ b ↦ p.1.as) ?_).trans hX
    rintro ⟨⟨a⟩, ⟨b⟩, f⟩ ⟨⟨a'⟩, ⟨b'⟩, f'⟩ h
    obtain rfl : a = b := Discrete.eq_of_hom f
    obtain rfl : a' = b' := Discrete.eq_of_hom f'
    obtain rfl : a = a' := h
    rw [Subsingleton.elim f f']

namespace RetractCounterexample

/-- `Filt^π`: for `π = ℵ₀`, the countable sets that are not singletons; for other `π`, the sets of
cardinality at most `π`. -/
def filt (π : Cardinal.{w}) : ObjectProperty (Type w) :=
  fun X ↦ if π = ℵ₀ then #X ≤ ℵ₀ ∧ #X ≠ 1 else #X ≤ π

instance (π : Cardinal.{w}) : (filt π).IsClosedUnderIsomorphisms where
  of_iso e h := by
    unfold filt at h ⊢
    rwa [← mk_congr e.toEquiv]

theorem filt_le_setFilt (π : Cardinal.{w}) : filt π ≤ setFilt π := fun X h ↦ by
  unfold filt at h
  split_ifs at h with h'
  · exact h'.symm ▸ h.1
  · exact h

theorem filt_aleph0_iff (X : Type w) : filt ℵ₀ X ↔ #X ≤ ℵ₀ ∧ #X ≠ 1 := by
  simp [filt]

theorem filt_of_ne {π : Cardinal.{w}} (hπ : π ≠ ℵ₀) (X : Type w) : filt π X ↔ #X ≤ π := by
  simp [filt, hπ]

/-- The inclusions of the subsets of `X` with a property `P`. -/
def subsetsDiagram {X : Type w} (P : Set X → Prop) : {t : Set X // P t} ⥤ Type w where
  obj t := t.1
  map f := TypeCat.ofHom (Set.inclusion (leOfHom f))

/-- The cocone of the inclusions into `X`. -/
def subsetsCocone {X : Type w} (P : Set X → Prop) : Cocone (subsetsDiagram P) where
  pt := X
  ι := { app t := TypeCat.ofHom Subtype.val }

/-- If the subsets with property `P` are directed and cover `X`, then `X` is their colimit. -/
noncomputable def isColimitSubsetsCocone {X : Type w} (P : Set X → Prop)
    [IsDirected {t : Set X // P t} (· ≤ ·)] (hcov : ∀ x : X, ∃ t : {t : Set X // P t}, x ∈ t.1) :
    IsColimit (subsetsCocone P) :=
  Types.FilteredColimit.isColimitOf _ _
    (fun x ↦ ⟨(hcov x).choose, ⟨x, (hcov x).choose_spec⟩, rfl⟩) fun i j _ _ h ↦ by
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      exact ⟨k, homOfLE hik, homOfLE hjk, Subtype.ext h⟩

section Nontrivial

variable {X : Type w} (x₀ x₁ : X)

/-- The countable subsets of `X` that contain `x₀` and `x₁`. -/
def Pair (t : Set X) : Prop := #t ≤ ℵ₀ ∧ x₀ ∈ t ∧ x₁ ∈ t

theorem bddAbove_pair (s : Set {t : Set X // Pair x₀ x₁ t}) (hs : #s ≤ ℵ₀) : BddAbove s := by
  refine ⟨⟨{x₀, x₁} ∪ ⋃ t ∈ s, t.1, ?_, Or.inl (by simp), Or.inl (by simp)⟩,
    fun t ht ↦ Set.subset_union_of_subset_right
      (Set.subset_biUnion_of_mem (u := fun t : {t : Set X // Pair x₀ x₁ t} ↦ t.1) ht) _⟩
  refine (mk_union_le _ _).trans ?_
  calc #↥({x₀, x₁} : Set X) + #↥(⋃ t ∈ s, t.1) ≤ ℵ₀ + #s * ⨆ t : s, #t.1.1 := by
        gcongr
        · exact (Set.toFinite _).lt_aleph0.le
        · exact mk_biUnion_le _ _
    _ ≤ ℵ₀ + ℵ₀ * ℵ₀ := by gcongr; exact ciSup_le' fun t ↦ t.1.2.1
    _ = ℵ₀ := by simp

theorem isLargeComparedTo_pair : IsLargeComparedTo {t : Set X // Pair x₀ x₁ t} ℵ₀ := by
  refine ⟨⟨⟨⟨{x₀, x₁}, (Set.toFinite _).lt_aleph0.le, by simp, by simp⟩⟩,
    ⟨fun a b ↦ ?_⟩⟩, bddAbove_pair x₀ x₁⟩
  obtain ⟨c, hc⟩ := bddAbove_pair x₀ x₁ {a, b} (Set.toFinite _).lt_aleph0.le
  exact ⟨c, hc (Set.mem_insert _ _), hc (Set.mem_insert_of_mem _ rfl)⟩

theorem filt_pair (hne : x₀ ≠ x₁) (t : {t : Set X // Pair x₀ x₁ t}) :
    filt ℵ₀ ((subsetsDiagram (Pair x₀ x₁)).obj t) := by
  rw [filt_aleph0_iff]
  exact ⟨t.2.1, (one_lt_iff_nontrivial.2 ⟨⟨⟨x₀, t.2.2.1⟩, ⟨x₁, t.2.2.2⟩,
    fun h ↦ hne (congrArg Subtype.val h)⟩⟩).ne'⟩

/-- A set with two distinct points is the colimit of its countable subsets containing them. -/
noncomputable def isColimitPair : IsColimit (subsetsCocone (Pair x₀ x₁)) := by
  have := (isLargeComparedTo_pair x₀ x₁).1.2
  exact isColimitSubsetsCocone _ fun x ↦
    ⟨⟨{x₀, x₁, x}, (Set.toFinite _).lt_aleph0.le, by simp, by simp⟩, by simp⟩

theorem mk_pair_le {π' : Cardinal.{w}} (hX : #X ≤ π') (hπ' : ℵ₀ ≤ π') :
    #(Subtype (Pair x₀ x₁)) ≤ π' ^ ℵ₀ := by
  have hinj : Function.Injective (fun t : Subtype (Pair x₀ x₁) ↦
      (⟨t.1, t.2.1⟩ : {t : Set X // #t ≤ ℵ₀})) := fun x y h ↦ by
    have := congrArg Subtype.val h
    exact Subtype.ext this
  exact (mk_le_of_injective hinj).trans
    ((mk_bounded_set_le X ℵ₀).trans (power_le_power_right (max_le hX hπ')))

end Nontrivial

section Singleton

/-- A singleton is a retract of `Bool`. -/
def singletonRetract {X : Type w} [Subsingleton X] (x : X) : Retract X (ULift.{w} Bool) where
  i := TypeCat.ofHom fun _ ↦ ⟨false⟩
  r := TypeCat.ofHom fun _ ↦ x
  retract := by ext y; exact Subsingleton.elim _ _

theorem filt_bool : filt ℵ₀ (ULift.{w} Bool) := by
  rw [filt_aleph0_iff]
  have : Nontrivial (ULift.{w} Bool) := ⟨⟨⟨false⟩, ⟨true⟩, by simp⟩⟩
  exact ⟨mk_le_aleph0, (one_lt_iff_nontrivial.2 this).ne'⟩

theorem not_filt_punit : ¬ filt ℵ₀ (PUnit.{w + 1}) := by
  rw [filt_aleph0_iff]
  simp

end Singleton

/-- Condition b) at `π = ℵ₀`: an ordered set large compared to `ℵ₀` with at most `ℵ₀` elements has
a greatest element, so the colimit is the value there. -/
theorem filt_colimit_aleph0 (I : Type w) [PartialOrder I] (hI : IsLargeComparedTo I ℵ₀)
    (hcard : #I ≤ ℵ₀) (D : I ⥤ Type w) [HasColimit D] (hD : ∀ i, filt ℵ₀ (D.obj i)) :
    filt ℵ₀ (colimit D) := by
  obtain ⟨m, hm⟩ := hI.2 Set.univ (mk_univ.le.trans hcard)
  have t : IsTerminal m := IsTerminal.ofUniqueHom (fun i ↦ homOfLE (hm (Set.mem_univ i)))
    (fun _ _ ↦ Subsingleton.elim _ _)
  exact (filt ℵ₀).prop_of_iso
    ((colimit.isColimit D).coconePointUniqueUpToIso (colimitOfDiagramTerminal t D)).symm (hD m)

/-- Condition c) at `π = ℵ₀`, with the bound on the index set: the empty set is the colimit of its
countable subsets, a singleton is the colimit of `Bool → Bool → ⋯` with constant transition maps,
and a set with two points `x₀ ≠ x₁` is the colimit of its countable subsets containing them. -/
theorem exists_isColimit_aleph0 (X : Type w) {π' : Cardinal.{w}} (hπ' : ℵ₀ ≤ π') (hX : #X ≤ π') :
    ∃ (I : Type w) (_ : PartialOrder I) (D : I ⥤ Type w) (c : Cocone D),
      IsLargeComparedTo I ℵ₀ ∧ #I ≤ π' ^ ℵ₀ ∧ (∀ i, filt ℵ₀ (D.obj i)) ∧
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := by
  rcases isEmpty_or_nonempty X with hE | hXne
  · refine ⟨BoundedSubsets X ℵ₀, inferInstance, boundedSubsetsDiagram X ℵ₀,
      boundedSubsetsCocone X ℵ₀, isLargeComparedTo_boundedSubsets le_rfl,
      (mk_bounded_set_le X ℵ₀).trans (power_le_power_right (max_le hX hπ')), fun t ↦ ?_,
      ⟨isColimitBoundedSubsetsCocone le_rfl⟩, ⟨Iso.refl _⟩⟩
    rw [filt_aleph0_iff]
    have : IsEmpty t.1 := ⟨fun y ↦ hE.false y.1⟩
    change #t.1 ≤ ℵ₀ ∧ #t.1 ≠ 1
    rw [mk_eq_zero]
    exact ⟨zero_le, zero_ne_one⟩
  · obtain ⟨x⟩ := hXne
    rcases subsingleton_or_nontrivial X with hS | hN
    · have hI := isLargeComparedTo_succ_ord_toType (le_rfl : ℵ₀ ≤ (ℵ₀ : Cardinal.{w}))
      have := noMaxOrder_succ_ord_toType (le_rfl : ℵ₀ ≤ (ℵ₀ : Cardinal.{w}))
      have : Nonempty (Order.succ (ℵ₀ : Cardinal.{w})).ord.ToType := hI.1.1
      refine ⟨_, inferInstance, _, projectorCocone _ (singletonRetract x), hI, ?_,
        fun _ ↦ filt_bool, ⟨isColimitProjectorCocone _ _⟩, ⟨Iso.refl _⟩⟩
      rw [mk_ord_toType]
      exact Order.succ_le_of_lt
        ((cantor ℵ₀).trans_le (power_le_power_right (ofNat_lt_aleph0.le.trans hπ')))
    · obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
      have := (isLargeComparedTo_pair x₀ x₁).1.2
      exact ⟨Subtype (Pair x₀ x₁), inferInstance, subsetsDiagram (Pair x₀ x₁),
        subsetsCocone (Pair x₀ x₁), isLargeComparedTo_pair x₀ x₁, mk_pair_le x₀ x₁ hX hπ',
        filt_pair x₀ x₁ hne, ⟨isColimitPair x₀ x₁⟩, ⟨Iso.refl _⟩⟩

/-- The cardinal filtration of sets in which `Filt^{ℵ₀}` consists of the countable sets that are
not singletons, and `Filt^π` of the sets of cardinality at most `π` for `π > ℵ₀`. -/
noncomputable def filtration : CardinalFiltration (Type w) where
  π₀ := ℵ₀
  aleph0_le := le_rfl
  filt := filt
  isClosedUnderIsomorphisms _ := inferInstance
  mono {π π'} hπ hππ' X hX := by
    by_cases h' : π' = ℵ₀
    · have h : π = π' := le_antisymm hππ' (h'.le.trans hπ)
      exact h ▸ hX
    · rw [filt_of_ne h']
      exact (filt_le_setFilt π X hX).trans hππ'
  essentiallySmall {π} _ := by
    have := setFilt_essentiallySmall π
    exact ObjectProperty.EssentiallySmall.of_le (filt_le_setFilt π)
  satisfiesL _ _ _ := inferInstance
  colimit_mem {π} hπ I _ hI hcard X _ hX := by
    by_cases h : π = ℵ₀
    · subst h
      exact filt_colimit_aleph0 I hI hcard X hX
    · rw [filt_of_ne h]
      exact mk_colimit_le_of_mk_le X hπ hcard fun i ↦ (filt_of_ne h _).1 (hX i)
  exists_isColimit {π} hπ X := by
    by_cases h : π = ℵ₀
    · subst h
      obtain ⟨I, _, D, c, hI, -, hD, hc, e⟩ :=
        exists_isColimit_aleph0 X (le_max_right #X ℵ₀) (le_max_left _ _)
      exact ⟨I, inferInstance, D, c, hI, hD, hc, e⟩
    · exact ⟨BoundedSubsets X π, inferInstance, boundedSubsetsDiagram X π,
        boundedSubsetsCocone X π, isLargeComparedTo_boundedSubsets hπ,
        fun t ↦ (filt_of_ne h _).2 t.2, ⟨isColimitBoundedSubsetsCocone hπ⟩, ⟨Iso.refl _⟩⟩
  exists_isColimit_card {π π'} hπ hππ' X hX := by
    have hX' : #X ≤ π' := filt_le_setFilt π' X hX
    by_cases h : π = ℵ₀
    · subst h
      exact exists_isColimit_aleph0 X hππ' hX'
    · exact ⟨BoundedSubsets X π, inferInstance, boundedSubsetsDiagram X π,
        boundedSubsetsCocone X π, isLargeComparedTo_boundedSubsets hπ,
        (mk_bounded_set_le X π).trans (power_le_power_right (max_le hX' (hπ.trans hππ'))),
        fun t ↦ (filt_of_ne h _).2 t.2, ⟨isColimitBoundedSubsetsCocone hπ⟩, ⟨Iso.refl _⟩⟩

/-- **I.9.16.2 is false for `π = π₀`**: in this cardinal filtration of the category of sets, a
singleton is a retract of `Bool`, which is in `Filt^{ℵ₀}`, but is not itself in `Filt^{ℵ₀}`. -/
theorem exists_retract_not_filt :
    ∃ (F : CardinalFiltration (Type w)) (X Y : Type w) (_ : Retract X Y),
      F.filt F.π₀ Y ∧ ¬ F.filt F.π₀ X :=
  ⟨filtration, PUnit, ULift Bool, singletonRetract ⟨⟩, filt_bool, not_filt_punit⟩

/-- **I.9.16 is false as printed** when `π = π₁ = π₀`: in this cardinal filtration of the category
of sets, the objects of `Filt^{π₀}` are `π₀`-accessible (so `π₁ = π₀` is allowed), but a singleton
is `π₀`-accessible and not in `Filt^{π₀}`, so `E_{π₁} ⊄ Filt^{π₁}`. The proved form,
`accessibleObjects_le_filt_and_filt_le`, asks for `π > π₀`. -/
theorem exists_not_accessibleObjects_le_filt :
    ∃ F : CardinalFiltration (Type w), (∀ X, F.filt F.π₀ X → IsAccessibleObject X F.π₀) ∧
      ¬ (accessibleObjects (Type w) F.π₀ ≤ F.filt F.π₀) :=
  ⟨filtration, fun X hX ↦ isAccessibleObject_of_mk_le_aleph0 X ((filt_aleph0_iff X).1 hX).1,
    fun h ↦ not_filt_punit (h _ (isAccessibleObject_punit ℵ₀))⟩

end RetractCounterexample

end SGA.SGA4.ExposeI
