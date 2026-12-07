/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Unit
import SGA.SGA4.ExposeI.ConservativeFamilies
import SGA.SGA4.ExposeVI.CoherentIndObjects

/-!
# SGA 4 I 6.3 and 8.7.7: two counterexamples

Two statements of Exposé I are false as they are printed.

* 6.3 says: for an exact functor, "faithful" and "conservative" are the same. Counterexample
  (`exists_faithful_not_conservative`): the ordered set `{0 < 1}` and its functor to a point. SGA
  leaves out a condition that it has in 6.2 (iii): an arrow that is mono and epi is an isomorphism.
  With this condition 6.3 is proved in `ConservativeFamilies`.
* 8.7.7 says that (iii) implies (i). Counterexample (`not_isEquivalence_of_point`): `E` is the
  category of sets, and `C` is the class of the sets with one element. Then `C` has finite colimits,
  because it is equivalent to a point. But `Ind(C)` is a point too. The condition (iii bis) is
  right:
  it asks that `C` is closed under finite colimits *in `E`*.
-/

universe v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeI.Counterexamples

/-! ### 6.3 -/

instance (E : Type u) [Category.{v} E] : PreservesLimitsOfSize.{0, 0} (Functor.star E) :=
  ⟨fun {_} _ ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨punitConeIsLimit⟩⟩⟩⟩

instance (E : Type u) [Category.{v} E] : PreservesColimitsOfSize.{0, 0} (Functor.star E) :=
  ⟨fun {_} _ ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨punitCoconeIsColimit⟩⟩⟩⟩

/-- The functor from the ordered set `{0 < 1}` to a point. -/
abbrev orderedPair : Bool ⥤ Discrete PUnit.{1} := Functor.star Bool

/-- The arrow `0 → 1`. -/
def zeroToOne : (false : Bool) ⟶ true := homOfLE (by decide)

theorem not_isIso_zeroToOne : ¬ IsIso zeroToOne := fun h ↦ by
  have : (true : Bool) ≤ false := leOfHom (inv zeroToOne)
  exact absurd this (by decide)

theorem isIso_map_zeroToOne : IsIso (orderedPair.map zeroToOne) :=
  ⟨eqToHom rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- I.6.3 is false as printed. The ordered set `{0 < 1}` has finite limits and finite colimits. Its
functor to a point keeps them, and it is faithful. But it is not conservative, not even for
monomorphisms or for epimorphisms: the arrow `0 → 1` is not an isomorphism. -/
theorem exists_faithful_not_conservative :
    HasFiniteLimits Bool ∧ HasFiniteColimits Bool ∧
      PreservesFiniteLimits orderedPair ∧ PreservesFiniteColimits orderedPair ∧
      JointlyFaithful (fun _ : Unit ↦ orderedPair) ∧
      ¬ JointlyReflectIsomorphisms (fun _ : Unit ↦ orderedPair) ∧
      ¬ ConservativeForMono (fun _ : Unit ↦ orderedPair) ∧
      ¬ ConservativeForEpi (fun _ : Unit ↦ orderedPair) := by
  refine ⟨inferInstance, inferInstance, ⟨fun _ _ _ ↦ inferInstance⟩, ⟨fun _ _ _ ↦ inferInstance⟩,
    ⟨fun _ ↦ Subsingleton.elim _ _⟩, fun h ↦ not_isIso_zeroToOne ?_,
    fun h ↦ not_isIso_zeroToOne ?_, fun h ↦ not_isIso_zeroToOne ?_⟩
  · have : ∀ i : Unit, IsIso (((fun _ : Unit ↦ orderedPair) i).map zeroToOne) :=
      fun _ ↦ isIso_map_zeroToOne
    exact h.isIso zeroToOne
  · have : Mono zeroToOne := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
    exact h zeroToOne fun _ ↦ isIso_map_zeroToOne
  · have : Epi zeroToOne := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
    exact h zeroToOne fun _ ↦ isIso_map_zeroToOne

/-! ### 8.7.7 -/

/-- The sets with exactly one element. -/
def points : ObjectProperty (Type u) := fun X ↦ Nonempty (Unique X)

theorem points_punit : points PUnit.{u + 1} := ⟨inferInstance⟩

theorem points.isTerminal {X : Type u} (hX : points X) : Nonempty (IsTerminal X) := by
  obtain ⟨_⟩ := hX
  exact ⟨IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ default) fun _ _ ↦ by
    ext x
    exact Subsingleton.elim _ _⟩

instance : points.{u}.IsStableUnderRetracts where
  of_retract {X Y} r := fun ⟨_⟩ ↦ ⟨⟨⟨r.r default⟩, fun x ↦ by
    have hx : r.r (r.i x) = x := ConcreteCategory.congr_hom r.retract x
    rw [← hx, Subsingleton.elim (r.i x) default]
    rfl⟩⟩

/-- There is exactly one map between two one-element sets. -/
noncomputable instance (X Y : points.{u}.FullSubcategory) : Unique (X ⟶ Y) where
  default := ⟨Y.property.isTerminal.some.from X.obj⟩
  uniq f := by
    ext : 1
    exact Y.property.isTerminal.some.hom_ext _ _

/-- The category of one-element sets is equivalent to a point. -/
noncomputable def pointsEquivalence : points.{u}.FullSubcategory ≌ Discrete PUnit.{u + 1} where
  functor := Functor.star _
  inverse := (Functor.const _).obj ⟨PUnit, points_punit⟩
  unitIso := NatIso.ofComponents (fun X ↦
    { hom := default
      inv := default
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  functor_unitIso_comp _ := rfl

instance : EssentiallySmall.{u} points.{u}.FullSubcategory :=
  ⟨Discrete PUnit.{u + 1}, inferInstance, ⟨pointsEquivalence⟩⟩

instance : points.{u}.ι.IsDense :=
  ExposeVI.Topos.isDense_of_isSeparating fun X Y a b hab ↦ by
    ext x
    exact ConcreteCategory.congr_hom (hab PUnit points_punit (↾fun _ ↦ x)) PUnit.unit

theorem points_le_isFinitelyPresentable :
    points.{u} ≤ ObjectProperty.isFinitelyPresentable.{u} (Type u) := by
  intro X hX
  obtain ⟨_⟩ := id hX
  have hp : ObjectProperty.isFinitelyPresentable.{u} (Type u) PUnit := by
    rw [ObjectProperty.isFinitelyPresentable,
        isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
    exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso Coyoneda.punitIso.symm⟩
  exact (ObjectProperty.isFinitelyPresentable.{u} (Type u)).prop_of_iso
    (Equiv.ofUnique PUnit X).toIso hp

/-- I.8.7.7, (iii) ⇒ (i) is false as printed. Let `E` be the category of sets, and `C` the full
subcategory of the sets with one element. Then `E` has finite colimits, `C` is equivalent to a small
category, stable under direct factors, generating by strict epimorphisms, contained in `E_PF`, and
finite colimits exist in `C`. But `Ind(C) → E` is not an equivalence: the empty set is not a
filtered
colimit of one-element sets. -/
theorem not_isEquivalence_of_point :
    EssentiallySmall.{u} points.{u}.FullSubcategory ∧ points.{u}.IsStableUnderRetracts ∧
      points.{u}.ι.IsDense ∧ points.{u} ≤ ObjectProperty.isFinitelyPresentable.{u} (Type u) ∧
      HasFiniteColimits points.{u}.FullSubcategory ∧
      ¬ (Ind.extend points.{u}.ι).IsEquivalence := by
  refine ⟨inferInstance, inferInstance, inferInstance, points_le_isFinitelyPresentable,
    ⟨fun J _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence pointsEquivalence.functor⟩,
    fun h ↦ ?_⟩
  have h' := ((indExtend_isEquivalence_iff_finiteColimits points.{u}).1 h).2.2 (Discrete PEmpty)
  have hempty : points (PEmpty.{u + 1}) :=
    points.prop_of_isColimit (F := Functor.empty _) (c := asEmptyCocone PEmpty.{u + 1})
      Types.isInitialPEmpty fun j ↦ j.as.elim
  exact (hempty.some.default).elim

end SGA.SGA4.ExposeI.Counterexamples
