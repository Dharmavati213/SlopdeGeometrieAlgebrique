/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Points with values in an algebraically closed field (EGA IV 10.4.8)

Let `f : X ⟶ S` be locally of finite type, `Ω` an algebraically closed field, and `t : Spec Ω ⟶ S` a point.

* `exists_pointOver_of_isLocallyClosed`: if `Z` is a locally closed subset of `X` which has a point over the image of `t`, there is a point
  `Spec Ω ⟶ X` over `t` with image in `Z`.
* `exists_pointOver_of_surjective`: if `f` is surjective, every point with values in `Ω` lifts.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits IsLocalRing

namespace AlgebraicGeometry

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {X S : Scheme.{u}}

/-- Let `X` be locally of finite type over an algebraically closed field `Ω`. Every nonempty locally closed subset of `X` contains the image of a point
with values in `Ω`. -/
theorem exists_section_of_isLocallyClosed (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f] {Z : Set X} (hZ : IsLocallyClosed Z) (hne : Z.Nonempty) :
    ∃ p : Spec (.of Ω) ⟶ X, p ≫ f = 𝟙 _ ∧ p (closedPoint Ω) ∈ Z := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne hZ
  have hxc : IsClosed {x} := hxc
  refine ⟨pointOfClosedPoint f x hxc, pointOfClosedPoint_comp f x hxc, ?_⟩
  rw [pointOfClosedPoint_apply]
  exact hx

/-- Let `f : X ⟶ S` be locally of finite type, and `t` a point of `S` with values in an algebraically closed field `Ω`. If `Z` is a locally closed subset
of `X` with a point over the image of `t`, there is a point of `X` over `t` with values in `Ω` and with image in `Z`. -/
theorem exists_pointOver_of_isLocallyClosed (f : X ⟶ S) [LocallyOfFiniteType f] (t : Spec (.of Ω) ⟶ S) {Z : Set X} (hZ : IsLocallyClosed Z) {x : X}
    (hx : x ∈ Z) (hxt : f x = t (closedPoint Ω)) : ∃ p : Spec (.of Ω) ⟶ X, p ≫ f = t ∧ p (closedPoint Ω) ∈ Z := by
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := t) x (closedPoint Ω) hxt
  have hf : LocallyOfFiniteType (pullback.snd f t) := inferInstance
  have hZ' : IsLocallyClosed (pullback.fst f t ⁻¹' Z) := hZ.preimage (pullback.fst f t).continuous
  obtain ⟨p, hp, hpZ⟩ := exists_section_of_isLocallyClosed (pullback.snd f t) hZ' ⟨z, by
    rw [Set.mem_preimage, hz]
    exact hx⟩
  refine ⟨p ≫ pullback.fst f t, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hp, Category.id_comp]
  · rw [Scheme.Hom.comp_apply]
    exact hpZ

/-- A point with values in an algebraically closed field lifts along every surjective morphism which is locally of finite type. -/
theorem exists_pointOver_of_surjective (f : X ⟶ S) [LocallyOfFiniteType f] [Surjective f] (t : Spec (.of Ω) ⟶ S) :
    ∃ p : Spec (.of Ω) ⟶ X, p ≫ f = t := by
  obtain ⟨x, hx⟩ := f.surjective (t (closedPoint Ω))
  obtain ⟨p, hp, -⟩ := exists_pointOver_of_isLocallyClosed f t isOpen_univ.isLocallyClosed (Set.mem_univ x) hx
  exact ⟨p, hp⟩

end AlgebraicGeometry
