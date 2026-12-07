/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Factorizations.CM5a

/-!
# SGA 2, VIII.1.3 and VIII.1.4: injective resolutions of complexes

* `IsInjectiveResolution` (VIII.1.3): a quasi-isomorphism into a complex of injective objects;
* `exists_isInjectiveResolution` (VIII.1.4, existence): a complex bounded on the left has one, again
  bounded on the left;
* `exists_lift_isInjectiveResolution`, `lift_isInjectiveResolution_unique` (VIII.1.4): a morphism of
  complexes extends to resolutions, uniquely up to homotopy.

SGA's definition does not ask the resolution to be bounded on the left. For the second half of
VIII.1.4 this is needed for the target: if `A` is the ring of dual numbers over a field, the complex
`⋯ → A → A → A → ⋯` with the maps `ε` is exact and consists of injective modules, so it is a
resolution of the zero complex in the sense of VIII.1.3, but its identity is not homotopic to zero.
So uniqueness fails, with `X = Y = 0`. Here the target `CY` is bounded on the left, and `CX` is
arbitrary.
-/

universe v u

open CategoryTheory

namespace SGA.SGA2.ExposeVIII

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- VIII.1.3: an injective resolution of a complex `X` is a homomorphism of complexes `x : X ⟶ CX`
that induces an isomorphism in homology, with all `CXᵖ` injective.

SGA takes complexes of `A`-modules; here they are complexes in any abelian category. -/
structure IsInjectiveResolution {X CX : CochainComplex C ℤ} (x : X ⟶ CX) : Prop where
  /-- The terms are injective. -/
  injective : ∀ p : ℤ, Injective (CX.X p)
  /-- The homomorphism is an isomorphism in homology. -/
  quasiIso : QuasiIso x

/-- VIII.1.4, existence: a complex that is zero in degrees `< q` has an injective resolution, which
is also zero in degrees `< q`. -/
theorem exists_isInjectiveResolution [EnoughInjectives C] (X : CochainComplex C ℤ) (q : ℤ)
    [X.IsStrictlyGE q] :
    ∃ (CX : CochainComplex C ℤ) (x : X ⟶ CX), IsInjectiveResolution x ∧ CX.IsStrictlyGE q := by
  obtain ⟨CX, x, hx, hCX, hq⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective X q
  exact ⟨CX, x, ⟨hCX, hx⟩, hq⟩

section Lift

variable {X Y CX CY : CochainComplex C ℤ} {x : X ⟶ CX} {y : Y ⟶ CY}

attribute [local instance] HasDerivedCategory.standard in
/-- Composition with a quasi-isomorphism `x` is bijective on homotopy classes of maps into a complex
of injective objects that is bounded on the left. -/
theorem bijective_comp_quotient_map (hx : QuasiIso x) (hy : ∀ p : ℤ, Injective (CY.X p)) (d : ℤ)
    [CY.IsStrictlyGE d] :
    Function.Bijective fun g : (HomotopyCategory.quotient C (.up ℤ)).obj CX ⟶
        (HomotopyCategory.quotient C (.up ℤ)).obj CY =>
      (HomotopyCategory.quotient C (.up ℤ)).map x ≫ g := by
  have : CY.IsKInjective := CochainComplex.isKInjective_of_injective CY d
  have hiso : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map x)) := by
    have : IsIso (DerivedCategory.Q.map x) := inferInstance
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) x).mpr this
  have hX := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (.up ℤ)).obj X) CY
  have hCX := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (.up ℤ)).obj CX) CY
  constructor
  · intro g g' h
    refine hCX.injective ?_
    have h' := congrArg DerivedCategory.Qh.map h
    simp only [Functor.map_comp] at h'
    exact (cancel_epi _).mp h'
  · intro f
    obtain ⟨g, hg⟩ := hCX.surjective
      (inv (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map x)) ≫
        DerivedCategory.Qh.map f)
    refine ⟨g, hX.injective ?_⟩
    simp only [Functor.map_comp, hg, IsIso.hom_inv_id_assoc]

/-- VIII.1.4: if `x : X ⟶ CX` and `y : Y ⟶ CY` are injective resolutions and `CY` is bounded on the
left, every `u : X ⟶ Y` has a `Cu : CX ⟶ CY` such that `x ≫ Cu` is homotopic to `u ≫ y`. -/
theorem exists_lift_isInjectiveResolution (hx : IsInjectiveResolution x)
    (hy : IsInjectiveResolution y) (d : ℤ) [CY.IsStrictlyGE d] (u : X ⟶ Y) :
    ∃ Cu : CX ⟶ CY, Nonempty (Homotopy (x ≫ Cu) (u ≫ y)) := by
  obtain ⟨g, hg⟩ := (bijective_comp_quotient_map hx.quasiIso hy.injective d).surjective
    ((HomotopyCategory.quotient C (.up ℤ)).map (u ≫ y))
  obtain ⟨Cu, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g
  exact ⟨Cu, ⟨HomotopyCategory.homotopyOfEq _ _ (by simpa using hg)⟩⟩

/-- VIII.1.4: the map `Cu` is unique up to homotopy, if `CY` is bounded on the left (this is needed,
see the module docstring). -/
theorem lift_isInjectiveResolution_unique (hx : IsInjectiveResolution x)
    (hy : IsInjectiveResolution y) (d : ℤ) [CY.IsStrictlyGE d] {u : X ⟶ Y} {v w : CX ⟶ CY}
    (hv : Nonempty (Homotopy (x ≫ v) (u ≫ y))) (hw : Nonempty (Homotopy (x ≫ w) (u ≫ y))) :
    Nonempty (Homotopy v w) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((bijective_comp_quotient_map hx.quasiIso hy.injective d).injective ?_)⟩
  have h := (HomotopyCategory.eq_of_homotopy _ _ hv.some).trans
    (HomotopyCategory.eq_of_homotopy _ _ hw.some).symm
  simpa using h

end Lift

end SGA.SGA2.ExposeVIII
