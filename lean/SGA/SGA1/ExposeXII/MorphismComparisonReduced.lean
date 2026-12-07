/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.FiberStalk
import SGA.SGA1.ExposeXII.MorphismComparisonFibres
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.FibreGeneralization

/-!
# SGA 1, XII.3.1 (vi): reduced morphisms

A morphism is reduced if it is flat and its fibres are geometrically reduced (EGA IV 6.8.1). XII.3.1
(vi): a morphism `f` of `ℂ`-schemes locally of finite type is reduced if and only if `f^an` is.

`MorphismComparisonFibres` compares the fibres of `f^an` with those of `f` at the closed points of
`X`. Here we pass from the closed points to all points:

* `geometricallyReduced_of_forall_closedPoints`: let `X` and `Y` be locally of finite type over a
  field of characteristic `0` and `f : X ⟶ Y` flat. If the local rings of the fibres of `f` at the
  closed points of `X` are reduced, then `f` has geometrically reduced fibres. This is the part of
  EGA IV 12.1.6 that SGA uses. A point of a fibre specializes to a closed point `x` of `X`; the
  whole fibre through `x` is geometrically reduced, so the first fibre is geometrically reduced at
  the point
  (Stacks, `isGeometricallyReducedAt_fiber_of_specializes`).
* `AnalyticGluing.flat_and_geometricallyReduced_iff_forall_analyticMap`: XII.3.1 (vi).
-/

universe u

open CategoryTheory AlgebraicGeometry AnalyticGeometry IsLocalRing

namespace SGA.SGA1.ExposeXII

section ClosedPoints

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] (f : X ⟶ Y)
  (hf : f ≫ sY = sX)

include sX in
/-- Every point of a scheme locally of finite type over a field specializes to a closed point. -/
lemma exists_specializes_closedPoint (z : X) : ∃ x ∈ closedPoints X, z ⤳ x := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := closure {z})
    ⟨z, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  exact ⟨x, hxc, specializes_iff_mem_closure.mpr hx⟩

include sX sY hf in
/-- If the local rings of the fibres of `f` at the closed points of `X` are reduced, then the fibre
of `f` through a closed point of `X` is geometrically reduced (characteristic `0`). -/
lemma geometricallyReduced_fiber_of_mem_closedPoints [CharZero k]
    (h : ∀ x ∈ closedPoints X, IsReduced (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom))
    {x : X} (hx : x ∈ closedPoints X) :
    GeometricallyReduced (f.fiberToSpecResidueField (f x)) := by
  have hlft : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ sY) := hf ▸ ‹LocallyOfFiniteType sX›
    exact locallyOfFiniteType_of_comp f sY
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  have hy : IsClosed {f x} := f.closePoints_subset_preimage_closedPoints hx
  have hclosed : IsClosedImmersion (Y.fromSpecResidueField (f x)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have hι : IsClosedImmersion (f.fiberι (f x)) :=
    inferInstanceAs (IsClosedImmersion (Limits.pullback.fst f (Y.fromSpecResidueField (f x))))
  -- the residue field has characteristic `0`
  have : CharZero (Y.residueField (f x)) := by
    let ρ : k →+* Y.residueField (f x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Y.fromSpecResidueField (f x) ≫ sY).appTop ≫
        (Scheme.ΓSpecIso _).hom).hom
    exact charZero_of_injective_ringHom ρ.injective
  have hfib : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f x))))
  -- the local rings of the fibre are reduced
  have hred (z : f.fiber (f x)) : IsReduced ((f.fiber (f x)).presheaf.stalk z) := by
    obtain ⟨z', hz', hzz'⟩ := @exists_specializes_closedPoint (Y.residueField (f x)) _
      (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) hfib z
    have hcl : f.fiberι (f x) z' ∈ closedPoints X := by
      have := (f.fiberι (f x)).isClosedEmbedding.isClosedMap {z'} hz'
      rwa [Set.image_singleton] at this
    have := h _ hcl
    have : IsReduced ((f.fiber (f x)).presheaf.stalk z') :=
      isReduced_of_injective (ExposeI.stalkFiberEquiv f (f x) z').symm
        (ExposeI.stalkFiberEquiv f (f x) z').symm.injective
    exact isReduced_stalk_of_specializes_of_isReduced hzz' this
  rw [geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  exact fun z ↦ have := hred z; isGeometricallyReducedAt_of_isReduced _ z

include sX sY hf in
/-- EGA IV 12.1.6, the part used in XII.3.1 (vi): let `f : X ⟶ Y` be a flat morphism of schemes
locally of finite type over a field of characteristic `0`. If the local rings of the fibres of `f`
at the closed points of `X` are reduced, then `f` has geometrically reduced fibres. -/
theorem geometricallyReduced_of_forall_closedPoints [CharZero k] [Flat f]
    (h : ∀ x ∈ closedPoints X, IsReduced (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)) :
    GeometricallyReduced f := by
  have hlft : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ sY) := hf ▸ ‹LocallyOfFiniteType sX›
    exact locallyOfFiniteType_of_comp f sY
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hlft
  rw [GeometricallyReduced.eq_geometrically, geometrically_iff_forall_fiberToSpecResidueField,
    ← GeometricallyReduced.eq_geometrically]
  intro y
  rw [geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  intro z
  obtain ⟨x, hx, hzx⟩ := exists_specializes_closedPoint sX (f.fiberι y z)
  exact isGeometricallyReducedAt_fiber_of_specializes f z hzx
    (geometricallyReduced_fiber_of_mem_closedPoints sX sY f hf h hx)

/-- If `f` has geometrically reduced fibres, the local rings of its fibres are reduced. -/
lemma isReduced_fibre_of_geometricallyReduced [GeometricallyReduced f] (x : X) :
    IsReduced (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  have : IsReduced (f.fiber (f x)) :=
    fiber_of_geometrically GeometricallyReduced.geometrically_isReduced (f x)
  have h := isReduced_of_injective (ExposeI.stalkFiberEquiv f (f x) (f.asFiber x))
    (ExposeI.stalkFiberEquiv f (f x) (f.asFiber x)).injective
  rwa [f.fiberι_asFiber x] at h

end ClosedPoints

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.3.1 (vi): a morphism `f : X → Y` of separated `ℂ`-schemes locally of finite type is reduced
(flat with geometrically reduced fibres) if and only if `f^an` is: it is flat, and the local rings
`𝒪_{X^an, x}/𝔪_{f^an(x)} 𝒪_{X^an, x}` of its fibres are reduced.

SGA has no separation hypothesis: here `X^an` is defined for separated `X`. -/
theorem flat_and_geometricallyReduced_iff_forall_analyticMap :
    (Flat f ∧ GeometricallyReduced f) ↔
      ∀ x, ((analyticMap f).stalkMap x).hom.Flat ∧
        IsReduced ((analyticSpace X).presheaf.stalk x ⧸
          (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) := by
  rw [← flat_and_forall_isReduced_fibre_iff_forall_analyticMap]
  refine ⟨fun ⟨hfl, hr⟩ ↦ ⟨hfl, fun x _ ↦ isReduced_fibre_of_geometricallyReduced f x⟩,
    fun ⟨hfl, hr⟩ ↦ ⟨hfl, ?_⟩⟩
  exact geometricallyReduced_of_forall_closedPoints (X ↘ Spec (.of ℂ)) (Y ↘ Spec (.of ℂ)) f
    (comp_over f (Spec (.of ℂ))) hr

end AnalyticGluing

end SGA.SGA1.ExposeXII
