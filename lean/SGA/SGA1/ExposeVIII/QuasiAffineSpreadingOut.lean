/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.QuasiAffine
import SGA.Foundations.SpecStalkLimit
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# SGA 1, VIII.6.5, for "quasi-affine" and "affine"

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, and `y ∈ Y`. Then `X` is quasi-affine (or affine) over a
neighbourhood of `y` if and only if `X ×_Y Spec 𝒪_{Y,y}` is quasi-affine (or affine) over `Spec 𝒪_{Y,y}`.

SGA asks in addition that `Y` is locally noetherian and `f` of finite type. This is not needed here. The case
"finite" of VIII.6.5 is in `FiniteSpreadingOut`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A property of morphisms that is stable under base change passes from a neighbourhood of `y` to
`Spec 𝒪_{Y,y}`. -/
lemma pullback_fromSpecStalk_of_morphismRestrict (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {y : Y} {U : Y.Opens} (hy : y ∈ U) (hP : P (f ∣_ U)) :
    P (pullback.snd f (Y.fromSpecStalk y)) := by
  have hsub : Set.range (Y.fromSpecStalk y) ⊆ Set.range U.ι := by
    rw [Scheme.range_fromSpecStalk, Scheme.Opens.range_ι]
    exact fun z hz ↦ hz.mem_open U.isOpen hy
  let k := IsOpenImmersion.lift U.ι (Y.fromSpecStalk y) hsub
  have hk : k ≫ U.ι = Y.fromSpecStalk y := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback (pullback.fst f (Y.fromSpecStalk y)) (pullback.snd f (Y.fromSpecStalk y))
      f (k ≫ U.ι) := hk ▸ IsPullback.of_hasPullback f _
  have R := isPullback_morphismRestrict f U
  let l := R.lift (pullback.snd f (Y.fromSpecStalk y) ≫ k) (pullback.fst f (Y.fromSpecStalk y))
    (by simpa using sq.w.symm)
  have sq' : IsPullback l (pullback.snd f (Y.fromSpecStalk y)) (f ∣_ U) k :=
    IsPullback.of_right (by rw [R.lift_snd]; exact sq) (R.lift_fst _ _ _) R.flip
  exact MorphismProperty.of_isPullback sq' hP

variable [QuasiCompact f] [QuasiSeparated f] (y : Y)

include f in
private lemma compactSpace_quasiSeparatedSpace (V : Y.Opens) (hV : IsAffineOpen V) :
    CompactSpace (f ⁻¹ᵁ V : Scheme.{u}) ∧ QuasiSeparatedSpace (f ⁻¹ᵁ V : Scheme.{u}) := by
  have : IsAffine (V : Scheme.{u}) := hV
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (f ∣_ V),
    quasiSeparatedSpace_of_quasiSeparated (f ∣_ V)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **VIII.6.5** for "quasi-affine": let `f : X ⟶ Y` be quasi-compact and quasi-separated, and `y ∈ Y`. Then `X` is
quasi-affine over a neighbourhood of `y` if and only if `X ×_Y Spec 𝒪_{Y,y}` is quasi-affine over
`Spec 𝒪_{Y,y}`. SGA asks that `Y` is locally noetherian and `f` of finite type. -/
theorem exists_isQuasiAffineMorphism_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsQuasiAffineMorphism (f ∣_ U)) ↔
      IsQuasiAffineMorphism (pullback.snd f (Y.fromSpecStalk y)) := by
  refine ⟨fun ⟨U, hy, hU⟩ ↦ pullback_fromSpecStalk_of_morphismRestrict f @IsQuasiAffineMorphism hy hU,
    fun h ↦ ?_⟩
  have : (Scheme.preimageCone y f).pt.IsQuasiAffine :=
    isQuasiAffine_of_isQuasiAffineMorphism (pullback.snd f (Y.fromSpecStalk y))
  have : ∀ V, CompactSpace ((Scheme.preimageDiagram y f).obj V) := fun V ↦
    (compactSpace_quasiSeparatedSpace f V.1 V.2.1).1
  have : ∀ V, QuasiSeparatedSpace ((Scheme.preimageDiagram y f).obj V) := fun V ↦
    (compactSpace_quasiSeparatedSpace f V.1 V.2.1).2
  obtain ⟨V, hV⟩ := Scheme.exists_isQuasiAffine_of_isLimit (Scheme.preimageDiagram y f)
    (Scheme.preimageCone y f) (Scheme.isLimitPreimageCone y f)
  have : IsAffine (V.1 : Scheme.{u}) := V.2.1
  exact ⟨V.1, V.2.2, (isQuasiAffineMorphism_iff_isQuasiAffine (f ∣_ V.1)).mpr hV⟩

set_option backward.isDefEq.respectTransparency false in
/-- **VIII.6.5** for "affine": let `f : X ⟶ Y` be quasi-compact and quasi-separated, and `y ∈ Y`. Then `X` is affine
over a neighbourhood of `y` if and only if `X ×_Y Spec 𝒪_{Y,y}` is affine over `Spec 𝒪_{Y,y}`. -/
theorem exists_isAffineHom_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsAffineHom (f ∣_ U)) ↔
      IsAffineHom (pullback.snd f (Y.fromSpecStalk y)) := by
  refine ⟨fun ⟨U, hy, hU⟩ ↦ pullback_fromSpecStalk_of_morphismRestrict f @IsAffineHom hy hU,
    fun h ↦ ?_⟩
  have : IsAffine (Scheme.preimageCone y f).pt :=
    isAffine_of_isAffineHom (pullback.snd f (Y.fromSpecStalk y))
  have : ∀ V, CompactSpace ((Scheme.preimageDiagram y f).obj V) := fun V ↦
    (compactSpace_quasiSeparatedSpace f V.1 V.2.1).1
  have : ∀ V, QuasiSeparatedSpace ((Scheme.preimageDiagram y f).obj V) := fun V ↦
    (compactSpace_quasiSeparatedSpace f V.1 V.2.1).2
  obtain ⟨V, hV⟩ := Scheme.exists_isAffine_of_isLimit (Scheme.preimageDiagram y f)
    (Scheme.preimageCone y f) (Scheme.isLimitPreimageCone y f)
  have : IsAffine (V.1 : Scheme.{u}) := V.2.1
  exact ⟨V.1, V.2.2, (HasAffineProperty.iff_of_isAffine (P := @IsAffineHom)).mpr hV⟩

end SGA.SGA1.ExposeVIII
