/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitClosedImmersion
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.Foundations.Limits.PropertiesLimitFinite
import SGA.Foundations.Limits.PropertiesLimitProper
import SGA.Foundations.Limits.PropertiesLimitSeparated
import SGA.Foundations.Limits.PropertiesLimitSurjective
import SGA.SGA1.ExposeVIII.QuasiAffineSpreadingOut

/-!
# SGA 1, VIII.6.5: the cases "resp. …"

VIII.6.5 says: `X` is finite (resp. quasi-affine, resp. …) over a neighbourhood of `y` if and only if
`X ×_Y Spec 𝒪_{Y,y}` is finite (resp. quasi-affine, resp. …) over `Spec 𝒪_{Y,y}`. SGA does not say what
"…" stands for, and refers to EGA IV 8.

Here the statement is proved for these properties: separated, proper, surjective, étale, smooth,
monomorphism, open immersion, closed immersion, isomorphism. The cases "finite", "quasi-affine" and
"affine" are in `FiniteSpreadingOut` and `QuasiAffineSpreadingOut`.

SGA asks that `Y` is locally noetherian and `X` of finite type. We ask that `f` is of finite presentation
and quasi-separated, which follows.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

/-- **VIII.6.5** for any property `P` of morphisms which is stable under base change and which descends
to a finite stage along limits of schemes (`Scheme.LimitDescendsStatement`). -/
theorem exists_morphismRestrict_iff_of_limitDescends {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] (hP : Scheme.LimitDescendsStatement.{u} P) {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] (y : Y) :
    (∃ U : Y.Opens, y ∈ U ∧ P (f ∣_ U)) ↔ P (pullback.snd f (Y.fromSpecStalk y)) := by
  refine ⟨fun ⟨U, hy, hU⟩ ↦ pullback_fromSpecStalk_of_morphismRestrict f P hy hU, fun h ↦ ?_⟩
  obtain ⟨V⟩ : Nonempty (Y.AffineNhds y) := inferInstance
  have : ∀ U : Y.AffineNhds y, CompactSpace ((Y.affineNhdsDiagram y).obj U) := fun U ↦
    isCompact_iff_compactSpace.mp U.isAffineOpen.isCompact
  have : ∀ U : Y.AffineNhds y, QuasiSeparatedSpace ((Y.affineNhdsDiagram y).obj U) := fun U ↦
    inferInstanceAs (QuasiSeparatedSpace U.1)
  obtain ⟨W, g, hW⟩ := hP (Y.affineNhdsDiagram y) (Y.stalkCone y) (Y.isLimitStalkCone y)
    (j := V) (f ∣_ V.1) ((Scheme.preimageCone y f).π.app V) (pullback.snd f (Y.fromSpecStalk y))
    (Scheme.isPullback_preimageCone_π_app y f V) h
  refine ⟨W.1, W.2.2, ?_⟩
  let e := (Scheme.isPullback_preimageDiagram_map y f g).flip
  have he : e.isoPullback.hom ≫ pullback.snd (f ∣_ V.1) ((Y.affineNhdsDiagram y).map g) =
      f ∣_ W.1 := e.isoPullback_hom_snd
  rw [← he]
  exact (P.cancel_left_of_respectsIso _ _).mpr hW

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
  [QuasiSeparated f] (y : Y)

/-- VIII.6.5 for "separated". -/
theorem exists_isSeparated_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsSeparated (f ∣_ U)) ↔
      IsSeparated (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_isSeparated f y

/-- VIII.6.5 for "proper". -/
theorem exists_isProper_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsProper (f ∣_ U)) ↔ IsProper (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.properLimitStatement f y

/-- VIII.6.5 for "surjective". -/
theorem exists_surjective_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ Surjective (f ∣_ U)) ↔
      Surjective (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_surjective f y

/-- VIII.6.5 for "étale". -/
theorem exists_etale_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ Etale (f ∣_ U)) ↔ Etale (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_etale f y

/-- VIII.6.5 for "smooth". -/
theorem exists_smooth_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ Smooth (f ∣_ U)) ↔ Smooth (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_smooth f y

/-- VIII.6.5 for "monomorphism". -/
theorem exists_mono_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ Mono (f ∣_ U)) ↔ Mono (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_mono f y

/-- VIII.6.5 for "open immersion". -/
theorem exists_isOpenImmersion_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsOpenImmersion (f ∣_ U)) ↔
      IsOpenImmersion (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_isOpenImmersion f y

/-- VIII.6.5 for "closed immersion". -/
theorem exists_isClosedImmersion_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsClosedImmersion (f ∣_ U)) ↔
      IsClosedImmersion (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_isClosedImmersion f y

/-- VIII.6.5 for "isomorphism". -/
theorem exists_isIso_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsIso (f ∣_ U)) ↔ IsIso (pullback.snd f (Y.fromSpecStalk y)) :=
  exists_morphismRestrict_iff_of_limitDescends Scheme.limitDescends_isIso f y

end SGA.SGA1.ExposeVIII
