/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.SpreadingOutProperties

/-!
# SGA 1, VIII.6.5: the cases "radicial", "unramified" and "étale covering"

`SpreadingOutProperties` proves VIII.6.5 for nine properties. We add three more. A morphism of finite
presentation is radicial if and only if its diagonal is surjective, and unramified if and only if its diagonal is an
open immersion. So we first show: if a property descends to a finite stage along limits, so does the property "the
diagonal has this property" (`limitDescends_diagonal`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

set_option backward.isDefEq.respectTransparency false in
/-- If `P` descends to a finite stage along limits of schemes, so does the property "the diagonal has `P`". -/
theorem limitDescends_diagonal {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hP : Scheme.LimitDescendsStatement.{u} P) : Scheme.LimitDescendsStatement.{u} P.diagonal := by
  intro I _ _ E _ _ _ c hc j X Xj qj _ _ _ e q h hq
  have hZ := IsPullback.pullback_map_fst h h
  have hY := h.diagonal
  obtain ⟨k, hk⟩ := Scheme.limitDescends_relative hP hc
    (pullback.fst qj qj ≫ qj) (pullback.diagonal qj) hZ hY hq
  refine ⟨k.left, k.hom, ?_⟩
  have hk' := (IsPullback.of_hasPullback qj (E.map k.hom))
  have hW := IsPullback.pullback_map_fst hk' hk'
  have hD := hk'.diagonal
  have h1 := Scheme.pullback_snd_comp_of_isStableUnderBaseChange (pullback.diagonal qj)
    hW.isoPullback.hom (pullback.fst (pullback.fst qj qj ≫ qj) (E.map k.hom)) hk
  rw [IsPullback.isoPullback_hom_fst] at h1
  exact (MorphismProperty.arrow_mk_iso_iff P
    (Arrow.isoMk (hD.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)) (Iso.refl _)
      (by simp))).mpr h1

/-- If `P` and `Q` descend to a finite stage along limits of schemes, so does "`P` and `Q`". -/
theorem limitDescends_inf {P Q : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [Q.IsStableUnderBaseChange] (hP : Scheme.LimitDescendsStatement.{u} P)
    (hQ : Scheme.LimitDescendsStatement.{u} Q) : Scheme.LimitDescendsStatement.{u} (P ⊓ Q) := by
  intro I _ _ E _ _ _ c hc j X Xj qj _ _ _ e q h hq
  obtain ⟨k, g, hk⟩ := hP E c hc qj e q h hq.1
  obtain ⟨l, g', hl⟩ := hQ E c hc qj e q h hq.2
  obtain ⟨m, a, b, hab⟩ := IsCofiltered.cospan g g'
  exact ⟨m, a ≫ g,
    Scheme.of_pullback_snd_eq (E.map_comp a g).symm
      (Scheme.pullback_snd_comp_of_isStableUnderBaseChange qj (E.map a) (E.map g) hk),
    Scheme.of_pullback_snd_eq ((E.map_comp b g').symm.trans (congrArg E.map hab.symm))
      (Scheme.pullback_snd_comp_of_isStableUnderBaseChange qj (E.map b) (E.map g') hl)⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
  [QuasiSeparated f] (y : Y)

/-- VIII.6.5 for "radicial". -/
theorem exists_universallyInjective_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ UniversallyInjective (f ∣_ U)) ↔
      UniversallyInjective (pullback.snd f (Y.fromSpecStalk y)) := by
  have h : Scheme.LimitDescendsStatement.{u} @UniversallyInjective := by
    rw [universallyInjective_eq_diagonal]
    exact limitDescends_diagonal Scheme.limitDescends_surjective
  exact exists_morphismRestrict_iff_of_limitDescends h f y

/-- VIII.6.5 for "unramified". -/
theorem exists_formallyUnramified_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ FormallyUnramified (f ∣_ U)) ↔
      FormallyUnramified (pullback.snd f (Y.fromSpecStalk y)) := by
  have key {X Y : Scheme.{u}} (g : X ⟶ Y) [LocallyOfFiniteType g] :
      FormallyUnramified g ↔ MorphismProperty.diagonal @IsOpenImmersion g :=
    ⟨fun _ ↦ inferInstanceAs (IsOpenImmersion (pullback.diagonal g)), fun h ↦
      have : IsOpenImmersion (pullback.diagonal g) := h
      inferInstance⟩
  have h := exists_morphismRestrict_iff_of_limitDescends
    (limitDescends_diagonal Scheme.limitDescends_isOpenImmersion) f y
  rw [key, ← h]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦ key _

/-- VIII.6.5 for "finite and étale". -/
theorem exists_isFinite_etale_morphismRestrict_iff :
    (∃ U : Y.Opens, y ∈ U ∧ IsFinite (f ∣_ U) ∧ Etale (f ∣_ U)) ↔
      IsFinite (pullback.snd f (Y.fromSpecStalk y)) ∧ Etale (pullback.snd f (Y.fromSpecStalk y)) :=
  have : MorphismProperty.IsStableUnderBaseChange
      (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}) := MorphismProperty.IsStableUnderBaseChange.inf
  exists_morphismRestrict_iff_of_limitDescends
    (P := (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}))
    (limitDescends_inf Scheme.limitDescends_isFinite Scheme.limitDescends_etale) f y

end SGA.SGA1.ExposeVIII
