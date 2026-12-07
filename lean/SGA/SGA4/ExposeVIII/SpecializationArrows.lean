/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SpecializationLifting

/-!
# SGA 4 VIII 7.2–7.6: specialization arrows

Let `ξ` and `ξ'` be geometric points of a scheme `X`. A specialization arrow from `ξ'` to `ξ` is an `X`-morphism between the
strict localizations, from that at `ξ'` to that at `ξ` (7.2).

* 7.3: let `Z` be weakly étale over `X`. The `X`-morphisms from the strict localization at `ξ'` to `Z` are the `X`-morphisms from
  `ξ'` to `Z`. They exist iff the image of `ξ'` is in the image of `Z`. The strict localizations of `Z` are those of `X`. SGA takes
  for `Z` a limit of étale `X`-schemes. Such a `Z` is weakly étale.
* 7.4: specialization arrows from `ξ'` to `ξ` are `X`-morphisms from `ξ'` to the strict localization at `ξ`.
* 7.5: there is a specialization arrow iff the image of `ξ` is in the closure of the image of `ξ'`.
* 7.6: the geometric points of the strict localization at `ξ` are the geometric points of `X` with a specialization arrow to `ξ`.

The geometric points have separably closed fields.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeVIII

section Lifts

variable {X Z : Scheme.{u}} (g : Z ⟶ X) [WeaklyEtale g] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A weakly étale morphism does not change the residue field of the strict localization. -/
theorem toField_mem_range_of_weaklyEtale (t : Spec (.of Ω) ⟶ Z) (z : t.strictLocalization) :
    t.strictLocalizationToField z ∈ Set.range (t ≫ g).strictLocalizationToField := by
  have h1 := g.isIso_strictLocalizationMap_of_weaklyEtale t
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g.strictLocalizationMap t)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (inv (g.strictLocalizationMap t))
  have h3 : ψ ≫ φ = 𝟙 _ := Spec.map_injective (by rw [Spec.map_comp, hφ, hψ, Spec.map_id, IsIso.hom_inv_id])
  have h4 : φ ≫ t.strictLocalizationToField = (t ≫ g).strictLocalizationToField := Spec.map_injective (by
    rw [Spec.map_comp, hφ]
    exact Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap t g)
  refine ⟨ψ z, ?_⟩
  have h5 : ψ ≫ (t ≫ g).strictLocalizationToField = t.strictLocalizationToField := by
    rw [← h4, reassoc_of% h3]
  exact congr($h5 z)

/-- VIII.7.3 a): for `Z` weakly étale over `X`, a geometric point of `Z` extends in exactly one way to the strict localization of
`X`. -/
theorem existsUnique_extension (t : Spec (.of Ω) ⟶ Z) : ∃! φ : Spec (t ≫ g).strictLocalization ⟶ Z,
    φ ≫ g = (t ≫ g).fromSpecStrictLocalization ∧ (t ≫ g).toSpecStrictLocalization ≫ φ = t := by
  have h1 := g.isIso_strictLocalizationMap_of_weaklyEtale t
  have h2 := Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap t g
  have h3 := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization t g
  refine ⟨inv (g.strictLocalizationMap t) ≫ t.fromSpecStrictLocalization, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← h3, IsIso.inv_hom_id_assoc]
  · rw [← h2, Category.assoc, IsIso.hom_inv_id_assoc, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]
  · rintro φ ⟨hφ₁, hφ₂⟩
    obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := t.existsUnique_lift_strictLocalization (t ≫ g).strictLocalizationToField φ hφ₂
      (toField_mem_range_of_weaklyEtale g t)
    have h4 : ψ ≫ g.strictLocalizationMap t = 𝟙 _ := by
      refine (t ≫ g).eq_id_of_strictLocalization ?_ ?_
      · rw [Category.assoc, h3, reassoc_of% hψ₁, hφ₁]
      · have h5 : (t ≫ g).toSpecStrictLocalization ≫ ψ = t.toSpecStrictLocalization := hψ₂
        rw [reassoc_of% h5, h2]
    have h6 : ψ = inv (g.strictLocalizationMap t) := IsIso.eq_inv_of_inv_hom_id h4
    rw [← hψ₁, h6]

/-- VIII.7.3 a), as a bijection: for `Z` weakly étale over `X` and a geometric point `ξ` of `X`, the `X`-morphisms from the strict
localization at `ξ` to `Z` are the `X`-morphisms from `ξ` to `Z`. -/
theorem bijective_restrict (ξ : Spec (.of Ω) ⟶ X) :
    Function.Bijective (fun φ : {φ : Spec ξ.strictLocalization ⟶ Z // φ ≫ g = ξ.fromSpecStrictLocalization} =>
      (⟨ξ.toSpecStrictLocalization ≫ φ.1, by
        rw [Category.assoc, φ.2, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]⟩ :
        {t : Spec (.of Ω) ⟶ Z // t ≫ g = ξ})) := by
  constructor
  · rintro ⟨φ, hφ⟩ ⟨φ', hφ'⟩ h
    have h1 : ξ.toSpecStrictLocalization ≫ φ = ξ.toSpecStrictLocalization ≫ φ' := congrArg Subtype.val h
    obtain ⟨t, ht⟩ : ∃ t, t = ξ.toSpecStrictLocalization ≫ φ := ⟨_, rfl⟩
    have htg : ξ = t ≫ g := by
      rw [ht, Category.assoc, hφ, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]
    subst htg
    exact Subtype.ext ((existsUnique_extension g t).unique ⟨hφ, ht.symm⟩ ⟨hφ', h1.symm.trans ht.symm⟩)
  · rintro ⟨t, rfl⟩
    obtain ⟨φ, ⟨h1, h2⟩, -⟩ := existsUnique_extension g t
    exact ⟨⟨φ, h1⟩, Subtype.ext h2⟩

/-- A geometric point lifts along a weakly étale morphism as soon as its image does. -/
theorem exists_lift_of_mem_range (ξ : Spec (.of Ω) ⟶ X) (h : ξ.imagePoint ∈ Set.range g) : ∃ t : Spec (.of Ω) ⟶ Z, t ≫ g = ξ := by
  obtain ⟨z, hz⟩ := h
  -- The fibre product is weakly étale over the field, and it has a point `w`.
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := ξ) z (closedPoint Ω)
    (hz.trans (ξ.apply_eq_imagePoint (closedPoint Ω)).symm)
  let P := pullback g ξ
  have hP : WeaklyEtale (pullback.snd g ξ) := inferInstance
  have hw : WeaklyEtale (P.fromSpecStalk w) := weaklyEtale_fromSpecStalk P w
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (P.fromSpecStalk w ≫ pullback.snd g ξ)
  let : Algebra Ω (P.presheaf.stalk w) := φ.hom.toAlgebra
  have hφw : Algebra.WeaklyEtale Ω (P.presheaf.stalk w) := (weaklyEtale_specMap_iff φ).1 (by
    rw [hφ]
    infer_instance)
  have hloc : IsLocalHom (algebraMap Ω (P.presheaf.stalk w)) := by
    refine ⟨fun a ha => ?_⟩
    rw [isUnit_iff_ne_zero]
    rintro rfl
    rw [map_zero] at ha
    exact not_isUnit_zero ha
  have hsep : IsSepClosed (ResidueField Ω) :=
    IsSepClosed.of_ringEquiv' (RingEquiv.ofBijective (residue Ω) ⟨(residue Ω).injective, residue_surjective⟩)
  have hb : Function.Bijective φ.hom := bijective_algebraMap_of_weaklyEtale_of_isLocalHom Ω (P.presheaf.stalk w) hφw
  have hi : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
  refine ⟨inv (Spec.map φ) ≫ P.fromSpecStalk w ≫ pullback.fst g ξ, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (P.fromSpecStalk w), ← hφ, IsIso.inv_hom_id_assoc]

/-- VIII.7.3 b): for `Z` weakly étale over `X`, there is an `X`-morphism from the strict localization at `ξ` to `Z` iff the image of
`ξ` is in the image of `Z`. -/
theorem exists_restrict_iff (ξ : Spec (.of Ω) ⟶ X) :
    (∃ φ : Spec ξ.strictLocalization ⟶ Z, φ ≫ g = ξ.fromSpecStrictLocalization) ↔ ξ.imagePoint ∈ Set.range g := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ (closedPoint ξ.strictLocalization), (Scheme.Hom.comp_apply φ g _).symm.trans
      (congr($hφ (closedPoint ξ.strictLocalization)).trans ξ.fromSpecStrictLocalization_closedPoint)⟩
  · intro h
    obtain ⟨t, ht⟩ := exists_lift_of_mem_range g ξ h
    obtain ⟨φ, -⟩ := (bijective_restrict g ξ).2 ⟨t, ht⟩
    exact ⟨φ.1, φ.2⟩

/-- VIII.7.3 c): the strict localizations of a weakly étale `X`-scheme `Z` are strict localizations of `X`. -/
theorem exists_iso_strictLocalization (t : Spec (.of Ω) ⟶ Z) :
    ∃ e : Spec t.strictLocalization ≅ Spec (t ≫ g).strictLocalization,
      e.hom ≫ (t ≫ g).fromSpecStrictLocalization = t.fromSpecStrictLocalization ≫ g := by
  have h1 := g.isIso_strictLocalizationMap_of_weaklyEtale t
  exact ⟨asIso (g.strictLocalizationMap t), Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization t g⟩

end Lifts

section Arrows

variable {X : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω']

/-- VIII.7.2: a specialization arrow from `ξ'` to `ξ` is an `X`-morphism from the strict localization at `ξ'` to that at `ξ`. -/
abbrev SpecializationArrow (ξ' : Spec (.of Ω') ⟶ X) (ξ : Spec (.of Ω) ⟶ X) : Type u :=
  {φ : Spec ξ'.strictLocalization ⟶ Spec ξ.strictLocalization //
    φ ≫ ξ.fromSpecStrictLocalization = ξ'.fromSpecStrictLocalization}

/-- VIII.7.4: the specialization arrows from `ξ'` to `ξ` are the `X`-morphisms from `ξ'` to the strict localization at `ξ`. -/
theorem bijective_specializationArrow (ξ' : Spec (.of Ω') ⟶ X) (ξ : Spec (.of Ω) ⟶ X) :
    Function.Bijective (fun φ : SpecializationArrow ξ' ξ =>
      (⟨ξ'.toSpecStrictLocalization ≫ φ.1, by
        rw [Category.assoc, φ.2, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]⟩ :
        {t : Spec (.of Ω') ⟶ Spec ξ.strictLocalization // t ≫ ξ.fromSpecStrictLocalization = ξ'})) :=
  bijective_restrict ξ.fromSpecStrictLocalization ξ'

/-- VIII.7.5: there is a specialization arrow from `ξ'` to `ξ` iff the image of `ξ` is in the closure of the image of `ξ'`. -/
theorem nonempty_specializationArrow_iff (ξ' : Spec (.of Ω') ⟶ X) (ξ : Spec (.of Ω) ⟶ X) :
    Nonempty (SpecializationArrow ξ' ξ) ↔ ξ'.imagePoint ⤳ ξ.imagePoint := by
  have hcl : ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization) = ξ.imagePoint :=
    ξ.fromSpecStrictLocalization_closedPoint
  constructor
  · rintro ⟨φ, hφ⟩
    have h1 : ξ.fromSpecStrictLocalization (φ (closedPoint ξ'.strictLocalization)) = ξ'.imagePoint :=
      (Scheme.Hom.comp_apply φ ξ.fromSpecStrictLocalization _).symm.trans
        (congr($hφ (closedPoint ξ'.strictLocalization)).trans ξ'.fromSpecStrictLocalization_closedPoint)
    rw [← h1, ← hcl]
    exact (specializes_closedPoint _).map ξ.fromSpecStrictLocalization.continuous
  · intro h
    have hflat : Flat ξ.fromSpecStrictLocalization := by
      rw [Scheme.Hom.fromSpecStrictLocalization]
      have : Flat (Spec.map ξ.toStrictLocalization) := by
        rw [Flat.SpecMap_iff]
        exact RingHom.flat_algebraMap_iff.2 inferInstance
      infer_instance
    obtain ⟨w, -, hw⟩ := Flat.generalizingMap ξ.fromSpecStrictLocalization
      (hcl.symm ▸ h : ξ'.imagePoint ⤳ ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization))
    obtain ⟨φ, hφ⟩ := (exists_restrict_iff ξ.fromSpecStrictLocalization ξ').2 ⟨w, hw⟩
    exact ⟨⟨φ, hφ⟩⟩

/-- VIII.7.6, on objects: a geometric point of the strict localization at `ξ` is the same as a geometric point `ξ'` of `X` with a
specialization arrow from `ξ'` to `ξ`. -/
theorem bijective_points_strictLocalization (ξ : Spec (.of Ω) ⟶ X) :
    Function.Bijective (fun p : Σ ξ' : Spec (.of Ω') ⟶ X, SpecializationArrow ξ' ξ =>
      p.1.toSpecStrictLocalization ≫ p.2.1) := by
  constructor
  · rintro ⟨ξ₁, φ₁⟩ ⟨ξ₂, φ₂⟩ h
    have h1 : ∀ p : Σ ξ' : Spec (.of Ω') ⟶ X, SpecializationArrow ξ' ξ,
        (p.1.toSpecStrictLocalization ≫ p.2.1) ≫ ξ.fromSpecStrictLocalization = p.1 := fun p => by
      rw [Category.assoc, p.2.2, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]
    obtain rfl : ξ₁ = ξ₂ := by
      have h2 := h1 ⟨ξ₁, φ₁⟩
      have h3 := h1 ⟨ξ₂, φ₂⟩
      exact h2.symm.trans ((congrArg (fun r => r ≫ ξ.fromSpecStrictLocalization) h).trans h3)
    exact congrArg _ ((bijective_specializationArrow ξ₁ ξ).1 (Subtype.ext h))
  · intro t
    obtain ⟨φ, hφ⟩ := (bijective_specializationArrow (t ≫ ξ.fromSpecStrictLocalization) ξ).2 ⟨t, rfl⟩
    exact ⟨⟨_, φ⟩, congrArg Subtype.val hφ⟩

/-- VIII.7.6, the last remark: the strict localization of `X` at `ξ'` is the strict localization of the strict localization at `ξ`,
at the point that corresponds to `ξ'`. -/
theorem exists_iso_strictLocalization_of_point (ξ : Spec (.of Ω) ⟶ X) (t : Spec (.of Ω') ⟶ Spec ξ.strictLocalization) :
    ∃ e : Spec t.strictLocalization ≅ Spec (t ≫ ξ.fromSpecStrictLocalization).strictLocalization,
      e.hom ≫ (t ≫ ξ.fromSpecStrictLocalization).fromSpecStrictLocalization =
        t.fromSpecStrictLocalization ≫ ξ.fromSpecStrictLocalization :=
  exists_iso_strictLocalization ξ.fromSpecStrictLocalization t

end Arrows

end SGA.SGA4.ExposeVIII
