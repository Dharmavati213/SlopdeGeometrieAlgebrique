/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.StrictLocalizationFunctorial

/-!
# SGA 4, Exposé VIII, 7.1: isomorphisms of strict localizations

A geometric point `ξ : Spec Ω ⟶ X` over the point `x` is separable algebraic if `Ω` is separable algebraic over the residue field of `x`
(`IsSeparableAlgebraic`).

VIII 7.1: `ξ ↦` (strict localization of `X` at `ξ`) is an equivalence from the category of separable algebraic geometric points, with the
isomorphisms over `X` as arrows, to the category of strict localizations of `X`, with the isomorphisms over `X` as arrows. Here:

* an isomorphism of strict localizations comes from one isomorphism of geometric points, and only one
  (`existsUnique_iso_of_iso_strictLocalization`);
* an isomorphism of geometric points comes from one isomorphism of strict localizations, and only one
  (`existsUnique_iso_strictLocalization`).

The fields need not be separably closed.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

namespace SGA.SGA4.ExposeVIII

attribute [local instance] Scheme.Hom.residueFieldAlgebra Scheme.Hom.stalkAlgebra Scheme.Hom.isScalarTower_stalkAlgebra

/-- VIII.7.1: the geometric point `ξ : Spec Ω ⟶ X` is separable algebraic: `Ω` is a separable algebraic extension of the residue field of the image of
`ξ`. -/
def IsSeparableAlgebraic {X : Scheme.{u}} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) : Prop :=
  Algebra.IsSeparable (ResidueField (X.presheaf.stalk ξ.imagePoint)) Ω

variable {X : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω'] {ξ : Spec (.of Ω) ⟶ X} {η : Spec (.of Ω') ⟶ X}

/-- If `ξ` is separable algebraic, every element of `Ω` is the value of an element of the strict localization. -/
theorem IsSeparableAlgebraic.surjective (h : IsSeparableAlgebraic ξ) : Function.Surjective ξ.strictLocalizationToField.hom :=
  have : Algebra.IsSeparable (ResidueField (X.presheaf.stalk ξ.imagePoint)) Ω := h
  StrictHenselization.pointHom_surjective_of_isSeparable _ _

/-- If `η` is separable algebraic, `Spec Ω'` is a subscheme of the strict localization at `η`. -/
theorem IsSeparableAlgebraic.mono (h : IsSeparableAlgebraic η) : Mono η.toSpecStrictLocalization := by
  have : IsClosedImmersion η.toSpecStrictLocalization := IsClosedImmersion.spec_of_surjective _ h.surjective
  infer_instance

/-- A local map `φ` of strict localizations induces a map of geometric points, if the second point is separable algebraic. -/
theorem exists_fac_of_isLocalHom (hη : IsSeparableAlgebraic η) (φ : η.strictLocalization ⟶ ξ.strictLocalization) [IsLocalHom φ.hom] :
    ∃ b : Spec (.of Ω) ⟶ Spec (.of Ω'), ξ.toSpecStrictLocalization ≫ Spec.map φ = b ≫ η.toSpecStrictLocalization := by
  have hker : RingHom.ker η.strictLocalizationToField.hom ≤ RingHom.ker (φ ≫ ξ.strictLocalizationToField).hom := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    by_contra hne
    have h₁ : IsUnit ((φ ≫ ξ.strictLocalizationToField).hom z) := isUnit_iff_ne_zero.2 hne
    have h₂ : IsUnit (φ.hom z) := isUnit_of_map_unit ξ.strictLocalizationToField.hom _ h₁
    have h₃ : IsUnit z := isUnit_of_map_unit φ.hom _ h₂
    have h₄ := h₃.map η.strictLocalizationToField.hom
    rw [hz] at h₄
    exact not_isUnit_zero h₄
  let g : Ω' →+* Ω := RingHom.liftOfSurjective η.strictLocalizationToField.hom hη.surjective ⟨_, hker⟩
  have hg : g.comp η.strictLocalizationToField.hom = (φ ≫ ξ.strictLocalizationToField).hom :=
    RingHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨Spec.map (CommRingCat.ofHom g), ?_⟩
  rw [Scheme.Hom.toSpecStrictLocalization, Scheme.Hom.toSpecStrictLocalization, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext hg.symm

/-- VIII.7.1: let `ξ` and `η` be separable algebraic geometric points of `X`. An isomorphism over `X` of the strict localizations comes from one
isomorphism over `X` of the geometric points, and only one. -/
theorem existsUnique_iso_of_iso_strictLocalization (hξ : IsSeparableAlgebraic ξ) (hη : IsSeparableAlgebraic η)
    (φ : Spec ξ.strictLocalization ≅ Spec η.strictLocalization) (hφ : φ.hom ≫ η.fromSpecStrictLocalization = ξ.fromSpecStrictLocalization) :
    ∃! a : Spec (.of Ω) ≅ Spec (.of Ω'), a.hom ≫ η = ξ ∧ ξ.toSpecStrictLocalization ≫ φ.hom = a.hom ≫ η.toSpecStrictLocalization := by
  have hmη := hη.mono
  have hmξ := hξ.mono
  have key {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] {ξ₁ : Spec (.of Ω₁) ⟶ X} {ξ₂ : Spec (.of Ω₂) ⟶ X} (h₂ : IsSeparableAlgebraic ξ₂)
      (ψ : Spec ξ₁.strictLocalization ≅ Spec ξ₂.strictLocalization) :
      ∃ b : Spec (.of Ω₁) ⟶ Spec (.of Ω₂), ξ₁.toSpecStrictLocalization ≫ ψ.hom = b ≫ ξ₂.toSpecStrictLocalization := by
    obtain ⟨f, hf⟩ := Spec.map_surjective ψ.hom
    have hiso : IsIso (Spec.map f) := hf ▸ ψ.isIso_hom
    have hfiso : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 (isIso_SpecMap_iff.1 hiso)
    have : IsLocalHom f.hom := ⟨fun z hz ↦ by
      have h := hz.map (inv f).hom
      have e : (inv f).hom (f.hom z) = z := congrArg (fun g ↦ g.hom z) (IsIso.hom_inv_id f)
      rwa [e] at h⟩
    obtain ⟨b, hb⟩ := exists_fac_of_isLocalHom (ξ := ξ₁) h₂ f
    exact ⟨b, hf ▸ hb⟩
  obtain ⟨b, hb⟩ := key hη φ
  obtain ⟨c, hc⟩ := key hξ φ.symm
  have hbc : b ≫ c = 𝟙 _ := by
    rw [← cancel_mono ξ.toSpecStrictLocalization, Category.assoc, ← hc, ← Category.assoc, ← hb, Category.assoc, Category.id_comp]
    simp
  have hcb : c ≫ b = 𝟙 _ := by
    rw [← cancel_mono η.toSpecStrictLocalization, Category.assoc, ← hb, ← Category.assoc, ← hc, Category.assoc, Category.id_comp]
    simp
  refine ⟨⟨b, c, hbc, hcb⟩, ⟨?_, hb⟩, fun a ha ↦ Iso.ext ?_⟩
  · have h₁ : b ≫ η = (b ≫ η.toSpecStrictLocalization) ≫ η.fromSpecStrictLocalization := by
      rw [Category.assoc, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]
    change b ≫ η = ξ
    rw [h₁, ← hb, Category.assoc, hφ, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization]
  · rw [← cancel_mono η.toSpecStrictLocalization]
    exact ha.2.symm.trans hb

/-- A map of geometric points which is an isomorphism gives a map of strict localizations. -/
theorem existsUnique_hom_strictLocalization (hξ : IsSeparableAlgebraic ξ) (a : Spec (.of Ω) ≅ Spec (.of Ω')) (ha : a.hom ≫ η = ξ) :
    ∃! ψ : Spec ξ.strictLocalization ⟶ Spec η.strictLocalization, ψ ≫ η.fromSpecStrictLocalization = ξ.fromSpecStrictLocalization ∧
      ξ.toSpecStrictLocalization ≫ ψ = a.hom ≫ η.toSpecStrictLocalization := by
  obtain ⟨f, hf⟩ := Spec.map_surjective a.inv
  have hiso : IsIso (Spec.map f) := hf ▸ a.isIso_inv
  have hfiso : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 (isIso_SpecMap_iff.1 hiso)
  let α : ξ.strictLocalization ⟶ .of Ω' := ξ.strictLocalizationToField ≫ f
  have hα : Spec.map α = a.inv ≫ ξ.toSpecStrictLocalization := by
    rw [Spec.map_comp, hf]
    rfl
  have : IsLocalHom α.hom := ⟨fun z hz ↦ by
    have h := hz.map (inv f).hom
    have e : (inv f).hom (α.hom z) = ξ.strictLocalizationToField.hom z :=
      congrArg (fun g ↦ g.hom (ξ.strictLocalizationToField.hom z)) (IsIso.hom_inv_id f)
    rw [e] at h
    exact isUnit_of_map_unit ξ.strictLocalizationToField.hom _ h⟩
  have hsurj : Function.Surjective α.hom := by
    have h₁ : Function.Surjective f.hom := ((ConcreteCategory.isIso_iff_bijective f).1 hfiso).2
    exact h₁.comp hξ.surjective
  have key := η.existsUnique_lift_strictLocalization α ξ.fromSpecStrictLocalization (by
    rw [hα, Category.assoc, Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization, ← ha, a.inv_hom_id_assoc]) fun z ↦ hsurj _
  have hiff (ψ : Spec ξ.strictLocalization ⟶ Spec η.strictLocalization) : Spec.map α ≫ ψ = η.toSpecStrictLocalization ↔
      ξ.toSpecStrictLocalization ≫ ψ = a.hom ≫ η.toSpecStrictLocalization := by
    rw [hα, Category.assoc, Iso.inv_comp_eq]
  simpa only [hiff] using key

/-- VIII.7.1: let `ξ` and `η` be separable algebraic geometric points of `X`. An isomorphism over `X` of the geometric points comes from one isomorphism
over `X` of the strict localizations, and only one. -/
theorem existsUnique_iso_strictLocalization (hξ : IsSeparableAlgebraic ξ) (hη : IsSeparableAlgebraic η)
    (a : Spec (.of Ω) ≅ Spec (.of Ω')) (ha : a.hom ≫ η = ξ) :
    ∃! φ : Spec ξ.strictLocalization ≅ Spec η.strictLocalization, φ.hom ≫ η.fromSpecStrictLocalization = ξ.fromSpecStrictLocalization ∧
      ξ.toSpecStrictLocalization ≫ φ.hom = a.hom ≫ η.toSpecStrictLocalization := by
  obtain ⟨ψ, ⟨hψ, hψ'⟩, huniq⟩ := existsUnique_hom_strictLocalization hξ a ha
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := existsUnique_hom_strictLocalization (ξ := η) (η := ξ) hη a.symm (by
    rw [← ha, Iso.symm_hom, a.inv_hom_id_assoc])
  refine ⟨⟨ψ, χ, ?_, ?_⟩, ⟨hψ, hψ'⟩, fun φ hφ ↦ Iso.ext (huniq φ.hom hφ)⟩
  · refine ξ.eq_id_of_strictLocalization (by rw [Category.assoc, hχ, hψ]) ?_
    rw [← Category.assoc, hψ', Category.assoc, hχ', Iso.symm_hom, a.hom_inv_id_assoc]
  · refine η.eq_id_of_strictLocalization (by rw [Category.assoc, hψ, hχ]) ?_
    rw [← Category.assoc, hχ', Category.assoc, hψ', Iso.symm_hom, a.inv_hom_id_assoc]

end SGA.SGA4.ExposeVIII
