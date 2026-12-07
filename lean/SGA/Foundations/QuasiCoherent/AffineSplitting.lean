/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.AffineOpenVanishing
import SGA.Foundations.Cohomology.QuasiCoherentKernel
import SGA.Foundations.Cohomology.Leray
import SGA.Foundations.Cohomology.LongExactSequence
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Sections over an affine chart and splittings of epimorphisms

Let `Y` be a scheme and `h : Spec R ⟶ Y` an open immersion (an affine chart of `Y`, with image the
affine open `V = h(Spec R)`). Taking sections of the restriction along `h`,
`Scheme.Modules.chartSections h : Y.Modules ⥤ ModuleCat R`, sends `M` to the `R`-module
`Γ(V, M)` (`chartSections_map_apply`). We show:

* `Scheme.Modules.shortExact_map_chartSections`: it is exact on short exact sequences whose
  first term is quasi-coherent (left exactness of sections and Serre's vanishing theorem
  `H¹(V, F) = 0` on the affine open `V`, EGA III 1.3.1);
* `Scheme.Modules.exists_comp_eq_id_of_projective`: on `Spec R`, an epimorphism `A ⟶ B` of
  quasi-coherent modules splits as soon as `Γ(Spec R, B)` is a projective `R`-module (the
  equivalence `M ↦ M^~` between `R`-modules and quasi-coherent modules, `tildeEquiv`, EGA I 1.3.8,
  [Stacks, Tag 01IB]);
* `Scheme.Modules.exists_restrict_comp_eq_id_of_projective`: hence an epimorphism `E ⟶ K` of
  quasi-coherent `𝒪_Y`-modules with `Γ(V, K)` projective splits after restriction along `h`;
* `Scheme.Modules.projective_chartSections_unit`: `Γ(V, 𝒪_Y) = R` is projective, and
  `chartSections h` is additive.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}}

/-- **Splitting on `Spec R`.** An epimorphism `p : A ⟶ B` of quasi-coherent modules on `Spec R`
whose target has projective global sections has a section. -/
theorem exists_comp_eq_id_of_projective {A B : (Spec R).Modules} [A.IsQuasicoherent]
    [B.IsQuasicoherent] (p : A ⟶ B) [Epi p] [Projective (moduleSpecΓFunctor.obj B)] :
    ∃ s : B ⟶ A, s ≫ p = 𝟙 B := by
  have hnat := (fromTildeΓNatTrans (R := R)).naturality p
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  have hA : IsIso (fromTildeΓNatTrans.app A) := isIso_fromTildeΓ_of_isQuasicoherent A
  have hB : IsIso (fromTildeΓNatTrans.app B) := isIso_fromTildeΓ_of_isQuasicoherent B
  have hepi : Epi ((tilde.functor R).map (moduleSpecΓFunctor.map p)) := by
    have : (tilde.functor R).map (moduleSpecΓFunctor.map p) =
        fromTildeΓNatTrans.app A ≫ p ≫ inv (fromTildeΓNatTrans.app B) := by
      rw [← reassoc_of% hnat, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have : Epi (moduleSpecΓFunctor.map p) := (tilde.functor R).epi_of_epi_map hepi
  let s₀ := Projective.factorThru (𝟙 (moduleSpecΓFunctor.obj B)) (moduleSpecΓFunctor.map p)
  refine ⟨inv (fromTildeΓNatTrans.app B) ≫ (tilde.functor R).map s₀ ≫ fromTildeΓNatTrans.app A,
    ?_⟩
  rw [Category.assoc, Category.assoc, ← hnat, ← Functor.map_comp_assoc,
    Projective.factorThru_comp, CategoryTheory.Functor.map_id, Category.id_comp,
    IsIso.inv_hom_id]

variable {Y : Scheme.{u}} (h : Spec R ⟶ Y) [IsOpenImmersion h]

/-- The sections over the affine chart `h : Spec R ⟶ Y`, as an `R`-module:
`M ↦ Γ(Spec R, M|_{Spec R}) = Γ(h(Spec R), M)`. -/
def chartSections : Y.Modules ⥤ ModuleCat R :=
  restrictFunctor h ⋙ moduleSpecΓFunctor

instance : (restrictFunctor h).Additive :=
  Functor.additive_of_iso (restrictFunctorIsoPullback h).symm

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts in
instance : (moduleSpecΓFunctor (R := R)).Additive :=
  have : PreservesLimits (moduleSpecΓFunctor (R := R)) :=
    (tilde.adjunction (R := R)).rightAdjoint_preservesLimits
  Functor.additive_of_preservesBinaryBiproducts _

instance : (chartSections h).Additive :=
  inferInstanceAs (restrictFunctor h ⋙ moduleSpecΓFunctor).Additive

lemma chartSections_map_apply {M N : Y.Modules} (φ : M ⟶ N)
    (x : (chartSections h).obj M) :
    ((chartSections h).map φ).hom x = φ.app (h ''ᵁ ⊤) x :=
  rfl

private lemma isAffineOpen_image_top : IsAffineOpen (h ''ᵁ ⊤) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange h

/-- Taking sections over an affine chart is exact on short exact sequences of `𝒪_Y`-modules
whose first term is quasi-coherent. -/
theorem shortExact_map_chartSections {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] : (S.map (chartSections h)).ShortExact := by
  have hsurj : Function.Surjective (S.g.app (h ''ᵁ ⊤)) :=
    TopCat.Sheaf.surjective_app_of_subsingleton_H'_one (shortExact_abShortComplex hS) _
      (H'_subsingleton_of_isAffineOpen S.X₁ (isAffineOpen_image_top h) 0)
  refine
    { exact := ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr
        (CohomologyAux.app_injective_of_shortExact hS (h ''ᵁ ⊤))
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hsurj }
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact CohomologyAux.exists_app_eq_of_shortExact hS (h ''ᵁ ⊤) x hx

/-- **Splitting over an affine chart.** If `π : E ⟶ K` is an epimorphism of quasi-coherent
`𝒪_Y`-modules and `Γ(h(Spec R), K)` is a projective `R`-module, then the restriction of `π` along
`h` has a section. -/
theorem exists_restrict_comp_eq_id_of_projective {E K : Y.Modules} [E.IsQuasicoherent]
    [K.IsQuasicoherent] (π : E ⟶ K) [Epi π] [Projective ((chartSections h).obj K)] :
    ∃ s : K.restrict h ⟶ E.restrict h, s ≫ (restrictFunctor h).map π = 𝟙 _ := by
  have : Projective (moduleSpecΓFunctor.obj (K.restrict h)) :=
    inferInstanceAs (Projective ((chartSections h).obj K))
  exact exists_comp_eq_id_of_projective ((restrictFunctor h).map π)

/-- `Γ(h(Spec R), 𝒪_Y) = R` is a projective `R`-module. -/
instance projective_chartSections_unit :
    Projective ((chartSections h).obj (SheafOfModules.unit Y.ringCatSheaf)) :=
  Projective.of_iso
    ((tilde.isoTop (ModuleCat.of R R)).trans
      (moduleSpecΓFunctor.mapIso (restrictUnitIso h)).symm)
    (inferInstance : Projective (ModuleCat.of R R))

end AlgebraicGeometry.Scheme.Modules
