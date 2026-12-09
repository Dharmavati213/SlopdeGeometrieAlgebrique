/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Geometry.RingedSpace.PresheafedSpace.HasColimits
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# SGA 3, Exposé V, 1.2 (i): cokernels in ringed spaces and in schemes

* `isColimitOfIsColimitSchemeToSheafedSpace`: **1.2 (i)**: a cokernel in ringed spaces of two
  morphisms of schemes, if it is a morphism of schemes, is their cokernel in schemes.

Ringed spaces are mathlib's `SheafedSpace CommRingCat`. Missing: 1.1 (restriction to a saturated
open) and 1.2 (ii) (gluing local cokernels).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeV

/-- Schemes as sheafed spaces. -/
noncomputable abbrev schemeToSheafedSpace : Scheme.{u} ⥤ SheafedSpace CommRingCat.{u} :=
  Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace

/-- **V 1.2 (i)**: let `d₀, d₁ : X₁ ⟶ X₀` be morphisms of schemes and `p : X₀ ⟶ Y` a morphism of
schemes which is their cokernel in ringed spaces (sheafed spaces of commutative rings). Then `p` is
their cokernel in schemes.

As in SGA: a cofork `q : X₀ ⟶ Z` of schemes factors uniquely as `r ∘ p` with `r` a morphism of
ringed spaces; `p` is surjective (an epimorphism of ringed spaces is surjective on points), so each
stalk map of `r` is followed by a local stalk map of `p` with local composite, hence is local. -/
noncomputable def isColimitOfIsColimitSchemeToSheafedSpace {X₁ X₀ Y : Scheme.{u}} {d₀ d₁ : X₁ ⟶ X₀}
    {p : X₀ ⟶ Y} (w : d₀ ≫ p = d₁ ≫ p)
    (h : IsColimit (Cofork.ofπ (schemeToSheafedSpace.map p)
      (by rw [← Functor.map_comp, w, Functor.map_comp]))) :
    IsColimit (Cofork.ofπ p w) := by
  -- `p` is surjective
  have hepi : Epi (schemeToSheafedSpace.map p) := Cofork.IsColimit.epi h
  have hepi' : Epi ((SheafedSpace.forget CommRingCat).map (schemeToSheafedSpace.map p)) :=
    inferInstance
  have hsurj : Function.Surjective p := (TopCat.epi_iff_surjective _).mp hepi'
  -- the map of sheafed spaces given by a cofork of schemes
  let r (s : Cofork d₀ d₁) : schemeToSheafedSpace.obj Y ⟶ schemeToSheafedSpace.obj s.pt :=
    h.desc (Cofork.ofπ (schemeToSheafedSpace.map s.π)
      (by rw [← Functor.map_comp, s.condition, Functor.map_comp]))
  have hr (s : Cofork d₀ d₁) : schemeToSheafedSpace.map p ≫ r s = schemeToSheafedSpace.map s.π :=
    Cofork.IsColimit.π_desc h
  -- it is local on stalks, because `p` is surjective and `s.π` is local
  have hloc (s : Cofork d₀ d₁) (y : Y) : IsLocalHom ((r s).hom.stalkMap y).hom := by
    obtain ⟨x₀, rfl⟩ := hsurj y
    let x : (schemeToSheafedSpace.obj X₀).toPresheafedSpace := x₀
    have hrh : (schemeToSheafedSpace.map p).hom ≫ (r s).hom = (schemeToSheafedSpace.map s.π).hom :=
      congrArg InducedCategory.Hom.hom (hr s)
    have h1 := PresheafedSpace.stalkMap.comp (schemeToSheafedSpace.map p).hom (r s).hom x
    have h2 := PresheafedSpace.stalkMap.congr_hom ((schemeToSheafedSpace.map p).hom ≫ (r s).hom)
      (schemeToSheafedSpace.map s.π).hom hrh x
    have hs : IsLocalHom ((schemeToSheafedSpace.map s.π).hom.stalkMap x).hom := s.π.toLRSHom.prop x₀
    have h3 : IsLocalHom (((schemeToSheafedSpace.map p).hom ≫ (r s).hom).stalkMap x).hom := by
      rw [h2, CommRingCat.hom_comp]
      have := isLocalHom_of_isIso (eqToHom (show (schemeToSheafedSpace.obj s.pt).presheaf.stalk
        (((schemeToSheafedSpace.map p).hom ≫ (r s).hom).base x) =
        (schemeToSheafedSpace.obj s.pt).presheaf.stalk
          ((schemeToSheafedSpace.map s.π).hom.base x) by
          rw [hrh]))
      infer_instance
    have h4 := congrArg (fun f : (schemeToSheafedSpace.obj s.pt).presheaf.stalk
        (((schemeToSheafedSpace.map p).hom ≫ (r s).hom).base x) ⟶
          (schemeToSheafedSpace.obj X₀).presheaf.stalk x ↦ IsLocalHom f.hom) h1
    exact @isLocalHom_of_comp _ _ _ _ _ _ _ ((schemeToSheafedSpace.map p).hom.stalkMap x).hom
      (cast h4 h3)
  let d (s : Cofork d₀ d₁) : Y ⟶ s.pt :=
    Scheme.forgetToLocallyRingedSpace.preimage (LocallyRingedSpace.homMk (r s) (hloc s))
  have hd (s : Cofork d₀ d₁) : schemeToSheafedSpace.map (d s) = r s := by
    simp only [d, schemeToSheafedSpace, Functor.comp_map, Functor.map_preimage]
    rfl
  refine Cofork.IsColimit.mk _ d (fun s ↦ ?_) (fun s m hm ↦ ?_)
  · apply schemeToSheafedSpace.map_injective
    rw [Functor.map_comp, hd]
    exact hr s
  · apply schemeToSheafedSpace.map_injective
    rw [hd]
    refine Cofork.IsColimit.hom_ext h ?_
    change schemeToSheafedSpace.map p ≫ _ = schemeToSheafedSpace.map p ≫ r s
    rw [hr, ← Functor.map_comp]
    exact congrArg schemeToSheafedSpace.map hm

end SGA.SGA3.ExposeV
