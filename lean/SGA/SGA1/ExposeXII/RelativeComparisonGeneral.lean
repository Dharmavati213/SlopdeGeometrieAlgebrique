/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticUniversalComparison
import SGA.SGA1.ExposeXII.DerivedSquareLocal
import SGA.SGA1.ExposeXII.RelativeComparisonProper

/-!
# SGA 1, XII.4.1 and XII.4.2 for schemes that need not be separated

Let `X`, `Y` be schemes locally of finite type over `ℂ`, not necessarily separated, and `f : X ⟶ Y` a `ℂ`-morphism. `X^an`
is `AnalyticOf.space X` and `f^an` is `AnalyticOf.map f` (`AnalyticUniversal`).

* XII.4.1: the maps `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` (`relativeComparison`).
* XII.4.2: `θ_p` is an isomorphism if `f` is proper and `F` is coherent (`isIso_relativeComparison_of_isProper`).

XII.4.2 is local on `Y`. Over an affine open subset `U` of `Y` the scheme `f⁻¹(U)` is separated, because `f` is proper. So
the separated case (`RelativeComparisonProper`) applies.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.AnalyticOf

open LocallyRingedSpace.Modules

local notation "pf" => LocallyRingedSpace.Modules.pushforward
local notation "pb" => LocallyRingedSpace.Modules.pullback

instance preservesFiniteLimits_pullback_toScheme (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] : PreservesFiniteLimits (pb (toScheme X)) :=
  preservesFiniteLimits_pullback_of_flat_stalkMap (toScheme X) (flat_stalkMap_toScheme X)

section Comparison

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.1: the map `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)`, for an `𝒪_X`-module `F`. Here `X` and `Y` are any schemes
locally of finite type over `ℂ`, as in SGA.

Difference from SGA: SGA defines `θ_p` with Leray spectral sequences; here it is defined with injective resolutions of `F`
and of `F^an`. -/
def relativeComparison (F : X.toLocallyRingedSpace.Modules) (p : ℕ) :
    (pb (toScheme Y)).obj (((pf f.toLRSHom).rightDerived p).obj F) ⟶
      ((pf (map f)).rightDerived p).obj ((pb (toScheme X)).obj F) :=
  derivedSquareMap (map_toScheme f) F p

section Open

variable (U : Y.Opens) [(U : Scheme).Over (Spec (.of ℂ))] [LocallyOfFiniteType ((U : Scheme) ↘ Spec (.of ℂ))]
  [IsSeparated ((U : Scheme) ↘ Spec (.of ℂ))] [U.ι.IsOver (Spec (.of ℂ))]

/-- The morphism `U^an ⟶ Y^an` for an open subset `U` that is separated over `ℂ`. -/
def openMap : AnalyticGluing.analyticSpace (U : Scheme) ⟶ space Y :=
  (isoAnalyticSpace (U : Scheme)).inv ≫ map U.ι

lemma openMap_toScheme : openMap U ≫ toScheme Y = AnalyticGluing.toScheme (U : Scheme) ≫ U.ι.toLRSHom := by
  rw [openMap, Category.assoc, map_toScheme, ← isoAnalyticSpace_hom_toScheme, Category.assoc, Iso.inv_hom_id_assoc]

instance isOpenImmersion_openMap : LocallyRingedSpace.IsOpenImmersion (openMap U) := by
  have := isOpenImmersion_map U.ι
  unfold openMap
  infer_instance

/-- The image of `U^an` is the part of `Y^an` over `U`. -/
lemma mem_range_openMap (y : space Y) (hy : (toScheme Y).base y ∈ U) : y ∈ Set.range (openMap U).base := by
  have hcl : (toScheme Y).base y ∈ closedPoints Y := by
    rw [← range_toScheme_base Y]
    exact ⟨y, rfl⟩
  let u : (U : Scheme) := ⟨(toScheme Y).base y, hy⟩
  have hu : u ∈ closedPoints (U : Scheme) := by
    have h₁ : IsClosed ({(toScheme Y).base y} : Set Y) := hcl
    have h₂ : ({u} : Set (U : Scheme)) = U.ι ⁻¹' {(toScheme Y).base y} := by
      ext v
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    change IsClosed ({u} : Set (U : Scheme))
    rw [h₂]
    exact h₁.preimage U.ι.continuous
  have hu' : u ∈ Set.range (AnalyticGluing.toScheme (U : Scheme)).base := by
    rw [AnalyticGluing.range_toScheme_base]
    exact hu
  obtain ⟨z, hz⟩ := hu'
  refine ⟨z, injective_toScheme_base Y ?_⟩
  have e : (toScheme Y).base ((openMap U).base z) = U.ι ((AnalyticGluing.toScheme (U : Scheme)).base z) :=
    congrArg (fun t ↦ t.base z) (openMap_toScheme U)
  rw [e, hz]
  rfl

end Open

/-- **XII.4.2**: for `f : X ⟶ Y` proper and `F` coherent, the maps `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` are
isomorphisms. Here `X` and `Y` are any schemes locally of finite type over `ℂ`, as in SGA. -/
theorem isIso_relativeComparison_of_isProper [IsProper f] (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    IsIso (relativeComparison f F p) := by
  refine (isIso_derivedSquareMap_iff (map_toScheme f) F p).mpr ?_
  -- the open sets of an affine cover
  have hcov (y : Y) : ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U := by
    obtain ⟨U, hU, hyU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show y ∈ (⊤ : Y.Opens) from trivial)
    exact ⟨U, hU, hyU⟩
  choose U hU hyU using hcov
  let oU (y : Y) : (U y : Scheme).Over (Spec (.of ℂ)) := ⟨(U y).ι ≫ Y ↘ Spec (.of ℂ)⟩
  let oV (y : Y) : ((f ⁻¹ᵁ U y : X.Opens) : Scheme).Over (Spec (.of ℂ)) := ⟨(f ⁻¹ᵁ U y).ι ≫ X ↘ Spec (.of ℂ)⟩
  have a₁ (y : Y) : LocallyOfFiniteType ((U y : Scheme) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType ((U y).ι ≫ Y ↘ Spec (.of ℂ)))
  have a₂ (y : Y) : IsSeparated ((U y : Scheme) ↘ Spec (.of ℂ)) := by
    have : IsAffine (U y) := hU y
    infer_instance
  have a₃ (y : Y) : LocallyOfFiniteType (((f ⁻¹ᵁ U y : X.Opens) : Scheme) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType ((f ⁻¹ᵁ U y).ι ≫ X ↘ Spec (.of ℂ)))
  have a₅ (y : Y) : (f ∣_ U y).IsOver (Spec (.of ℂ)) := by
    refine ⟨?_⟩
    change (f ∣_ U y) ≫ (U y).ι ≫ Y ↘ Spec (.of ℂ) = (f ⁻¹ᵁ U y).ι ≫ X ↘ Spec (.of ℂ)
    rw [morphismRestrict_ι_assoc]
    exact congrArg ((f ⁻¹ᵁ U y).ι ≫ ·) (comp_over f (Spec (.of ℂ)))
  have a₄ (y : Y) : IsSeparated (((f ⁻¹ᵁ U y : X.Opens) : Scheme) ↘ Spec (.of ℂ)) := by
    have hs : IsSeparated (f ∣_ U y) := inferInstance
    have e : (f ∣_ U y) ≫ (U y : Scheme) ↘ Spec (.of ℂ) =
        ((f ⁻¹ᵁ U y : X.Opens) : Scheme) ↘ Spec (.of ℂ) := comp_over (f ∣_ U y) (Spec (.of ℂ))
    rw [← e]
    infer_instance
  have hι (y : Y) : (U y).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hι' (y : Y) : (f ⁻¹ᵁ U y).ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  refine isIso_of_isIso_pullback (fun y : Y ↦ openMap (U y))
    (fun x ↦ ⟨(toScheme Y).base x, mem_range_openMap _ x (hyU _)⟩) _ fun y ↦ ?_
  have hq : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have ht : F.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have hc : ((Scheme.Modules.pullback (f ⁻¹ᵁ U y).ι).obj F).IsCoherent := ⟨inferInstance, inferInstance⟩
  have hrel := AnalyticGluing.isIso_relativeComparison_of_isProper (f ∣_ U y)
    ((Scheme.Modules.pullback (f ⁻¹ᵁ U y).ι).obj F) p
  have hjs : LocallyRingedSpace.IsOpenImmersion (U y).ι.toLRSHom := inferInstanceAs (IsOpenImmersion (U y).ι)
  have hks : LocallyRingedSpace.IsOpenImmersion (f ⁻¹ᵁ U y).ι.toLRSHom :=
    inferInstanceAs (IsOpenImmersion (f ⁻¹ᵁ U y).ι)
  -- the square of analytic spaces
  have w' : AnalyticGluing.analyticMap (f ∣_ U y) ≫ openMap (U y) = openMap (f ⁻¹ᵁ U y) ≫ map f := by
    have hV : IsAnalyticSpaceOver ℂ (AnalyticGluing.analyticSpace ((f ⁻¹ᵁ U y : X.Opens) : Scheme))
        ((openMap (f ⁻¹ᵁ U y) ≫ map f ≫ toScheme Y) ≫ AnalyticGluing.overLRS Y) := by
      have e : (openMap (f ⁻¹ᵁ U y) ≫ map f ≫ toScheme Y) ≫ AnalyticGluing.overLRS Y =
          AnalyticGluing.toScheme ((f ⁻¹ᵁ U y : X.Opens) : Scheme) ≫ AnalyticGluing.overLRS ((f ⁻¹ᵁ U y : X.Opens) : Scheme) := by
        rw [map_toScheme, ← Category.assoc (openMap (f ⁻¹ᵁ U y)), openMap_toScheme, Category.assoc, Category.assoc,
          toLRSHom_overLRS, toLRSHom_overLRS]
      rw [e]
      exact AnalyticGluing.representsAnalytic_toScheme.isAnalyticSpaceOver
    refine (representsAnalytic_toScheme Y).hom_ext hV ?_ (Category.assoc _ _ _)
    rw [Category.assoc, openMap_toScheme, AnalyticGluing.analyticMap_toScheme_assoc, map_toScheme,
      ← Category.assoc (openMap (f ⁻¹ᵁ U y)), openMap_toScheme, Category.assoc]
    exact congrArg (AnalyticGluing.toScheme _ ≫ ·) (congrArg Scheme.Hom.toLRSHom (morphismRestrict_ι f (U y)))
  refine isIso_pullback_map_derivedSquareMap (map_toScheme f)
    (AnalyticGluing.analyticMap_toScheme (f ∣_ U y)) (j := (U y).ι.toLRSHom) (k := (f ⁻¹ᵁ U y).ι.toLRSHom)
    (congrArg Scheme.Hom.toLRSHom (morphismRestrict_ι f (U y))) w' (openMap_toScheme (U y))
    (openMap_toScheme (f ⁻¹ᵁ U y)) ?_ ?_ F p ?_
  · intro x hx
    obtain ⟨u, hu⟩ := hx
    have hx' : f x ∈ U y := hu ▸ u.2
    exact ⟨⟨x, hx'⟩, rfl⟩
  · rintro x ⟨u, hu⟩
    refine mem_range_openMap (f ⁻¹ᵁ U y) x ?_
    have e₁ : (toScheme Y).base ((map f).base x) = f ((toScheme X).base x) :=
      congrArg (fun t ↦ t.base x) (map_toScheme f)
    have e₂ : (toScheme Y).base ((openMap (U y)).base u) =
        (U y).ι ((AnalyticGluing.toScheme (U y : Scheme)).base u) :=
      congrArg (fun t ↦ t.base u) (openMap_toScheme (U y))
    change f ((toScheme X).base x) ∈ U y
    rw [← e₁, ← hu, e₂]
    exact ((AnalyticGluing.toScheme (U y : Scheme)).base u).2
  · exact (AnalyticGluing.isIso_relativeComparison_iff _ p).mp hrel

end Comparison

end SGA.SGA1.ExposeXII.AnalyticOf
