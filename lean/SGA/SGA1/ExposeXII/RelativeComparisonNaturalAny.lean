/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RelativeComparisonGeneral
import SGA.SGA1.ExposeXII.RelativeComparisonNatural

/-!
# SGA 1, XII.4.1: the maps `θ_p` are natural, for schemes that need not be separated

* `derivedSquareMap_naturality`, `derivedSquareMap_delta`: for a commutative square of locally ringed
  spaces, the maps `b^* Rᵖ f_* F ⟶ Rᵖ f'_* (a^* F)` are natural and commute with connecting maps.
* `relativeComparison_naturality`, `relativeComparison_delta`: XII.4.1, for all schemes locally of finite
  type over `ℂ`.

`RelativeComparisonNatural` proves this for separated schemes. The proof is the same.
-/

universe u

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open LocallyRingedSpace.Modules Stacks.Cohomology.RightDerivedDelta

local notation "pf" => LocallyRingedSpace.Modules.pushforward
local notation "pb" => LocallyRingedSpace.Modules.pullback

section Square

variable {X Y X' Y' : LocallyRingedSpace.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  (wf : f' ≫ b = a ≫ f) [PreservesFiniteLimits (pb a)] [PreservesFiniteLimits (pb b)]

/-- The map of a commutative square, in terms of the derived functors of `F ↦ b^* f_* F`. -/
lemma derivedSquareMap_eq (F : X.Modules) (I : InjectiveResolution F) (p : ℕ) :
    derivedSquareMap wf F p = (rightDerivedPostIso (F := pf f) (pb b) I p).hom ≫
      derivedComparison (baseChangeNatTrans wf) I (I.isExactUnder (pb a)) (𝟙 _) p := by
  have h₀ : derivedSquareMap wf F p = (rightDerivedPostIso (F := pf f) (pb b)
      (injectiveResolution F) p).hom ≫ squareMap wf F p := by
    simp only [rightDerivedPostIso, derivedComparison, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id_assoc, derivedSquareMap, derivedBaseChange, derivedBaseChangeOf,
      mapRightDerivedIso, baseChangeComplexMap, HomologicalComplex.homologyMap_comp]
    symm
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  have hn := rightDerivedPostIso_naturality (pb b) (pf f) (injectiveResolution F) I (𝟙 F) p
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at hn
  have hs := derivedComparison_square (baseChangeNatTrans wf) (injectiveResolution F)
    ((injectiveResolution F).isExactUnder (pb a)) I (I.isExactUnder (pb a)) (𝟙 F) p
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at hs
  rw [h₀, hs, hn]

/-- The maps of a commutative square are natural. -/
theorem derivedSquareMap_naturality {F G : X.Modules} (u : F ⟶ G) (p : ℕ) :
    (pb b).map (((pf f).rightDerived p).map u) ≫ derivedSquareMap wf G p =
      derivedSquareMap wf F p ≫ ((pf f').rightDerived p).map ((pb a).map u) := by
  let I := injectiveResolution F
  let I' := injectiveResolution G
  have h₁ := rightDerivedPostIso_naturality (pb b) (pf f) I I' u p
  have h₂ := derivedComparison_square (baseChangeNatTrans wf) I (I.isExactUnder (pb a)) I'
    (I'.isExactUnder (pb a)) u p
  rw [derivedSquareMap_eq wf G I', derivedSquareMap_eq wf F I, Category.assoc, ← h₂, ← Category.assoc,
    h₁, Category.assoc]

/-- The maps of a commutative square commute with the connecting maps of a short exact sequence. -/
theorem derivedSquareMap_delta {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (H : Horseshoe S) (H' : Horseshoe (S.map (pb a))) (n : ℕ) :
    (pb b).map (H.delta (pf f) n) ≫ derivedSquareMap wf S.X₁ (n + 1) =
      derivedSquareMap wf S.X₃ n ≫ H'.delta (pf f') n := by
  have hep : Epi S.g := hS.epi_g
  have hep' : Epi ((pb a).map S.g) := inferInstance
  have h₁ := rightDerivedPostIso_delta (pb b) (pf f) H n
  have h₂ := derivedComparison_delta (baseChangeNatTrans wf) H (H.J₁.isExactUnder (pb a))
    (H.J₂.isExactUnder (pb a)) (H.J₃.isExactUnder (pb a)) H' n
  rw [derivedSquareMap_eq wf S.X₁ H.J₁, derivedSquareMap_eq wf S.X₃ H.J₃]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm

end Square

namespace AnalyticOf

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- XII.4.1: the maps `θ_p` are natural in `F`. Here `X` and `Y` need not be separated, as in SGA. -/
theorem relativeComparison_naturality {F G : X.toLocallyRingedSpace.Modules} (u : F ⟶ G) (p : ℕ) :
    (pb (toScheme Y)).map (((pf f.toLRSHom).rightDerived p).map u) ≫ relativeComparison f G p =
      relativeComparison f F p ≫ ((pf (map f)).rightDerived p).map ((pb (toScheme X)).map u) :=
  derivedSquareMap_naturality (map_toScheme f) u p

/-- XII.4.1: the maps `θ_p` commute with the connecting maps of a short exact sequence of modules. The
connecting maps are computed with injective resolutions `H` and `H'` of the sequence and of its
analytification. Here `X` and `Y` need not be separated, as in SGA. -/
theorem relativeComparison_delta {S : ShortComplex X.toLocallyRingedSpace.Modules} (hS : S.ShortExact)
    (H : Horseshoe S) (H' : Horseshoe (S.map (pb (toScheme X)))) (n : ℕ) :
    (pb (toScheme Y)).map (H.delta (pf f.toLRSHom) n) ≫ relativeComparison f S.X₁ (n + 1) =
      relativeComparison f S.X₃ n ≫ H'.delta (pf (map f)) n :=
  derivedSquareMap_delta (map_toScheme f) hS H H' n

end AnalyticOf

end SGA.SGA1.ExposeXII
