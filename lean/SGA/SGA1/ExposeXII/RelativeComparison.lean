/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import SGA.Foundations.Cohomology.DerivedBaseChange
import SGA.SGA1.ExposeXII.GAGAModules
import SGA.SGA1.ExposeXII.RelativeComparisonFinite
import StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Vanishing

/-!
# SGA 1, XII.4.1 and XII.4.2: direct images and analytification

Let `f : X ⟶ Y` be a morphism of `ℂ`-schemes and `F` an `𝒪_X`-module.

* XII.4.1: the maps `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` (`relativeComparison`). Here `Rᵖ f_*` is the derived
  functor of the direct image of modules. The map `θ_0` is the base change map
  (`isIso_relativeComparison_zero`).
* XII.4.2: `RelativeComparisonStatement` says that `θ_p` is an isomorphism for `f` proper and `F` coherent.
  This is proved here for `f` finite (`isIso_relativeComparison_of_isFinite`); then `F` can be quasi-coherent, and
  both sides are `0` for `p > 0`. The general case is `relativeComparisonStatement`, in `RelativeComparisonProper`.

SGA defines `θ_p` with edge maps of two Leray spectral sequences. We use injective resolutions: if `I` is an
injective resolution of `F` and `J` one of `F^an`, then `θ_p` is the map on cohomology of
`(f_* I)^an ⟶ f^an_* I^an ⟶ f^an_* J`. The two definitions agree: see `RelativeComparisonLeray`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

instance isGrothendieckAbelian_modules (X : LocallyRingedSpace.{u}) :
    IsGrothendieckAbelian.{u} X.Modules :=
  inferInstanceAs (IsGrothendieckAbelian.{u} (SheafOfModules.{u} X.ringCatSheaf))

instance enoughInjectives_modules (X : LocallyRingedSpace.{u}) : EnoughInjectives X.Modules :=
  inferInstance

instance preservesFiniteColimits_pullback {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (pullback f) :=
  have := (pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  inferInstance

instance preservesFiniteLimits_pushforward {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (pushforward f) :=
  have := (pullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
  inferInstance

variable {X P X' P' : LocallyRingedSpace.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P}
  {i' : X' ⟶ P'}

/-- The identification `i_* φX_* = φP_* i'_*` for a commutative square. -/
def pushforwardSquareIso (w : i' ≫ φP = φX ≫ i) :
    pushforward φX ⋙ pushforward i ≅ pushforward i' ⋙ pushforward φP :=
  (pushforwardCompIso φX i).symm ≪≫ pushforwardCongr w.symm ≪≫ pushforwardCompIso i' φP

/-- The adjoints `i_* F ⟶ φP_* i'_* φX^* F` of the base change maps, as a natural transformation. -/
def baseChangeAdjointNatTrans (w : i' ≫ φP = φX ≫ i) :
    pushforward i ⟶ pullback φX ⋙ pushforward i' ⋙ pushforward φP :=
  Functor.whiskerRight (pullbackPushforwardAdjunction φX).unit (pushforward i) ≫
    Functor.whiskerLeft (pullback φX) (pushforwardSquareIso w).hom

lemma pushforwardSquareIso_hom_app (w : i' ≫ φP = φX ≫ i) (M : X'.Modules) :
    (pushforwardSquareIso w).hom.app M = (pushforwardCongr w.symm).hom.app M :=
  (Category.id_comp _).trans (Category.comp_id _)

lemma baseChangeAdjointNatTrans_app (w : i' ≫ φP = φX ≫ i) (F : X.Modules) :
    (baseChangeAdjointNatTrans w).app F = baseChangeAdjoint w F :=
  congrArg ((pushforward i).map ((pullbackPushforwardAdjunction φX).unit.app F) ≫ ·)
    (pushforwardSquareIso_hom_app w ((pullback φX).obj F))

/-- The adjoint of the base change map is natural. -/
lemma baseChangeAdjoint_naturality (w : i' ≫ φP = φX ≫ i) {F G : X.Modules} (u : F ⟶ G) :
    (pushforward i).map u ≫ baseChangeAdjoint w G = baseChangeAdjoint w F ≫
      (pushforward φP).map ((pushforward i').map ((pullback φX).map u)) := by
  rw [← baseChangeAdjointNatTrans_app, ← baseChangeAdjointNatTrans_app]
  exact (baseChangeAdjointNatTrans w).naturality u

/-- The base change maps `φP^* (i_* F) ⟶ i'_* (φX^* F)`, as a natural transformation. -/
def baseChangeNatTrans (w : i' ≫ φP = φX ≫ i) :
    pushforward i ⋙ pullback φP ⟶ pullback φX ⋙ pushforward i' where
  app F := baseChangeMap w F
  naturality F G u := by
    apply ((pullbackPushforwardAdjunction φP).homEquiv _ _).injective
    have h₁ := (pullbackPushforwardAdjunction φP).homEquiv_naturality_left
      ((pushforward i).map u) (baseChangeMap w G)
    have h₂ := (pullbackPushforwardAdjunction φP).homEquiv_naturality_right
      (baseChangeMap w F) ((pushforward i').map ((pullback φX).map u))
    rw [homEquiv_baseChangeMap] at h₁ h₂
    exact h₁.trans ((baseChangeAdjoint_naturality w u).trans h₂.symm)

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

variable (X) in
/-- XII.1.3: the functor `F ↦ F^an`, on modules on the locally ringed space of `X`
(`AnalyticGluing.analytification`). -/
abbrev modulesAn : X.toLocallyRingedSpace.Modules ⥤ (analyticSpace X).Modules :=
  LocallyRingedSpace.Modules.pullback (toScheme X)

instance preservesFiniteLimits_modulesAn : PreservesFiniteLimits (modulesAn X) :=
  preservesFiniteLimits_pullback_of_flat_stalkMap (toScheme X)
    (fun x ↦ (isComparison_toScheme.isComparisonHom x).flat)

/-- XII.4.1: the map `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)`, for an `𝒪_X`-module `F`.

Differences from SGA: `X` and `Y` are separated over `ℂ` (see `RelativeComparisonGeneral` for the others). SGA defines `θ_p` with Leray spectral sequences; here it is
defined with injective resolutions of `F` and of `F^an`. -/
def relativeComparison (F : X.toLocallyRingedSpace.Modules) (p : ℕ) :
    (modulesAn Y).obj (((pushforward f.toLRSHom).rightDerived p).obj F) ⟶
      ((pushforward (analyticMap f)).rightDerived p).obj ((modulesAn X).obj F) :=
  derivedBaseChange (modulesAn X) (D := modulesAn Y)
    (baseChangeNatTrans (analyticMap_toScheme f)) F p

/-- XII.4.2 (statement; proved in `RelativeComparisonProper`): for `f : X ⟶ Y` proper and `F` coherent, the maps
`θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` are isomorphisms.

Difference from SGA: `X` and `Y` are separated over `ℂ` (see `RelativeComparisonGeneral` for the others). -/
def RelativeComparisonStatement : Prop :=
  ∀ (X Y : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] [IsProper f] (F : X.Modules) [F.IsCoherent] (p : ℕ),
    IsIso (relativeComparison f F p)

/-- XII.4.1 for `p = 0`: if the base change map `(f_* F)^an ⟶ f^an_* (F^an)` is an isomorphism, so is `θ_0`. -/
theorem isIso_relativeComparison_zero (F : X.toLocallyRingedSpace.Modules)
    [IsIso (baseChangeMap (analyticMap_toScheme f) F)] : IsIso (relativeComparison f F 0) := by
  have : IsIso ((baseChangeNatTrans (analyticMap_toScheme f)).app F) :=
    inferInstanceAs (IsIso (baseChangeMap (analyticMap_toScheme f) F))
  exact isIso_derivedBaseChange_zero (modulesAn X) (D := modulesAn Y)
    (baseChangeNatTrans (analyticMap_toScheme f)) F

/-- XII.4.2 for `f` finite, `p = 0`. -/
theorem isIso_relativeComparison_zero_of_isFinite [IsFinite f] (F : X.Modules) [F.IsQuasicoherent] :
    IsIso (relativeComparison f F 0) := by
  have := isIso_baseChangeMap_analyticMap f F
  exact isIso_relativeComparison_zero f F

/-- The derived functors of an exact functor vanish in positive degrees. -/
lemma isZero_rightDerived_of_exact {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasInjectiveResolutions A] (G : A ⥤ B) [G.Additive] [G.PreservesHomology] (M : A) (p : ℕ) (hp : 0 < p) : IsZero ((G.rightDerived p).obj M) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  let J := injectiveResolution M
  refine IsZero.of_iso ?_ (J.isoRightDerivedObj G (n + 1))
  have h := (J.exact_succ n).map G
  refine (HomologicalComplex.exactAt_iff_isZero_homology
    ((G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex) (n + 1)).mp ?_
  exact (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mpr h

/-- XII.4.2 for `f` finite and `p > 0`: the right-hand side is `0`. -/
theorem isZero_rightDerived_pushforward_analyticMap [IsFinite f] (M : (analyticSpace X).Modules) (p : ℕ)
    (hp : 0 < p) : IsZero (((pushforward (analyticMap f)).rightDerived p).obj M) := by
  have : T2Space (analyticSpace X).toPresheafedSpace := t2Space_analyticSpace
  have : (pushforward (analyticMap f)).PreservesHomology :=
    preservesHomology_pushforward _ (isFiniteMap_analyticMap f).1.isClosedMap
      (isFiniteMap_analyticMap f).2
  exact isZero_rightDerived_of_exact _ M p hp

/-- XII.4.2 for `f` finite and `p > 0`: the left-hand side is `0`. -/
theorem isZero_rightDerived_pushforward_of_isFinite {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (F : X.Modules) [F.IsQuasicoherent]
    (p : ℕ) (hp : 0 < p) :
    IsZero (((pushforward f.toLRSHom).rightDerived p).obj (F : X.toLocallyRingedSpace.Modules)) :=
  Stacks.AffineHigherDirectImage.isZero_rightDerived_pushforward f F p hp

/-- XII.4.2 for `f` finite: `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` is an isomorphism for every `p` and every
quasi-coherent `F`. -/
theorem isIso_relativeComparison_of_isFinite [IsFinite f] (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) :
    IsIso (relativeComparison f F p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact isIso_relativeComparison_zero_of_isFinite f F
  · have h₁ := isZero_rightDerived_pushforward_of_isFinite f F p hp
    have h₂ := isZero_rightDerived_pushforward_analyticMap f ((modulesAn X).obj F) p hp
    exact ((modulesAn Y).map_isZero h₁).isIso h₂ _

end SGA.SGA1.ExposeXII.AnalyticGluing
