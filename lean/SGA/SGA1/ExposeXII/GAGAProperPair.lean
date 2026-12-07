/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CohomologyPencil
import SGA.SGA1.ExposeXII.GAGAProperFiniteness

/-!
# SGA 1, Exposé XII, §4: the comparison `H^q(X, F) → H^q(X^an, F^an)` as a pair of theories

For a separated `ℂ`-scheme `X` locally of finite type, `F ↦ H^q(X, F)` and `F ↦ H^q(X^an, F^an)`
are two cohomology theories on `𝒪_X`-modules, with values in complex vector spaces, and the maps of
XII.4.3 compare them: this is the pair `gagaPair X` (`DeltaPair`, see
`SGA.Foundations.Analytic.CohomologyPencil`).

* `smulHom_comp_abPullbackToPullback`: the comparison maps are `ℂ`-linear.
* `comparisonHom`, `comparisonHom_smul`, `comparisonHom_naturality`, `comparisonHom_δ`: the maps
  themselves, linear, natural and compatible with the connecting maps.

Its properties are in `SGA.SGA1.ExposeXII.GAGAProperPairProperties`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

lemma structureRingHom_comp_apply' {X Y : LocallyRingedSpace.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Y) (t : Y ⟶ Spec.locallyRingedSpaceObj R) (r : R) :
    structureRingHom (f ≫ t) r = f.c.app (op ⊤) (structureRingHom t r) := by
  simp only [structureRingHom, op_comp]
  rfl

namespace Modules

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)

/-- Multiplication by `r` on `f_* N` is multiplication by `f^♯ r` on `N`. -/
lemma smulHom_pushforward (N : X.Modules) (r : Y.presheaf.obj (op ⊤)) :
    smulHom ((pushforward f).obj N) r =
      (TopCat.Sheaf.abPushforward f.base).map (N.smulHom (f.c.app (op ⊤) r)) :=
  toAbSheaf_hom_ext fun V s ↦ by
    have h : f.c.app (op V) (Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) =
        X.presheaf.map (homOfLE (le_top : (Opens.map f.base).obj V ≤ ⊤)).op (f.c.app (op ⊤) r) :=
      ConcreteCategory.congr_hom (f.c.naturality (homOfLE (le_top : V ≤ ⊤)).op) r
    change (show X.ringCatSheaf.obj.obj (op ((Opens.map f.base).obj V)) from
        f.c.app (op V) (Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r)) •
          (show N.val.obj (op ((Opens.map f.base).obj V)) from s) =
      (show X.ringCatSheaf.obj.obj (op ((Opens.map f.base).obj V)) from
        X.presheaf.map (homOfLE (le_top : (Opens.map f.base).obj V ≤ ⊤)).op (f.c.app (op ⊤) r)) •
          (show N.val.obj (op ((Opens.map f.base).obj V)) from s)
    rw [h]

/-- `f⁻¹ M → f^* M` is compatible with multiplication by a global section of `𝒪_Y`. -/
lemma smulHom_comp_abPullbackToPullback (M : Y.Modules) (r : Y.presheaf.obj (op ⊤)) :
    (TopCat.Sheaf.abPullback f.base).map (M.smulHom r) ≫ abPullbackToPullback f M =
      abPullbackToPullback f M ≫ ((pullback f).obj M).smulHom (f.c.app (op ⊤) r) := by
  apply ((abAdjunction f).homEquiv _ _).injective
  have e : (abAdjunction f).homEquiv _ _ (abPullbackToPullback f M) =
      (toAbFunctor Y).map ((pullbackPushforwardAdjunction f).unit.app M) :=
    ((abAdjunction f).homEquiv _ _).apply_symm_apply _
  have e₁ := (abAdjunction f).homEquiv_naturality_left (M.smulHom r) (abPullbackToPullback f M)
  have e₂ := (abAdjunction f).homEquiv_naturality_right (abPullbackToPullback f M)
    (((pullback f).obj M).smulHom (f.c.app (op ⊤) r))
  rw [e] at e₁ e₂
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  have h₁ := toAbFunctor_map_comp_smulHom ((pullbackPushforwardAdjunction f).unit.app M) r
  refine h₁.symm.trans ?_
  exact congrArg (fun k ↦ (toAbFunctor Y).map ((pullbackPushforwardAdjunction f).unit.app M) ≫ k)
    (smulHom_pushforward f ((pullback f).obj M) r)

end Modules

end AlgebraicGeometry.LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- The constants `ℂ → Γ(X, 𝒪_X)`. -/
abbrev constHom : ℂ →+* X.toLocallyRingedSpace.presheaf.obj (op ⊤) :=
  structureRingHom (X := X.toLocallyRingedSpace) (R := .of ℂ) (X ↘ Spec (.of ℂ)).toLRSHom

/-- The constants `ℂ → Γ(X^an, 𝒪)`. -/
abbrev anConstHom : ℂ →+* (analyticSpace X).presheaf.obj (op ⊤) :=
  structureRingHom (structureMorphism X)

lemma anConstHom_apply (c : ℂ) :
    anConstHom X c = (toScheme X).c.app (op ⊤) (constHom X c) :=
  structureRingHom_comp_apply' (R := .of ℂ) (toScheme X) (X ↘ Spec (.of ℂ)).toLRSHom c

/-- A functor to complex vector spaces, from its values. -/
def moduleFunctor {𝒞 : Type*} [Category 𝒞] (H : 𝒞 → Type) [∀ M, AddCommGroup (H M)]
    [∀ M, Module ℂ (H M)] (map : ∀ {M N : 𝒞}, (M ⟶ N) → (H M →ₗ[ℂ] H N))
    (map_id : ∀ (M : 𝒞) (x : H M), map (𝟙 M) x = x)
    (map_comp : ∀ {M N K : 𝒞} (u : M ⟶ N) (v : N ⟶ K) (x : H M), map (u ≫ v) x = map v (map u x)) :
    𝒞 ⥤ ModuleCat.{0} ℂ where
  obj M := ModuleCat.of ℂ (H M)
  map u := ModuleCat.ofHom (map u)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x ↦ map_id M x)
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun x ↦ map_comp u v x)

/-- `F ↦ H^q(X, F)`. -/
def algCohomology (q : ℕ) : X.Modules ⥤ ModuleCat.{0} ℂ :=
  letI : ∀ M : X.Modules,
      Module ℂ ((Modules.toAbSheaf (X := X.toLocallyRingedSpace) M).H' q ⊤) :=
    fun M ↦ cohomologyModule (X := X.toLocallyRingedSpace) (constHom X) M q ⊤
  moduleFunctor (fun M : X.Modules ↦ (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M).H' q ⊤)
    (fun u ↦ H'.mapLinear (X := X.toLocallyRingedSpace) (constHom X) u q ⊤)
    (fun M x ↦ H'.map_id_apply (X := X.toLocallyRingedSpace) (M := M) x)
    (fun u v x ↦ H'.map_comp_apply (X := X.toLocallyRingedSpace) u v x)

/-- `F ↦ H^q(X^an, F^an)`. -/
def anCohomology (q : ℕ) : X.Modules ⥤ ModuleCat.{0} ℂ :=
  letI : ∀ M : X.Modules, Module ℂ (((analytification X).obj M).toAbSheaf.H' q ⊤) :=
    fun M ↦ cohomologyModule (anConstHom X) ((analytification X).obj M) q ⊤
  moduleFunctor (fun M : X.Modules ↦ ((analytification X).obj M).toAbSheaf.H' q ⊤)
    (fun u ↦ H'.mapLinear (anConstHom X) ((analytification X).map u) q ⊤)
    (fun M x ↦ by
      change H'.map ((analytification X).map (𝟙 M)) q ⊤ x = x
      rw [CategoryTheory.Functor.map_id, H'.map_id_apply])
    (fun u v x ↦ by
      change H'.map ((analytification X).map (u ≫ v)) q ⊤ x =
        H'.map ((analytification X).map v) q ⊤ (H'.map ((analytification X).map u) q ⊤ x)
      rw [CategoryTheory.Functor.map_comp, H'.map_comp_apply])

variable {X}

/-- The comparison map `H^q(X, F) → H^q(X^an, F^an)`, on cohomology over the whole space. -/
def comparisonHom (M : X.Modules) (q : ℕ) :
    (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M).H' q ⊤ ⟶
      ((analytification X).obj M).toAbSheaf.H' q ⊤ :=
  TopCat.Sheaf.cohomologyPullbackMap (f := (toScheme X).base)
    (abPullbackToPullback (toScheme X) M) (TopCat.Sheaf.top_le_map_top (toScheme X).base) q

lemma comparisonHom_smul (M : X.Modules) (q : ℕ) (c : ℂ)
    (x : (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M).H' q ⊤) :
    comparisonHom M q (CategoryTheory.Sheaf.H'.map
        (Modules.smulHom (X := X.toLocallyRingedSpace) M (constHom X c)) q ⊤ x) =
      CategoryTheory.Sheaf.H'.map (((analytification X).obj M).smulHom (anConstHom X c)) q ⊤
        (comparisonHom M q x) := by
  rw [anConstHom_apply]
  exact TopCat.Sheaf.cohomologyPullbackMap_naturality _ _ _ _
    (smulHom_comp_abPullbackToPullback (toScheme X) M (constHom X c)) _ x

lemma comparisonHom_naturality {M N : X.Modules} (u : M ⟶ N) (q : ℕ)
    (x : (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M).H' q ⊤) :
    comparisonHom N q (H'.map (X := X.toLocallyRingedSpace) u q ⊤ x) =
      H'.map ((analytification X).map u) q ⊤ (comparisonHom M q x) :=
  TopCat.Sheaf.cohomologyPullbackMap_naturality _ _ _ _
    (abPullbackToPullback_naturality (toScheme X) u) _ x

lemma comparisonHom_δ {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (x : (Modules.toAbSheaf (X := X.toLocallyRingedSpace) S.X₃).H' q ⊤) :
    comparisonHom S.X₁ (q + 1) (H'.δ (X := X.toLocallyRingedSpace) hS q ⊤ x) =
      H'.δ (shortExact_analytification S hS) q ⊤ (comparisonHom S.X₃ q x) :=
  TopCat.Sheaf.cohomologyPullbackMap_H'δ
    (shortExact_map_toAbFunctor (Z := X.toLocallyRingedSpace) hS)
    (shortExact_map_toAbFunctor (shortExact_analytification S hS))
    (abPullbackToPullbackShortComplex (toScheme X) S) _ q x

/-- `H⁰(X, -)` of a monomorphism is injective. -/
lemma injective_H'_map_zero {Z : LocallyRingedSpace.{0}} {S : ShortComplex Z.Modules}
    (hS : S.ShortExact) : Function.Injective (H'.map S.f 0 ⊤) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := (shortExact_map_toAbFunctor hS).mono_f
  have hx' : (H'.toExt x).comp (Abelian.Ext.mk₀ (S.map (toAbFunctor Z)).f) (add_zero 0) = 0 := hx
  obtain ⟨y, hy⟩ := (Abelian.Ext.mk₀_bijective _ _).2 (H'.toExt x)
  rw [← hy, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_eq_zero_iff] at hx'
  have hy0 : y = 0 := by
    rw [← cancel_mono (S.map (toAbFunctor Z)).f, hx', zero_comp]
  change H'.toExt x = 0
  rw [← hy, hy0, Abelian.Ext.mk₀_zero]

variable (X) in
/-- The pair of cohomology theories `H^q(X, F)` and `H^q(X^an, F^an)` on `𝒪_X`-modules, with the
comparison maps of XII.4.3. -/
def gagaPair : DeltaPair X.Modules where
  A := algCohomology X
  B := anCohomology X
  a q :=
    { app := fun M ↦ @ModuleCat.ofHom ℂ _ _ _ _ (_) _ (_)
        (letI := cohomologyModule (X := X.toLocallyRingedSpace) (constHom X) M q ⊤
         letI := cohomologyModule (anConstHom X) ((analytification X).obj M) q ⊤
         { toFun := comparisonHom M q
           map_add' := fun x y ↦ map_add (comparisonHom M q).hom x y
           map_smul' := fun c x ↦ comparisonHom_smul M q c x })
      naturality := fun _ _ u ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
        comparisonHom_naturality u q x) }
  δA hS q := H'.δLinear (X := X.toLocallyRingedSpace) (constHom X) hS q ⊤
  δB hS q := H'.δLinear (anConstHom X) (shortExact_analytification _ hS) q ⊤
  exactA₂ hS q := H'.exact_map_map (X := X.toLocallyRingedSpace) hS q ⊤
  exactA₃ hS q := H'.exact_map_δ (X := X.toLocallyRingedSpace) hS q ⊤
  exactA₁ hS q := H'.exact_δ_map (X := X.toLocallyRingedSpace) hS q ⊤
  exactB₂ hS q := H'.exact_map_map (shortExact_analytification _ hS) q ⊤
  exactB₃ hS q := H'.exact_map_δ (shortExact_analytification _ hS) q ⊤
  exactB₁ hS q := H'.exact_δ_map (shortExact_analytification _ hS) q ⊤
  injA₀ hS := injective_H'_map_zero (Z := X.toLocallyRingedSpace) hS
  injB₀ hS := injective_H'_map_zero (shortExact_analytification _ hS)
  a_δ hS q x := comparisonHom_δ hS q x

end AnalyticGluing

end SGA.SGA1.ExposeXII
