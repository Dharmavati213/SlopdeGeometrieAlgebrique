/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DerivedComparison
import SGA.SGA1.ExposeXII.HigherDirectImages

/-!
# SGA 1, XII.4.1: the maps `θ_p` commute with connecting maps and with composition

Let `f : X ⟶ Y` be a morphism of `ℂ`-schemes and `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` the maps of XII.4.1. We write
`IsRelativelyComparable f F` if all `θ_p` are isomorphisms.

* If this holds for two terms of a short exact sequence, it holds for the third.
* Let `π : X' ⟶ X` and `Rᵠ π_* F = 0` for `q > 0`, and suppose that XII.4.2 holds for `π` and `F`. Then it holds for
  `f` and `π_* F` if and only if it holds for `f π` and `F` (`isRelativelyComparable_comp_iff`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry AnalyticGeometry

namespace CategoryTheory

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A'] [Category* B']
  [Category* C'] {L₁ : A ⥤ A'} {R₁ : A' ⥤ A} {L₂ : B ⥤ B'} {R₂ : B' ⥤ B} {L₃ : C ⥤ C'} {R₃ : C' ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) {I₁ : A ⥤ B} {I₂ : B ⥤ C} {I : A ⥤ C} {J₁ : A' ⥤ B'}
  {J₂ : B' ⥤ C'} {J : A' ⥤ C'} (α₁ : R₁ ⋙ I₁ ⟶ J₁ ⋙ R₂) (α₂ : R₂ ⋙ I₂ ⟶ J₂ ⋙ R₃) (α : R₁ ⋙ I ⟶ J ⋙ R₃)
  (c : I ⟶ I₁ ⋙ I₂) (d : J ⟶ J₁ ⋙ J₂)

/-- The base change map `L₂ I₁ F ⟶ J₁ L₁ F` of a square of functors with adjoints. -/
def baseChangeOfAdjunctions (F : A) : L₂.obj (I₁.obj F) ⟶ J₁.obj (L₁.obj F) :=
  (adj₂.homEquiv _ _).symm (I₁.map (adj₁.unit.app F) ≫ α₁.app (L₁.obj F))

include c d in
/-- The base change map of a composition of two squares. -/
lemma baseChangeOfAdjunctions_comp
    (h : ∀ M : A', α.app M ≫ R₃.map (d.app M) = c.app (R₁.obj M) ≫ I₂.map (α₁.app M) ≫ α₂.app (J₁.obj M)) (F : A) :
    baseChangeOfAdjunctions adj₁ adj₃ α F ≫ d.app (L₁.obj F) =
      L₃.map (c.app F) ≫ baseChangeOfAdjunctions adj₂ adj₃ α₂ (I₁.obj F) ≫
        J₂.map (baseChangeOfAdjunctions adj₁ adj₂ α₁ F) := by
  apply (adj₃.homEquiv _ _).injective
  have hb : adj₂.unit.app (I₁.obj F) ≫ R₂.map (baseChangeOfAdjunctions adj₁ adj₂ α₁ F) =
      I₁.map (adj₁.unit.app F) ≫ α₁.app (L₁.obj F) :=
    (adj₂.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hb₂ : adj₃.homEquiv _ _ (baseChangeOfAdjunctions adj₂ adj₃ α₂ (I₁.obj F)) =
      I₂.map (adj₂.unit.app (I₁.obj F)) ≫ α₂.app (L₂.obj (I₁.obj F)) := Equiv.apply_symm_apply _ _
  have hb₃ : adj₃.homEquiv _ _ (baseChangeOfAdjunctions adj₁ adj₃ α F) =
      I.map (adj₁.unit.app F) ≫ α.app (L₁.obj F) := Equiv.apply_symm_apply _ _
  have h₁ : I.map (adj₁.unit.app F) ≫ c.app (R₁.obj (L₁.obj F)) =
      c.app F ≫ I₂.map (I₁.map (adj₁.unit.app F)) := c.naturality _
  have h₂ : I₂.map (R₂.map (baseChangeOfAdjunctions adj₁ adj₂ α₁ F)) ≫ α₂.app _ =
      α₂.app _ ≫ R₃.map (J₂.map (baseChangeOfAdjunctions adj₁ adj₂ α₁ F)) := α₂.naturality _
  have e₁ := adj₃.homEquiv_naturality_right (baseChangeOfAdjunctions adj₁ adj₃ α F) (d.app (L₁.obj F))
  have e₂ := adj₃.homEquiv_naturality_left (c.app F) (baseChangeOfAdjunctions adj₂ adj₃ α₂ (I₁.obj F) ≫
        J₂.map (baseChangeOfAdjunctions adj₁ adj₂ α₁ F))
  have e₃ := adj₃.homEquiv_naturality_right (baseChangeOfAdjunctions adj₂ adj₃ α₂ (I₁.obj F))
    (J₂.map (baseChangeOfAdjunctions adj₁ adj₂ α₁ F))
  refine e₁.trans (Eq.trans ?_ (e₂.trans (congrArg (c.app F ≫ ·) e₃)).symm)
  rw [hb₂, hb₃, Category.assoc, h, reassoc_of% h₁, Category.assoc, ← h₂, ← Category.assoc (I₂.map _) (I₂.map _),
    ← I₂.map_comp, ← hb, I₂.map_comp, Category.assoc]

end CategoryTheory

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X₁ X₂ X₃ X₁' X₂' X₃' : LocallyRingedSpace.{u}} {i₁ : X₁ ⟶ X₂} {i₂ : X₂ ⟶ X₃} {φ₁ : X₁' ⟶ X₁}
  {φ₂ : X₂' ⟶ X₂} {φ₃ : X₃' ⟶ X₃} {i₁' : X₁' ⟶ X₂'} {i₂' : X₂' ⟶ X₃'}

lemma baseChangeMap_eq_of_adjunctions (w : i₁' ≫ φ₂ = φ₁ ≫ i₁) (F : X₁.Modules) :
    baseChangeMap w F = baseChangeOfAdjunctions (pullbackPushforwardAdjunction φ₁) (pullbackPushforwardAdjunction φ₂)
      (pushforwardSquareIso w).hom F := by
  unfold baseChangeMap baseChangeOfAdjunctions
  rw [← baseChangeAdjointNatTrans_app]
  rfl

lemma pushforwardSquareIso_hom_app_val_app (w : i₁' ≫ φ₂ = φ₁ ≫ i₁) (M : X₁'.Modules) (V : (Opens X₂)ᵒᵖ)
    (s : ((pushforward i₁).obj ((pushforward φ₁).obj M)).val.obj V) :
    ((pushforwardSquareIso w).hom.app M).val.app V s = M.val.presheaf.map (eqToHom (by
        change op ((Opens.map (φ₁ ≫ i₁).base).obj V.unop) = op ((Opens.map (i₁' ≫ φ₂).base).obj V.unop)
        rw [w])) s := by
  rw [pushforwardSquareIso_hom_app]
  exact pushforwardCongr_hom_app_val_app w.symm M V s

lemma pushforwardSquareIso_comp (w₁ : i₁' ≫ φ₂ = φ₁ ≫ i₁) (w₂ : i₂' ≫ φ₃ = φ₂ ≫ i₂)
    (w : (i₁' ≫ i₂') ≫ φ₃ = φ₁ ≫ i₁ ≫ i₂) (M : X₁'.Modules) :
    (pushforwardSquareIso w).hom.app M ≫ (pushforward φ₃).map ((pushforwardCompIso i₁' i₂').hom.app M) =
      (pushforwardCompIso i₁ i₂).hom.app ((pushforward φ₁).obj M) ≫
        (pushforward i₂).map ((pushforwardSquareIso w₁).hom.app M) ≫
          (pushforwardSquareIso w₂).hom.app ((pushforward i₁').obj M) := by
  ext V s
  have e₁ := pushforwardSquareIso_hom_app_val_app w M V s
  have e₂ := pushforwardSquareIso_hom_app_val_app w₁ M (op ((Opens.map i₂.base).obj V.unop)) s
  have e₃ := pushforwardSquareIso_hom_app_val_app w₂ ((pushforward i₁').obj M) V
    (((pushforwardSquareIso w₁).hom.app M).val.app (op ((Opens.map i₂.base).obj V.unop)) s)
  refine e₁.trans (Eq.trans ?_ (e₃.trans (congrArg _ e₂)).symm)
  have e₄ (U₁ U₂ U₃ : (Opens X₁')ᵒᵖ) (a : U₁ ⟶ U₂) (b : U₂ ⟶ U₃) (c : U₁ ⟶ U₃) (t : M.val.presheaf.obj U₁) :
      M.val.presheaf.map c t = M.val.presheaf.map b (M.val.presheaf.map a t) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun u ↦ M.val.presheaf.map u t) (Subsingleton.elim _ _)
  exact e₄ _ _ _ _ _ _ s

/-- The base change map of a composition of two squares. -/
lemma baseChangeMap_comp (w₁ : i₁' ≫ φ₂ = φ₁ ≫ i₁) (w₂ : i₂' ≫ φ₃ = φ₂ ≫ i₂)
    (w : (i₁' ≫ i₂') ≫ φ₃ = φ₁ ≫ i₁ ≫ i₂) (F : X₁.Modules) :
    baseChangeMap w F ≫ (pushforwardCompIso i₁' i₂').hom.app ((pullback φ₁).obj F) =
      (pullback φ₃).map ((pushforwardCompIso i₁ i₂).hom.app F) ≫ baseChangeMap w₂ ((pushforward i₁).obj F) ≫
        (pushforward i₂').map (baseChangeMap w₁ F) := by
  rw [baseChangeMap_eq_of_adjunctions, baseChangeMap_eq_of_adjunctions, baseChangeMap_eq_of_adjunctions]
  exact baseChangeOfAdjunctions_comp (pullbackPushforwardAdjunction φ₁) (pullbackPushforwardAdjunction φ₂)
    (pullbackPushforwardAdjunction φ₃) (pushforwardSquareIso w₁).hom (pushforwardSquareIso w₂).hom
    (pushforwardSquareIso w).hom (pushforwardCompIso i₁ i₂).hom (pushforwardCompIso i₁' i₂').hom
    (pushforwardSquareIso_comp w₁ w₂ w) F

/-- The base change map of a composition of two squares, if the compositions are given up to equality. -/
lemma baseChangeMap_comp' {i : X₁ ⟶ X₃} {i' : X₁' ⟶ X₃'} (w₁ : i₁' ≫ φ₂ = φ₁ ≫ i₁) (w₂ : i₂' ≫ φ₃ = φ₂ ≫ i₂)
    (w : i' ≫ φ₃ = φ₁ ≫ i) (e : i = i₁ ≫ i₂) (e' : i' = i₁' ≫ i₂') (F : X₁.Modules) :
    baseChangeMap w F ≫ (pushforwardCongr e' ≪≫ pushforwardCompIso i₁' i₂').hom.app ((pullback φ₁).obj F) =
      (pullback φ₃).map ((pushforwardCongr e ≪≫ pushforwardCompIso i₁ i₂).hom.app F) ≫
        baseChangeMap w₂ ((pushforward i₁).obj F) ≫ (pushforward i₂').map (baseChangeMap w₁ F) := by
  subst e e'
  have h := baseChangeMap_comp w₁ w₂ w F
  rw [pushforwardCongr_refl, pushforwardCongr_refl, Iso.refl_trans, Iso.refl_trans]
  exact h

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules Stacks.Cohomology.RightDerivedDelta

section Basic

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.2 holds for `f` and `F`: the maps `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` are isomorphisms. -/
def IsRelativelyComparable (F : X.toLocallyRingedSpace.Modules) : Prop :=
  ∀ p, IsIso (relativeComparison f F p)

/-- The natural transformation `f_* F^an ⟶ f^an_* F^an`, in the form used for derived functors. -/
abbrev relativeNatTrans : pushforward f.toLRSHom ⋙ modulesAn Y ⟶ modulesAn X ⋙ pushforward (analyticMap f) :=
  baseChangeNatTrans (analyticMap_toScheme f)

variable {f} in
lemma isIso_relativeComparison_iff {F : X.toLocallyRingedSpace.Modules} (I : InjectiveResolution F) (p : ℕ) :
    IsIso (relativeComparison f F p) ↔
      IsIso (derivedComparison (relativeNatTrans f) I (I.isExactUnder (modulesAn X)) (𝟙 _) p) :=
  isIso_derivedBaseChange_iff (relativeNatTrans f) I _ p

variable {S : ShortComplex X.toLocallyRingedSpace.Modules} (hS : S.ShortExact)

include hS

lemma IsRelativelyComparable.of_shortExact_X₁ (h₂ : IsRelativelyComparable f S.X₂)
    (h₃ : IsRelativelyComparable f S.X₃) : IsRelativelyComparable f S.X₁ := fun p ↦ by
  let H := horseshoe hS
  exact (isIso_relativeComparison_iff H.J₁ p).mpr (isIso_derivedComparison_X₁ (relativeNatTrans f) H _
    (H.J₂.isExactUnder _) (H.J₃.isExactUnder _) (hS.map_of_exact (modulesAn X))
    (fun n ↦ (isIso_relativeComparison_iff H.J₂ n).mp (h₂ n))
    (fun n ↦ (isIso_relativeComparison_iff H.J₃ n).mp (h₃ n)) p)

lemma IsRelativelyComparable.of_shortExact_X₂ (h₁ : IsRelativelyComparable f S.X₁)
    (h₃ : IsRelativelyComparable f S.X₃) : IsRelativelyComparable f S.X₂ := fun p ↦ by
  let H := horseshoe hS
  exact (isIso_relativeComparison_iff H.J₂ p).mpr (isIso_derivedComparison_X₂ (relativeNatTrans f) H
    (H.J₁.isExactUnder _) _ (H.J₃.isExactUnder _) (hS.map_of_exact (modulesAn X))
    (fun n ↦ (isIso_relativeComparison_iff H.J₁ n).mp (h₁ n))
    (fun n ↦ (isIso_relativeComparison_iff H.J₃ n).mp (h₃ n)) p)

lemma IsRelativelyComparable.of_shortExact_X₃ (h₁ : IsRelativelyComparable f S.X₁)
    (h₂ : IsRelativelyComparable f S.X₂) : IsRelativelyComparable f S.X₃ := fun p ↦ by
  let H := horseshoe hS
  exact (isIso_relativeComparison_iff H.J₃ p).mpr (isIso_derivedComparison_X₃ (relativeNatTrans f) H
    (H.J₁.isExactUnder _) (H.J₂.isExactUnder _) _ (hS.map_of_exact (modulesAn X))
    (fun n ↦ (isIso_relativeComparison_iff H.J₁ n).mp (h₁ n))
    (fun n ↦ (isIso_relativeComparison_iff H.J₂ n).mp (h₂ n)) p)

omit hS in
/-- The map `θ_p` as a map of the derived functors of `F ↦ (f_* F)^an` and of `f^an_*`. -/
abbrev relativeMap (F : X.toLocallyRingedSpace.Modules) (p : ℕ) :=
  derivedComparison (relativeNatTrans f) (injectiveResolution F) ((injectiveResolution F).isExactUnder (modulesAn X))
    (𝟙 _) p

omit hS in
lemma relativeMap_eq {F : X.toLocallyRingedSpace.Modules} (I : InjectiveResolution F) (p : ℕ) :
    relativeMap f F p = derivedComparison (relativeNatTrans f) I (I.isExactUnder (modulesAn X)) (𝟙 _) p :=
  derivedComparison_eq _ _ _ _ _ _ _

omit hS in
lemma isRelativelyComparable_iff (F : X.toLocallyRingedSpace.Modules) :
    IsRelativelyComparable f F ↔ ∀ p, IsIso (relativeMap f F p) :=
  forall_congr' fun p ↦ isIso_relativeComparison_iff (injectiveResolution F) p

/-- The first half of Serre's descending induction on the degree. -/
lemma epi_relativeMap_X₃ (p : ℕ) (h₂ : IsRelativelyComparable f S.X₂) (h₁ : Epi (relativeMap f S.X₁ (p + 1))) :
    Epi (relativeMap f S.X₃ p) := by
  let H := horseshoe hS
  have c₂ (n : ℕ) : IsIso (derivedComparison (relativeNatTrans f) H.J₂ (H.J₂.isExactUnder (modulesAn X)) (𝟙 _) n) :=
    (isIso_relativeComparison_iff H.J₂ n).mp (h₂ n)
  rw [relativeMap_eq f H.J₁] at h₁
  rw [relativeMap_eq f H.J₃]
  exact epi_derivedComparison_X₃ (relativeNatTrans f) H _ (H.J₂.isExactUnder _) _ (hS.map_of_exact (modulesAn X)) p
    inferInstance h₁ inferInstance

/-- The second half of Serre's descending induction on the degree. -/
lemma mono_relativeMap_X₃ (p : ℕ) (h₂ : IsRelativelyComparable f S.X₂) (h₁ : Epi (relativeMap f S.X₁ p))
    (h₁' : Mono (relativeMap f S.X₁ (p + 1))) : Mono (relativeMap f S.X₃ p) := by
  let H := horseshoe hS
  have c₂ (n : ℕ) : IsIso (derivedComparison (relativeNatTrans f) H.J₂ (H.J₂.isExactUnder (modulesAn X)) (𝟙 _) n) :=
    (isIso_relativeComparison_iff H.J₂ n).mp (h₂ n)
  rw [relativeMap_eq f H.J₁] at h₁ h₁'
  rw [relativeMap_eq f H.J₃]
  exact mono_derivedComparison_X₃ (relativeNatTrans f) H _ (H.J₂.isExactUnder _) _ (hS.map_of_exact (modulesAn X)) p
    h₁ inferInstance h₁'

omit hS in
/-- XII.4.2 depends only on the isomorphism class of the module. -/
lemma IsRelativelyComparable.of_iso {F G : X.toLocallyRingedSpace.Modules} (e : F ≅ G)
    (h : IsRelativelyComparable f F) : IsRelativelyComparable f G := by
  rw [isRelativelyComparable_iff] at h ⊢
  intro p
  have := h p
  have hsq := derivedComparison_square (relativeNatTrans f) (injectiveResolution F)
    ((injectiveResolution F).isExactUnder (modulesAn X)) (injectiveResolution G)
    ((injectiveResolution G).isExactUnder (modulesAn X)) e.hom p
  have h' : IsIso (((pushforward f.toLRSHom ⋙ modulesAn Y).rightDerived p).map e.hom ≫ relativeMap f G p) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_left (((pushforward f.toLRSHom ⋙ modulesAn Y).rightDerived p).map e.hom) _

omit hS in
/-- If both sides of XII.4.2 are `0`, then XII.4.2 holds. -/
lemma IsRelativelyComparable.of_isZero {F : X.toLocallyRingedSpace.Modules}
    (h₁ : ∀ p, IsZero (((pushforward f.toLRSHom).rightDerived p).obj F))
    (h₂ : ∀ p, IsZero (((pushforward (analyticMap f)).rightDerived p).obj ((modulesAn X).obj F))) :
    IsRelativelyComparable f F :=
  fun p ↦ ((modulesAn Y).map_isZero (h₁ p)).isIso (h₂ p) _

omit hS in
/-- If both sides are `0` in degree `p`, then `θ_p` is an isomorphism. -/
lemma isIso_relativeMap_of_isZero {F : X.toLocallyRingedSpace.Modules} {p : ℕ}
    (h₁ : IsZero (((pushforward f.toLRSHom).rightDerived p).obj F))
    (h₂ : IsZero (((pushforward (analyticMap f)).rightDerived p).obj ((modulesAn X).obj F))) :
    IsIso (relativeMap f F p) :=
  (isIso_relativeComparison_iff (injectiveResolution F) p).mp (((modulesAn Y).map_isZero h₁).isIso h₂ _)

end Basic

section Comp

variable {X' X Y : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [IsSeparated (X' ↘ Spec (.of ℂ))] [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (π : X' ⟶ X) [π.IsOver (Spec (.of ℂ))] (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]
  (h : X' ⟶ Y) [h.IsOver (Spec (.of ℂ))] (hh : π ≫ f = h)

/-- The isomorphism `h^an_* ≅ π^an_* f^an_*` for `h = f π`. -/
def analyticPushforwardCompIso :
    pushforward (analyticMap h) ≅ pushforward (analyticMap π) ⋙ pushforward (analyticMap f) :=
  pushforwardCongr (by subst hh; exact analyticMap_comp π f) ≪≫ pushforwardCompIso (analyticMap π) (analyticMap f)

/-- The isomorphism `h_* ≅ π_* f_*` for `h = f π`. -/
def schemePushforwardCompIso :
    pushforward h.toLRSHom ≅ pushforward π.toLRSHom ⋙ pushforward f.toLRSHom :=
  pushforwardCongr (by subst hh; rfl) ≪≫ pushforwardCompIso π.toLRSHom f.toLRSHom

include hh in
lemma relativeNatTrans_comp (M : X'.toLocallyRingedSpace.Modules) :
    (relativeNatTrans h).app M ≫ (analyticPushforwardCompIso π f h hh).hom.app ((modulesAn X').obj M) =
      (modulesAn Y).map ((schemePushforwardCompIso π f h hh).hom.app M) ≫
        (relativeNatTrans f).app ((pushforward π.toLRSHom).obj M) ≫
          (pushforward (analyticMap f)).map ((relativeNatTrans π).app M) :=
  baseChangeMap_comp' (analyticMap_toScheme π) (analyticMap_toScheme f) (analyticMap_toScheme h) _ _ M

include hh in
/-- If `Rᵠ π_* F = 0` and `Rᵠ π^an_* (F^an) = 0` for `q > 0` and `(π_* F)^an ⟶ π^an_* (F^an)` is an isomorphism, then
XII.4.2 holds for `f` and `π_* F` if and only if it holds for `f π` and `F`. -/
theorem isRelativelyComparable_comp_iff (F : X'.toLocallyRingedSpace.Modules)
    (h₁ : ∀ q, IsZero (((pushforward π.toLRSHom).rightDerived (q + 1)).obj F))
    (h₂ : ∀ q, IsZero (((pushforward (analyticMap π)).rightDerived (q + 1)).obj ((modulesAn X').obj F)))
    (h₃ : IsIso ((relativeNatTrans π).app F)) :
    IsRelativelyComparable h F ↔ IsRelativelyComparable f ((pushforward π.toLRSHom).obj F) := by
  rw [isRelativelyComparable_iff, isRelativelyComparable_iff]
  refine forall_congr' fun p ↦ ?_
  let I := injectiveResolution F
  let J := injectiveResolution ((modulesAn X').obj F)
  let L := injectiveResolution ((pushforward π.toLRSHom).obj F)
  have hI : I.IsExactUnder (pushforward π.toLRSHom) := I.isExactUnder_of_isZero _ h₁
  have hJ : J.IsExactUnder (pushforward (analyticMap π)) := J.isExactUnder_of_isZero _ h₂
  let c : pushforward h.toLRSHom ⋙ modulesAn Y ⟶ pushforward π.toLRSHom ⋙ pushforward f.toLRSHom ⋙ modulesAn Y :=
    Functor.whiskerRight (schemePushforwardCompIso π f h hh).hom (modulesAn Y)
  let cAn := (analyticPushforwardCompIso π f h hh).hom
  have hc : IsIso c := inferInstance
  -- the two compositions
  let θ₀ : pushforward h.toLRSHom ⋙ modulesAn Y ⟶
      (pushforward π.toLRSHom ⋙ modulesAn X) ⋙ pushforward (analyticMap f) :=
    c ≫ Functor.whiskerLeft (pushforward π.toLRSHom) (relativeNatTrans f)
  have e₁ := derivedComparison_comp_of_factor (relativeNatTrans h) cAn I (I.isExactUnder (modulesAn X')) (𝟙 _) J hJ
    (𝟙 _) θ₀ (relativeNatTrans π) (hI.comp (modulesAn X)) (fun M ↦ by
      refine (Category.assoc _ _ _).trans ?_
      exact (relativeNatTrans_comp π f h hh M).symm) p
  have e₂ := derivedComparison_comp c (relativeNatTrans f) I hI (𝟙 _) L (L.isExactUnder (modulesAn X))
    ((relativeNatTrans π).app F) (hI.comp (modulesAn X)) p
  have e₃ : relativeMap h F p ≫ derivedComparison cAn J hJ (𝟙 _) p =
      derivedComparison c I hI (𝟙 _) p ≫ relativeMap f ((pushforward π.toLRSHom).obj F) p ≫
        ((pushforward (analyticMap f)).rightDerived p).map ((relativeNatTrans π).app F) := by
    have e₄ := derivedComparison_map (relativeNatTrans f) L (L.isExactUnder (modulesAn X)) (𝟙 _)
      ((relativeNatTrans π).app F) p
    rw [Category.id_comp] at e₄
    refine e₁.trans (Eq.trans ?_ ((e₂.symm).trans (congrArg (_ ≫ ·) e₄.symm)))
    have hθ : θ₀ = c ≫ Functor.whiskerLeft (pushforward π.toLRSHom) (relativeNatTrans f) ≫
        (Functor.associator (pushforward π.toLRSHom) (modulesAn X) (pushforward (analyticMap f))).inv := by
      refine NatTrans.ext (funext fun M ↦ ?_)
      exact congrArg (c.app M ≫ ·) (Category.comp_id _).symm
    have ha : (relativeNatTrans π).app F ≫ (pushforward (analyticMap π)).map (𝟙 ((modulesAn X').obj F)) ≫ 𝟙 _ =
        (modulesAn X).map (𝟙 ((pushforward π.toLRSHom).obj F)) ≫ (relativeNatTrans π).app F := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact (congrArg ((relativeNatTrans π).app F ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)
    rw [hθ, ha]
  have hs : IsIso (derivedComparison c I hI (𝟙 _) p) := by
    refine isIso_derivedComparison c (fun K _ q ↦ ?_) p I hI
    refine IsZero.of_iso ?_ (rightDerivedPostIso (F := pushforward f.toLRSHom) (modulesAn Y)
      (injectiveResolution ((pushforward π.toLRSHom).obj K)) (q + 1)).symm
    exact (modulesAn Y).map_isZero (isZero_rightDerived_pushforward_pushforward π.toLRSHom f.toLRSHom K q)
  have ht : IsIso (derivedComparison cAn J hJ (𝟙 _) p) :=
    isIso_derivedComparison cAn (fun K _ q ↦ isZero_rightDerived_pushforward_pushforward _ _ K q) p J hJ
  constructor
  · intro _
    have : IsIso (derivedComparison c I hI (𝟙 _) p ≫ relativeMap f ((pushforward π.toLRSHom).obj F) p ≫
        ((pushforward (analyticMap f)).rightDerived p).map ((relativeNatTrans π).app F)) := e₃ ▸ inferInstance
    have := IsIso.of_isIso_comp_left (derivedComparison c I hI (𝟙 _) p) (relativeMap f
      ((pushforward π.toLRSHom).obj F) p ≫
        ((pushforward (analyticMap f)).rightDerived p).map ((relativeNatTrans π).app F))
    exact IsIso.of_isIso_comp_right _ (((pushforward (analyticMap f)).rightDerived p).map ((relativeNatTrans π).app F))
  · intro _
    have : IsIso (relativeMap h F p ≫ derivedComparison cAn J hJ (𝟙 _) p) := by
      rw [e₃]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (derivedComparison cAn J hJ (𝟙 _) p)

end Comp

end SGA.SGA1.ExposeXII.AnalyticGluing
