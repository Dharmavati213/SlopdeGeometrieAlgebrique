/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PicardRestrictionPullback
import StacksFrontier.AlgebraicGeometry.CohomologyGlobalSectionScalar.Basic
import StacksFrontier.AlgebraicGeometry.PicardScheme.SectionPullbackInvertible
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerUnitHoms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInternalHom
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.StructureSheaf

/-!
# Invertible modules and first-order thickenings

Let `i : X ⟶ X'` be a first-order thickening of schemes with (square-zero) ideal sheaf `ℐ`. By
[Stacks, Tag 0C6R] there is an exact sequence
`H⁰(X', 𝒪*) → H⁰(X, 𝒪*) → H¹(X, ℐ) → Pic(X') → Pic(X) → H²(X, ℐ)`. This file draws the
consequences of `H¹(X, ℐ) = 0` in the language of modules.

* `injective_schemePullbackClass_of_forall_eq_zero`: if `H¹(X, ℐ) = 0`, inverse image
  `Pic(X') → Pic(X)` is injective (the surjectivity when `H²(X, ℐ) = 0` is
  `Stacks.PuncturedSpectrumPicard.surjective_schemePullbackClass_of_forall_eq_zero`);
* `exists_isUnit_appTop_eq`: if `H¹(X, ℐ) = 0`, every invertible function on `X` lifts to an
  invertible function on `X'`;
* `exists_mapIso_eq`: if `H¹(X, ℐ) = 0`, every isomorphism `i^*P ≅ i^*Q` between
  the restrictions of invertible `𝒪_X'`-modules `P`, `Q` lifts to an isomorphism `P ≅ Q`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace SGA.FirstOrderThickening

open Stacks.Thickenings (IsFirstOrderThickening picardRestriction unitsToSubCohomology
  unitsRestrictionSheafHom unitsRestrictionSheafHom_app unitsCohomologyEquiv picardOfIdeal
  unitsCohomologyPicardEquiv idealAddSheafOnSub idealAddSheaf pushforwardUnitsSheaf
  idealCohomologyEquiv bijective_abelianEdgeMap_of_isClosedEmbedding)
open Stacks.Cohomology.Generators (unitsSheaf)
open Stacks.Cohomology.LerayLowDegree (abelianCohomology abelianEdgeMap)
open Stacks.Picard.FirstCohomology (h1UnitsAddEquivPicard h1UnitsAddEquivPicard_naturality)
open Stacks.Picard (schemePullbackClass)
open Stacks.PuncturedSpectrumPicard (cohomologyRightDerivedExtIso)

attribute [local implicit_reducible] TopCat.Sheaf

/-- `Ext` of abelian sheaves on a topological space is computed in the universe of the sections
(the category has enough injectives). -/
local instance hasExtAbelianSheaf (Y : TopCat.{u}) :
    HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} Y) :=
  hasExt_of_enoughInjectives _

attribute [local instance] Stacks.Cohomology.Generators.picardGroupAddCommGroup

variable {X X' : Scheme.{u}}

/-! ### `Pic(X') → Pic(X)` is injective if `H¹(X, ℐ) = 0` -/

private lemma injective_of_conjugate {A B A' B' : Type*} (f : A → B) (g : A' → B') (eA : A ≃ A')
    (eB : B ≃ B') (h : ∀ x, g (eA x) = eB (f x)) (hf : Function.Injective f) :
    Function.Injective g := by
  have : g = eB ∘ f ∘ eA.symm := by
    funext x
    simp [← h]
  rw [this]
  exact eB.injective.comp (hf.comp eA.symm.injective)

/-- Inverse image of Picard classes along a first-order thickening is injective if the map
`picardRestriction` of [Stacks, Tag 0C6R] is: both are conjugate to the map induced on `H¹` by
`𝒪_X'^* → i_* 𝒪_X^*`. -/
theorem injective_schemePullbackClass_of_injective_picardRestriction (i : X ⟶ X')
    (hi : IsFirstOrderThickening i) (h : Function.Injective (picardRestriction i hi)) :
    Function.Injective (schemePullbackClass i) := by
  -- `H¹(X', 𝒪*) → H¹(X', i_* 𝒪*)` as `Ext` groups
  have h1 : Function.Injective (unitsToSubCohomology i 1) := by
    refine injective_of_conjugate _ _ (unitsCohomologyPicardEquiv X').symm.toEquiv
      (((unitsCohomologyEquiv i hi 1).symm.trans (unitsCohomologyPicardEquiv X)).symm.toEquiv)
      (fun x ↦ ?_) h
    apply ((unitsCohomologyEquiv i hi 1).symm.trans (unitsCohomologyPicardEquiv X)).injective
    exact (((unitsCohomologyEquiv i hi 1).symm.trans
      (unitsCohomologyPicardEquiv X)).apply_symm_apply _).symm
  -- the same as right derived functors
  have h2 : Function.Injective ((abelianCohomology.{u, u} X' ⊤ 1).map
      (unitsRestrictionSheafHom i)) := by
    refine injective_of_conjugate _ _
      ((cohomologyRightDerivedExtIso X').app
        (unitsSheaf X'.toLocallyRingedSpace.toRingedSpace)).symm.addCommGroupIsoToAddEquiv.toEquiv
      ((cohomologyRightDerivedExtIso X').app
        (pushforwardUnitsSheaf i)).symm.addCommGroupIsoToAddEquiv.toEquiv (fun x ↦ ?_) h1
    exact (ConcreteCategory.congr_hom
      ((cohomologyRightDerivedExtIso X').inv.naturality (unitsRestrictionSheafHom i)) x).symm
  have hedge := bijective_abelianEdgeMap_of_isClosedEmbedding i.base hi.1.isClosedEmbedding
    (unitsSheaf X.toLocallyRingedSpace.toRingedSpace)
  let eEdge := AddEquiv.ofBijective
    ((abelianEdgeMap.{u, u} i.base 1).app
      (unitsSheaf X.toLocallyRingedSpace.toRingedSpace)).hom hedge
  refine injective_of_conjugate _ _ (h1UnitsAddEquivPicard X').toEquiv
    ((eEdge.trans (h1UnitsAddEquivPicard X)).toEquiv) (fun c ↦ ?_) h2
  rw [← Stacks.PuncturedSpectrumPicard.unitsPushforwardMap_eq_unitsRestriction]
  exact (h1UnitsAddEquivPicard_naturality i c).symm

/-- If `H¹(X, ℐ) = 0` for the ideal `ℐ` of a first-order thickening `i : X ⟶ X'`, inverse image
`Pic(X') → Pic(X)` is injective ([Stacks, Tag 0C6R]). -/
theorem injective_schemePullbackClass_of_forall_eq_zero (i : X ⟶ X')
    (hi : IsFirstOrderThickening i)
    (h1 : ∀ x : CategoryTheory.Sheaf.H.{u} (idealAddSheafOnSub i) 1, x = 0) :
    Function.Injective (schemePullbackClass i) := by
  refine injective_schemePullbackClass_of_injective_picardRestriction i hi ?_
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨x, rfl⟩ := (Stacks.Thickenings.exact_picardOfIdeal i hi c).1 hc
  rw [h1 x, map_zero]

/-! ### Units lift if `H¹(X, ℐ) = 0` -/

/-- If `H¹(X, ℐ) = 0` for the ideal `ℐ` of a first-order thickening `i : X ⟶ X'`, every invertible
function on `X` is the restriction of an invertible function on `X'` ([Stacks, Tag 0C6R]). -/
theorem exists_isUnit_appTop_eq (i : X ⟶ X') (hi : IsFirstOrderThickening i)
    (h1 : ∀ x : CategoryTheory.Sheaf.H.{u} (idealAddSheafOnSub i) 1, x = 0) (s : Γ(X, ⊤))
    (hs : IsUnit s) : ∃ t : Γ(X', ⊤), IsUnit t ∧ i.appTop t = s := by
  obtain ⟨u, rfl⟩ := hs
  let J := Opens.grothendieckTopology X'
  let hT : IsTerminal (⊤ : X'.Opens) := Limits.isTerminalTop
  let F := unitsSheaf X'.toLocallyRingedSpace.toRingedSpace
  let G := pushforwardUnitsSheaf i
  let x : CategoryTheory.Sheaf.H.{u} G 0 :=
    (CategoryTheory.Sheaf.H.equiv₀ (J := J) G hT).symm (Additive.ofMul u)
  have hx : Stacks.Thickenings.thickeningBoundary i hi 0 x = 0 := by
    rw [← (idealCohomologyEquiv i hi 1).apply_symm_apply
      (Stacks.Thickenings.thickeningBoundary i hi 0 x), h1 ((idealCohomologyEquiv i hi 1).symm _),
      map_zero]
  obtain ⟨y, hy⟩ := (Stacks.Thickenings.exact_unitsToSubCohomology i hi 0 x).1 hx
  let v : Additive (Γ(X', ⊤)ˣ) := CategoryTheory.Sheaf.H.equiv₀ (J := J) F hT y
  have hv : (unitsRestrictionSheafHom i).hom.app (op ⊤) v = Additive.ofMul u := by
    have h := CategoryTheory.Sheaf.H.equiv₀_naturality (J := J) hT (unitsRestrictionSheafHom i) y
    exact h.trans ((congrArg (CategoryTheory.Sheaf.H.equiv₀ (J := J) G hT) hy).trans
      ((CategoryTheory.Sheaf.H.equiv₀ (J := J) G hT).apply_symm_apply (Additive.ofMul u)))
  refine ⟨(v.toMul : Γ(X', ⊤)), v.toMul.isUnit, ?_⟩
  have h2 := (unitsRestrictionSheafHom_app i ⊤ v.toMul).symm.trans hv
  exact congrArg (fun w : Γ(X, ⊤)ˣ ↦ (w : Γ(X, ⊤))) (Additive.ofMul.injective h2)

/-! ### Automorphisms lift if `H¹(X, ℐ) = 0` -/

/-- A purely categorical step: let `F` be a functor, `T`, `U` fully faithful endofunctors of its
source and target with `T ⋙ F ≅ F ⋙ U`. If the automorphisms of `F(A)` lift to automorphisms of
`A`, those of `F(T(A))` lift to automorphisms of `T(A)`. -/
private lemma exists_mapIso_eq_of_tensor {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    (T : C ⥤ C) (U : D ⥤ D) (hU : U.FullyFaithful) (e : T ⋙ F ≅ F ⋙ U) {A : C}
    (hA : ∀ a : F.obj A ≅ F.obj A, ∃ b : A ≅ A, F.mapIso b = a)
    (a : F.obj (T.obj A) ≅ F.obj (T.obj A)) : ∃ b : T.obj A ≅ T.obj A, F.mapIso b = a := by
  obtain ⟨b, hb⟩ := hA (hU.preimageIso ((e.app A).symm ≪≫ a ≪≫ e.app A))
  refine ⟨T.mapIso b, Iso.ext ?_⟩
  have h1 : U.map (F.map b.hom) = e.inv.app A ≫ a.hom ≫ e.hom.app A := by
    have := congrArg (fun z : F.obj A ≅ F.obj A ↦ U.map z.hom) hb
    simpa using this
  have h2 := e.hom.naturality b.hom
  simp only [Functor.comp_map] at h2
  change F.map (T.map b.hom) = a.hom
  rw [← cancel_mono (e.hom.app A), h2, h1]
  simp

private lemma exists_mapIso_eq_of_iso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    (e : A ≅ B) (hA : ∀ a : F.obj A ≅ F.obj A, ∃ b : A ≅ A, F.mapIso b = a)
    (a : F.obj B ≅ F.obj B) : ∃ b : B ≅ B, F.mapIso b = a := by
  obtain ⟨b, hb⟩ := hA (F.mapIso e ≪≫ a ≪≫ (F.mapIso e).symm)
  refine ⟨e.symm ≪≫ b ≪≫ e, Iso.ext ?_⟩
  have h := congrArg Iso.hom hb
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv] at h
  simp [h, ← Functor.map_comp_assoc, ← Functor.map_comp]

section Automorphisms

/-- Multiplication by an invertible global function is an isomorphism. -/
theorem isIso_globalSmul {t : Γ(X, ⊤)} (ht : IsUnit t) (M : X.Modules) :
    IsIso (globalSmul t M) := by
  obtain ⟨v, hv⟩ := ht.exists_right_inv
  refine ⟨globalSmul v M, ?_, ?_⟩
  · rw [← globalSmul_mul, hv, globalSmul_one]
  · rw [← globalSmul_mul, mul_comm, hv, globalSmul_one]

/-- Multiplication by a global function `t` on a direct image `f_* N` is the direct image of
multiplication by `f^♯ t` on `N`. -/
theorem pushforward_map_globalSmul (f : X ⟶ X') (N : X.Modules) (t : Γ(X', ⊤)) :
    (Scheme.Modules.pushforward f).map (globalSmul (f.appTop t) N) =
      globalSmul t ((Scheme.Modules.pushforward f).obj N) := by
  ext U x
  have e : restrictTop (f.appTop t) (f ⁻¹ᵁ U) = f.app U (restrictTop t U) :=
    (ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : U ≤ ⊤)).op) t).symm
  have h1 := globalSmul_app (f.appTop t) N (f ⁻¹ᵁ U) x
  have h2 := globalSmul_app t ((Scheme.Modules.pushforward f).obj N) U x
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [e]
  rfl

/-- The inverse image of multiplication by `t` is multiplication by `f^♯ t`. -/
theorem pullback_map_globalSmul (f : X ⟶ X') (M : X'.Modules) (t : Γ(X', ⊤)) :
    (Scheme.Modules.pullback f).map (globalSmul t M) =
      globalSmul (f.appTop t) ((Scheme.Modules.pullback f).obj M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, pushforward_map_globalSmul]
  exact (adj.unit.naturality (globalSmul t M)).symm.trans
    (comp_globalSmul t (adj.unit.app M)).symm

/-- An endomorphism of `𝒪_X` is multiplication by a global function. -/
theorem exists_eq_globalSmul_unit (χ : X.unitModule ⟶ X.unitModule) :
    ∃ s : Γ(X, ⊤), χ = globalSmul s X.unitModule := by
  let e := Stacks.Algebraization.unitHomEquivTop X.unitModule
  refine ⟨e χ, e.injective ?_⟩
  have h := globalSmul_app_top (e χ) X.unitModule (1 : Γ(X, ⊤))
  have h2 : ∀ a : Γ(X, ⊤), a * 1 = a := mul_one
  exact (h2 (e χ)).symm.trans h.symm

/-- An automorphism of `𝒪_X` is multiplication by an invertible global function. -/
theorem exists_isUnit_eq_globalSmul_unit (χ : X.unitModule ≅ X.unitModule) :
    ∃ s : Γ(X, ⊤), IsUnit s ∧ χ.hom = globalSmul s X.unitModule := by
  obtain ⟨s, hs⟩ := exists_eq_globalSmul_unit χ.hom
  obtain ⟨s', hs'⟩ := exists_eq_globalSmul_unit χ.inv
  refine ⟨s, IsUnit.of_mul_eq_one s' ?_, hs⟩
  have h1 : globalSmul (s * s') X.unitModule = globalSmul 1 X.unitModule := by
    rw [globalSmul_mul, globalSmul_one, ← hs, ← hs', χ.hom_inv_id]
  have h2 := congrArg (fun ψ : X.unitModule ⟶ X.unitModule ↦
    (Scheme.Modules.Hom.app ψ ⊤ (1 : Γ(X, ⊤)) : Γ(X, ⊤))) h1
  simp only at h2
  have h3 := (globalSmul_app_top (s * s') X.unitModule (1 : Γ(X, ⊤))).symm.trans
    (h2.trans (globalSmul_app_top 1 X.unitModule (1 : Γ(X, ⊤))))
  have h4 : s * s' * 1 = 1 * (1 : Γ(X, ⊤)) := h3
  simpa using h4

variable (i : X ⟶ X') (hlift : ∀ s : Γ(X, ⊤), IsUnit s → ∃ t : Γ(X', ⊤), IsUnit t ∧ i.appTop t = s)
include hlift

/-- If invertible functions lift along `i : X ⟶ X'`, so do the automorphisms of `i^* 𝒪_X'`. -/
theorem exists_mapIso_eq_unit (a : (Scheme.Modules.pullback i).obj X'.unitModule ≅
    (Scheme.Modules.pullback i).obj X'.unitModule) :
    ∃ b : X'.unitModule ≅ X'.unitModule, (Scheme.Modules.pullback i).mapIso b = a := by
  let e : (Scheme.Modules.pullback i).obj X'.unitModule ≅ X.unitModule :=
    Scheme.Modules.pullbackUnitIso i
  obtain ⟨s, hs, hχ⟩ := exists_isUnit_eq_globalSmul_unit (e.symm ≪≫ a ≪≫ e)
  obtain ⟨t, ht, rfl⟩ := hlift s hs
  have := isIso_globalSmul ht X'.unitModule
  refine ⟨asIso (globalSmul t X'.unitModule), Iso.ext ?_⟩
  change (Scheme.Modules.pullback i).map (globalSmul t X'.unitModule) = a.hom
  rw [pullback_map_globalSmul, ← cancel_mono e.hom, ← comp_globalSmul, ← hχ]
  simp

/-- If invertible functions lift along `i : X ⟶ X'`, so do the automorphisms of `i^* P` for every
invertible `𝒪_X'`-module `P` (tensoring with `P` is an equivalence commuting with `i^*`). -/
theorem exists_mapIso_eq_of_isInvertible (P : X'.Modules) [Stacks.Ample.IsInvertibleModule X' P]
    (a : (Scheme.Modules.pullback i).obj P ≅ (Scheme.Modules.pullback i).obj P) :
    ∃ b : P ≅ P, (Scheme.Modules.pullback i).mapIso b = a := by
  have hP : Stacks.SheafOfModules.IsInvertible X'.presheaf X'.ringCatSheaf.2 P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2 ‹_›
  have hiP : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj P) :=
    Stacks.RingedSpace.modulePullback_isInvertible i.toLRSHom.toShHom P
  have hU : (((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩).obj ((Scheme.Modules.pullback i).obj P))).IsEquivalence :=
    Stacks.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj P)
  let T : X'.Modules ⥤ X'.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
    ⟨X'.presheaf, X'.IsSheaf⟩).obj P
  let U : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
    ⟨X.presheaf, X.IsSheaf⟩).obj ((Scheme.Modules.pullback i).obj P)
  have : U.IsEquivalence := hU
  let e : T ⋙ Scheme.Modules.pullback i ≅ Scheme.Modules.pullback i ⋙ U :=
    Stacks.PullbackSheafTensor.pullbackTensorLeftIso i.toLRSHom.toShHom P
  let r : T.obj X'.unitModule ≅ P :=
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X'.presheaf X'.ringCatSheaf.2 P
  exact exists_mapIso_eq_of_iso (Scheme.Modules.pullback i) r
    (exists_mapIso_eq_of_tensor (Scheme.Modules.pullback i) T U
      (Functor.FullyFaithful.ofFullyFaithful U) e (exists_mapIso_eq_unit i hlift)) a

end Automorphisms

/-- **Isomorphisms of invertible modules lift along a first-order thickening** `i : X ⟶ X'` with
`H¹(X, ℐ) = 0`: every isomorphism `i^*P ≅ i^*Q`, `P` and `Q` invertible on `X'`, is the inverse
image of an isomorphism `P ≅ Q`. (`P ≅ Q` because `Pic(X') → Pic(X)` is injective; the given
isomorphism differs from the inverse image of any other by a unit of `X`, which lifts.) -/
theorem exists_mapIso_eq (i : X ⟶ X') (hi : IsFirstOrderThickening i)
    (h1 : ∀ x : CategoryTheory.Sheaf.H.{u} (idealAddSheafOnSub i) 1, x = 0) (P Q : X'.Modules)
    [Stacks.Ample.IsInvertibleModule X' P] [Stacks.Ample.IsInvertibleModule X' Q]
    (a : (Scheme.Modules.pullback i).obj P ≅ (Scheme.Modules.pullback i).obj Q) :
    ∃ b : P ≅ Q, (Scheme.Modules.pullback i).mapIso b = a := by
  have hP : Stacks.SheafOfModules.IsInvertible X'.presheaf X'.ringCatIsSheaf P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2 ‹_›
  have hQ : Stacks.SheafOfModules.IsInvertible X'.presheaf X'.ringCatIsSheaf Q :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ Q).2 ‹_›
  have hcl : X'.picardClass P hP = X'.picardClass Q hQ := by
    apply injective_schemePullbackClass_of_forall_eq_zero i hi h1
    refine (Stacks.Picard.pullbackClass_classOf i.toLRSHom.toShHom P hP).trans
      (Eq.trans ?_ (Stacks.Picard.pullbackClass_classOf i.toLRSHom.toShHom Q hQ).symm)
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨a⟩
  obtain ⟨b₀⟩ : Nonempty (P ≅ Q) := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 hcl
  obtain ⟨b, hb⟩ := exists_mapIso_eq_of_isInvertible i (exists_isUnit_appTop_eq i hi h1) P
    (a ≪≫ (Scheme.Modules.pullback i).mapIso b₀.symm)
  refine ⟨b ≪≫ b₀, Iso.ext ?_⟩
  have h := congrArg Iso.hom hb
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom] at h
  simp [h, ← Functor.map_comp]

end SGA.FirstOrderThickening
