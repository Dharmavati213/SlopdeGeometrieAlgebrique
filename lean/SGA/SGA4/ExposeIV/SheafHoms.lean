/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import SGA.SGA4.ExposeIV.LeftAdjoints

/-!
# SGA 4 IV 10.3–10.8: sheaves of maps and morphisms of topoi

`E` and `E'` are categories with products and internal `Hom` (SGA: topoi). We write `ℋom(X, Y)` for
the internal `Hom`, which is `(ihom X).obj Y` in Lean. A morphism `v : E → E'` is a pair of adjoint
functors `v^* ⊣ v_*` such that `v^*` keeps finite products.

* `pushforwardSheafHomIso`: 10.3, `v_* ℋom(v^* Y, X) = ℋom(Y, v_* X)`.
* `psiMap`, `isIso_psiMap_iff`: 10.5.1 and 10.6 (1).
* `lambdaMap`, `phiMap`, `isIso_phiMap_iff`: 10.5.2, 10.5.4 and 10.6 (2), (i) ⇔ (iii).
* `isIso_lambdaMap_over`, `restrictSheafHomIso`: 10.7 (1).
* `pushforwardRestrictIso`, `homSheafHomEquiv`: 10.8.

Not here: the map `Ξ_v` of 10.5.3, with 10.6 (2) (ii); that (i) of 10.6 (2) gives a left adjoint
`v_!`; 10.7 (2), (3); 10.4. For a small site and one universe, 10.4 is 10.3 for the functors
"sheaf to presheaf" and "associated sheaf"; it is not restated.
-/

universe w v u u'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace SGA.SGA4.ExposeIV

section

variable {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  {E' : Type u'} [Category.{v} E'] [CartesianMonoidalCategory E'] [MonoidalClosed E']
  {vs : E' ⥤ E} {vd : E ⥤ E'} (adj : vs ⊣ vd)
  [PreservesLimitsOfShape (Discrete WalkingPair) vs]

/-- IV.10.3: `v_* ℋom(v^* Y, X) = ℋom(Y, v_* X)`, naturally in `X`. -/
noncomputable def pushforwardSheafHomIso (Y : E') : ihom (vs.obj Y) ⋙ vd ≅ vd ⋙ ihom Y :=
  ((adj.comp (ihom.adjunction (vs.obj Y))).ofNatIsoLeft
    (CartesianMonoidalCategory.prodComparisonNatIso vs Y).symm).rightAdjointUniq
      ((ihom.adjunction Y).comp adj)

/-- The map `v_* X × Z ↦ X × v^* Z` on the side of `E`. -/
noncomputable def psiTensor (X : E) : tensorLeft (vd.obj X) ⋙ vs ⟶ vs ⋙ tensorLeft X :=
  (CartesianMonoidalCategory.prodComparisonNatIso vs (vd.obj X)).hom ≫
    Functor.whiskerLeft vs ((curriedTensor E).map (adj.counit.app X))

/-- IV.10.5.1: the map `Ψ_v : v_* ℋom(X, Y) → ℋom(v_* X, v_* Y)`, natural in `Y`. -/
noncomputable def psiMap (X : E) : ihom X ⋙ vd ⟶ vd ⋙ ihom (vd.obj X) :=
  conjugateEquiv (adj.comp (ihom.adjunction X)) ((ihom.adjunction (vd.obj X)).comp adj)
    (psiTensor adj X)

/-- IV.10.6 (1): `Ψ_v` is an isomorphism for all `Y` if and only if `v^* v_* X → X` is an
isomorphism. -/
theorem isIso_psiMap_iff [PreservesLimit (Functor.empty.{0} E') vs] (X : E) :
    IsIso (psiMap adj X) ↔ IsIso (adj.counit.app X) := by
  have h₁ : IsIso (psiMap adj X) ↔ IsIso (psiTensor adj X) := by
    constructor
    · intro h
      have : IsIso (conjugateEquiv (adj.comp (ihom.adjunction X))
        ((ihom.adjunction (vd.obj X)).comp adj) (psiTensor adj X)) := h
      exact conjugateEquiv_of_iso (adj.comp (ihom.adjunction X))
        ((ihom.adjunction (vd.obj X)).comp adj) (psiTensor adj X)
    · intro h
      exact conjugateEquiv_iso _ _ _
  rw [h₁]
  constructor
  · intro h
    -- look at the final object
    have : IsIso ((psiTensor adj X).app (𝟙_ E')) := inferInstance
    have h₂ : IsIso (adj.counit.app X ▷ vs.obj (𝟙_ E')) := by
      let t := (CartesianMonoidalCategory.prodComparisonNatIso vs (vd.obj X)).hom.app (𝟙_ E')
      have e : (psiTensor adj X).app (𝟙_ E') = t ≫ adj.counit.app X ▷ vs.obj (𝟙_ E') := rfl
      rw [e] at this
      exact IsIso.of_isIso_comp_left t _
    have hT : IsTerminal (vs.obj (𝟙_ E')) :=
      IsTerminal.isTerminalObj vs _ isTerminalTensorUnit
    have hfst (Y : E) : IsIso (fst Y (vs.obj (𝟙_ E'))) :=
      ⟨lift (𝟙 Y) (hT.from Y), hom_ext _ _ (by simp) (hT.hom_ext _ _), by simp⟩
    have e : adj.counit.app X ▷ vs.obj (𝟙_ E') ≫ fst _ _ = fst _ _ ≫ adj.counit.app X := by simp
    have := hfst
    have : IsIso (fst _ (vs.obj (𝟙_ E')) ≫ adj.counit.app X) := by
      rw [← e]
      infer_instance
    exact IsIso.of_isIso_comp_left (fst _ (vs.obj (𝟙_ E'))) _
  · intro h
    have : IsIso ((curriedTensor E).map (adj.counit.app X)) := inferInstance
    have : IsIso (Functor.whiskerLeft vs ((curriedTensor E).map (adj.counit.app X))) :=
      inferInstance
    exact IsIso.comp_isIso

/-- IV.10.5.4: the map `Φ_v : v^* ℋom(X, Y) → ℋom(v^* X, v^* Y)`, natural in `Y`. (This is SGA's
second definition.) -/
noncomputable def phiMap (vs : E' ⥤ E) [PreservesLimitsOfShape (Discrete WalkingPair) vs] (X : E') :
    ihom X ⋙ vs ⟶ vs ⋙ ihom (vs.obj X) :=
  (expComparison vs X).natTrans

/-- IV.10.5.2: the map `Λ_v : v_!(v^* Y × X) → Y × v_! X`, natural in `X`. SGA writes the factors in
the other order. -/
noncomputable def lambdaMap {vl : E ⥤ E'} (adj' : vl ⊣ vs) (Y : E') :
    tensorLeft (vs.obj Y) ⋙ vl ⟶ vl ⋙ tensorLeft Y :=
  (frobeniusMorphism vs adj' Y).natTrans

/-- IV.10.6 (2), (i) ⇔ (iii), when `v_!` exists. -/
theorem isIso_phiMap_iff {vl : E ⥤ E'} (adj' : vl ⊣ vs) (X : E') :
    IsIso (phiMap vs X) ↔ IsIso (lambdaMap adj' X) :=
  ⟨fun h ↦ have : IsIso (expComparison vs X).natTrans := h
    frobeniusMorphism_iso_of_expComparison_iso vs adj' X,
    fun h ↦ have : IsIso (frobeniusMorphism vs adj' X) := h
      expComparison_iso_of_frobeniusMorphism_iso vs adj' X⟩

end

/-! ### 10.7, 10.8: localization -/

section Localization

variable {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E] (Z : E)

section

variable [CartesianMonoidalCategory (Over Z)]

/-- IV.10.7: for the localization `j_Z`, the map `Λ` is an isomorphism. -/
theorem isIso_lambdaMap_over (Y : E) : IsIso (lambdaMap (forgetAdjToOver Z) Y) := by
  have key (X' : Over Z) : IsIso ((lambdaMap (forgetAdjToOver Z) Y).app X') := by
    let L := Over.forget Z
    let F := toOver Z
    let adj : L ⊣ F := forgetAdjToOver Z
    let P : Over Z := F.obj Y ⊗ X'
    let Λ : P.left ⟶ Y ⊗ X'.left := (lambdaMap adj Y).app X'
    have hΛ : Λ = CartesianMonoidalCategory.prodComparison L (F.obj Y) X' ≫
        adj.counit.app Y ▷ L.obj X' := rfl
    have hΛ₁ : Λ ≫ fst Y X'.left = L.map (fst (F.obj Y) X') ≫ adj.counit.app Y := by
      rw [hΛ, Category.assoc]
      erw [whiskerRight_fst]
      rw [← Category.assoc]
      exact congrArg (· ≫ adj.counit.app Y)
        (CartesianMonoidalCategory.prodComparison_fst L (F.obj Y) X')
    have hΛ₂ : Λ ≫ snd Y X'.left = L.map (snd (F.obj Y) X') := by
      rw [hΛ, Category.assoc]
      erw [whiskerRight_snd]
      exact CartesianMonoidalCategory.prodComparison_snd L (F.obj Y) X'
    -- the inverse map
    let T : Over Z := Over.mk (snd Y X'.left ≫ X'.hom)
    let a : T ⟶ F.obj Y := adj.homEquiv T Y (fst Y X'.left)
    let b : T ⟶ X' := Over.homMk (snd Y X'.left)
    have ha : a.left ≫ adj.counit.app Y = fst Y X'.left := by
      have := (adj.homEquiv_counit (X := T) (Y := Y) (g := a)).symm
      exact this.trans ((adj.homEquiv T Y).symm_apply_apply _)
    let c : T ⟶ P := lift a b
    have hc₁ : c.left ≫ L.map (fst (F.obj Y) X') = a.left :=
      congrArg CommaMorphism.left (lift_fst a b)
    have hc₂ : c.left ≫ L.map (snd (F.obj Y) X') = snd Y X'.left :=
      congrArg CommaMorphism.left (lift_snd a b)
    let ℓ : P ⟶ T := Over.homMk Λ (by
      change Λ ≫ snd Y X'.left ≫ X'.hom = P.hom
      rw [← Category.assoc, hΛ₂]
      exact Over.w (snd (F.obj Y) X'))
    have hℓ : ℓ ≫ c = 𝟙 P := by
      refine hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.id_comp]
        refine (adj.homEquiv P Y).symm.injective ?_
        rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
        exact hΛ₁.trans (adj.homEquiv_counit (g := fst (F.obj Y) X')).symm
      · rw [Category.assoc, lift_snd, Category.id_comp]
        exact Over.OverMorphism.ext hΛ₂
    refine ⟨c.left, congrArg CommaMorphism.left hℓ, ?_⟩
    change c.left ≫ Λ = 𝟙 (Y ⊗ X'.left)
    refine hom_ext _ _ ?_ ?_
    · rw [Category.assoc, hΛ₁, ← Category.assoc, hc₁, ha]
      exact (Category.id_comp _).symm
    · rw [Category.assoc, hΛ₂, hc₂]
      exact (Category.id_comp _).symm
  exact NatIso.isIso_of_isIso_app _

/-- IV.10.7 (1): `j_Z^* ℋom(X, Y) = ℋom(j_Z^* X, j_Z^* Y)`, naturally in `Y`. Here `j_Z^*` is
`X ↦ (X × Z → Z)`. -/
noncomputable def restrictSheafHomIso [MonoidalClosed E] [MonoidalClosed (Over Z)]
    [PreservesLimitsOfShape (Discrete WalkingPair) (toOver Z)] (X : E) :
    ihom X ⋙ toOver Z ≅ toOver Z ⋙ ihom ((toOver Z).obj X) :=
  have := (isIso_phiMap_iff (forgetAdjToOver Z) X).2 (isIso_lambdaMap_over Z X)
  asIso (phiMap (toOver Z) X)

end

/-- IV.10.8 (1): `j_{Z*} j_Z^* Y = ℋom(Z, Y)`, naturally in `Y`. -/
noncomputable def pushforwardRestrictIso [BraidedCategory E] [MonoidalClosed E] {jd : Over Z ⥤ E}
    (adj : toOver Z ⊣ jd) : toOver Z ⋙ jd ≅ ihom Z :=
  ((adj.comp (forgetAdjToOver Z)).ofNatIsoLeft
    (NatIso.ofComponents (F := toOver Z ⋙ Over.forget Z) (G := tensorLeft Z) (fun Y ↦ β_ Y Z)
      (fun f ↦ BraidedCategory.braiding_naturality_left f Z))).rightAdjointUniq
        (ihom.adjunction Z)

/-- IV.10.8 (2): the maps from `Z` to `ℋom(X, Y)` are the maps from `j_Z^* X` to `j_Z^* Y`. -/
noncomputable def homSheafHomEquiv [MonoidalClosed E] (X Y : E) :
    (Z ⟶ (ihom X).obj Y) ≃ ((toOver Z).obj X ⟶ (toOver Z).obj Y) :=
  ((ihom.adjunction X).homEquiv Z Y).symm.trans
    ((forgetAdjToOver Z).homEquiv ((toOver Z).obj X) Y)

end Localization

end SGA.SGA4.ExposeIV
