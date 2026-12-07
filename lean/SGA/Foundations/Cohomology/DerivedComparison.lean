/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ResolutionDerived

/-!
# Comparison maps of derived functors

Let `F : A ⥤ B`, `E : A ⥤ A'`, `G : A' ⥤ B` be additive functors and `θ : F ⟶ E ⋙ G`. Let `I` be an injective
resolution of `X` such that `E I` is still a resolution. For `a : E X ⟶ Y` we define a map
`Rᵖ F (X) ⟶ Rᵖ G (Y)` (`derivedComparison`). Examples:

* `E` exact: the map `Rᵖ F (X) ⟶ Rᵖ G (E X)`;
* `F = E ⋙ G` and `Rᵠ E (X) = 0` for `q > 0`: the edge map `Rᵖ (E ⋙ G) (X) ⟶ Rᵖ G (E X)`.

We prove that this map does not depend on `I`, is natural, is compatible with compositions (`derivedComparison_comp`,
`derivedComparison_whisker`) and with connecting maps (`derivedComparison_delta`). It is an isomorphism if `θ` is, and if
`E` maps injective objects to `G`-acyclic objects (`isIso_derivedComparison`).
-/

noncomputable section

namespace CategoryTheory

open Limits Category Stacks.Cohomology.RightDerivedDelta

variable {A A' A'' B B' : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A'] [Category* A'']
  [Abelian A''] [Category* B] [Abelian B] [Category* B'] [Abelian B']

section Exact

variable {X : A} (I : InjectiveResolution X) (E : A ⥤ A') [E.Additive]

/-- `E` maps the injective resolution `I` of `X` to a resolution of `E X`. -/
structure InjectiveResolution.IsExactUnder : Prop where
  mono : Mono (E.map I.aug)
  exact₀ : (ShortComplex.mk (E.map I.aug) (E.map (I.cocomplex.d 0 1))
    (by rw [← E.map_comp, I.aug_d, E.map_zero])).Exact
  exact_succ : ∀ n, (ShortComplex.mk (E.map (I.cocomplex.d n (n + 1)))
    (E.map (I.cocomplex.d (n + 1) (n + 2)))
    (by rw [← E.map_comp, I.cocomplex.d_comp_d, E.map_zero])).Exact

variable {I E}

/-- The resolution `E I` of `E X`. -/
abbrev InjectiveResolution.mapOfExact (h : I.IsExactUnder E) : ExactResolution (E.obj X) where
  cocomplex := (E.mapHomologicalComplex _).obj I.cocomplex
  ι := E.map I.aug
  mono := h.mono
  w := by
    change E.map I.aug ≫ E.map (I.cocomplex.d 0 1) = 0
    rw [← E.map_comp, I.aug_d, E.map_zero]
  exact₀ := h.exact₀
  exact_succ := h.exact_succ

variable (I E) in
/-- An exact functor maps a resolution to a resolution. -/
lemma InjectiveResolution.isExactUnder [PreservesFiniteLimits E] [PreservesFiniteColimits E] :
    I.IsExactUnder E :=
  ⟨inferInstance, I.exact₀.map E, fun n ↦ (I.exact_succ n).map E⟩

variable (I E) in
/-- A left exact functor `E` maps `I` to a resolution if `Rᵠ E (X) = 0` for `q > 0`. -/
lemma InjectiveResolution.isExactUnder_of_isZero [PreservesFiniteLimits E] [HasInjectiveResolutions A]
    (h : ∀ q, IsZero ((E.rightDerived (q + 1)).obj X)) : I.IsExactUnder E := by
  refine ⟨inferInstance, I.exact₀.map_of_mono_of_preservesKernel E (inferInstanceAs (Mono I.aug))
    inferInstance, fun n ↦ ?_⟩
  have h₁ := (h n).of_iso (I.isoRightDerivedObj' E (n + 1)).symm
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)] at h₁
  exact h₁

lemma InjectiveResolution.IsExactUnder.isZero_rightDerived [HasInjectiveResolutions A]
    (h : I.IsExactUnder E) (q : ℕ) : IsZero ((E.rightDerived (q + 1)).obj X) := by
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj' E (q + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
  exact h.exact_succ q

/-- If `E` maps `I` to a resolution and `E'` is exact, then `E ⋙ E'` maps `I` to a resolution. -/
lemma InjectiveResolution.IsExactUnder.comp {A'' : Type*} [Category* A''] [Abelian A'']
    (h : I.IsExactUnder E) (E' : A' ⥤ A'') [E'.Additive]
    [PreservesFiniteLimits E'] [PreservesFiniteColimits E'] : I.IsExactUnder (E ⋙ E') :=
  have := h.mono
  ⟨inferInstanceAs (Mono (E'.map (E.map I.aug))), h.exact₀.map E', fun n ↦ (h.exact_succ n).map E'⟩

end Exact

/-- The map of complexes `F K ⟶ G E K` given by `θ : F ⟶ E ⋙ G`. -/
def natTransMap {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
    (θ : F ⟶ E ⋙ G) (K : CochainComplex A ℕ) :
    (F.mapHomologicalComplex (.up ℕ)).obj K ⟶
      (G.mapHomologicalComplex (.up ℕ)).obj ((E.mapHomologicalComplex (.up ℕ)).obj K) where
  f n := θ.app (K.X n)
  comm' i j _ := (θ.naturality (K.d i j)).symm

variable [HasInjectiveResolutions A] [HasInjectiveResolutions A']

section Def

variable {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
  (θ : F ⟶ E ⋙ G) {X X' : A} (I : InjectiveResolution X) (h : I.IsExactUnder E) {Y Y' : A'}
  (a : E.obj X ⟶ Y)

/-- The comparison map `Rᵖ F (X) ⟶ Rᵖ G (Y)` given by `θ : F ⟶ E ⋙ G` and `a : E X ⟶ Y`. -/
def derivedComparison (p : ℕ) : (F.rightDerived p).obj X ⟶ (G.rightDerived p).obj Y :=
  (I.isoRightDerivedObj' F p).hom ≫ HomologicalComplex.homologyMap (natTransMap θ I.cocomplex) p ≫
    (I.mapOfExact h).toRightDerived G a p

lemma derivedComparison_map (b : Y ⟶ Y') (p : ℕ) :
    derivedComparison θ I h a p ≫ (G.rightDerived p).map b = derivedComparison θ I h (a ≫ b) p := by
  rw [derivedComparison, derivedComparison, assoc, assoc, ExactResolution.toRightDerived_map]

variable {I} in
omit [HasInjectiveResolutions A] in
lemma exists_injectiveResolution_lift (I' : InjectiveResolution X') (u : X ⟶ X') :
    ∃ α : I.cocomplex ⟶ I'.cocomplex, I.aug ≫ α.f 0 = u ≫ I'.aug :=
  ⟨I.toExactResolution.desc I' u, I.toExactResolution.ι_desc I' u⟩

/-- The comparison map, computed with any extension of `a`. -/
lemma derivedComparison_eq_of (J : InjectiveResolution Y)
    (ψ : (E.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ J.cocomplex) (hψ : E.map I.aug ≫ ψ.f 0 = a ≫ J.aug)
    (p : ℕ) :
    derivedComparison θ I h a p = (I.isoRightDerivedObj' F p).hom ≫
      HomologicalComplex.homologyMap (natTransMap θ I.cocomplex ≫ (G.mapHomologicalComplex _).map ψ) p ≫
      (J.isoRightDerivedObj' G p).inv := by
  rw [HomologicalComplex.homologyMap_comp, assoc, derivedComparison]
  congr 2
  exact ExactResolution.toRightDerived_eq (P := I.mapOfExact h) a J ψ hψ p

/-- Naturality in `X`. -/
lemma derivedComparison_naturality (I' : InjectiveResolution X') (h' : I'.IsExactUnder E) (u : X ⟶ X')
    (a' : E.obj X' ⟶ Y) (p : ℕ) :
    (F.rightDerived p).map u ≫ derivedComparison θ I' h' a' p =
      derivedComparison θ I h (E.map u ≫ a') p := by
  obtain ⟨α, hα⟩ := exists_injectiveResolution_lift (I := I) I' u
  have h₁ : (F.rightDerived p).map u ≫ (I'.isoRightDerivedObj' F p).hom =
      (I.isoRightDerivedObj' F p).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map α) p :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality u I I' α hα F p
  have h₂ : (F.mapHomologicalComplex _).map α ≫ natTransMap θ I'.cocomplex =
      natTransMap θ I.cocomplex ≫ (G.mapHomologicalComplex _).map ((E.mapHomologicalComplex _).map α) := by
    ext n
    exact θ.naturality (α.f n)
  have h₃ := ExactResolution.homologyMap_toRightDerived (G := G) (P := I.mapOfExact h)
    (P' := I'.mapOfExact h') (E.map u) ((E.mapHomologicalComplex _).map α) (by
      change E.map I.aug ≫ E.map (α.f 0) = E.map u ≫ E.map I'.aug
      rw [← E.map_comp, hα, E.map_comp]) a' p
  rw [derivedComparison, reassoc_of% h₁, derivedComparison, ← h₃]
  congr 1
  refine (assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (assoc _ _ _)
  congr 1
  refine (HomologicalComplex.homologyMap_comp _ _ p).symm.trans ?_
  refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ p)
  rw [h₂]

lemma derivedComparison_square (I' : InjectiveResolution X') (h' : I'.IsExactUnder E) (u : X ⟶ X') (p : ℕ) :
    (F.rightDerived p).map u ≫ derivedComparison θ I' h' (𝟙 _) p =
      derivedComparison θ I h (𝟙 _) p ≫ (G.rightDerived p).map (E.map u) := by
  rw [derivedComparison_naturality θ I h I' h' u, comp_id, derivedComparison_map, id_comp]

/-- The comparison map does not depend on the resolution. -/
lemma derivedComparison_eq (I' : InjectiveResolution X) (h' : I'.IsExactUnder E) (p : ℕ) :
    derivedComparison θ I h a p = derivedComparison θ I' h' a p := by
  have := derivedComparison_naturality θ I h I' h' (𝟙 X) a p
  rw [CategoryTheory.Functor.map_id, id_comp, CategoryTheory.Functor.map_id, id_comp] at this
  exact this.symm

end Def

section Whisker

variable {F : A ⥤ B} {E E' : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [E'.Additive] [G.Additive]
  {X : A} (I : InjectiveResolution X) (h : I.IsExactUnder E) (h' : I.IsExactUnder E') {Y : A'}

/-- Change of the functor `E`. -/
lemma derivedComparison_whisker (θ : F ⟶ E ⋙ G) (α : E ⟶ E') (a : E'.obj X ⟶ Y) (p : ℕ) :
    derivedComparison (θ ≫ Functor.whiskerRight α G) I h' a p =
      derivedComparison θ I h (α.app X ≫ a) p := by
  let J := injectiveResolution Y
  let ψ := (I.mapOfExact h').desc J a
  have hψ : E'.map I.aug ≫ ψ.f 0 = a ≫ J.aug := (I.mapOfExact h').ι_desc J a
  let αI : (E.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ (E'.mapHomologicalComplex (.up ℕ)).obj I.cocomplex :=
    (NatTrans.mapHomologicalComplex α (.up ℕ)).app I.cocomplex
  have hψ' : E.map I.aug ≫ (αI ≫ ψ).f 0 = (α.app X ≫ a) ≫ J.aug := by
    change E.map I.aug ≫ α.app _ ≫ ψ.f 0 = _
    have : E.map I.aug ≫ α.app _ = α.app X ≫ E'.map I.aug := α.naturality I.aug
    rw [reassoc_of% this, assoc]
    exact congrArg (α.app X ≫ ·) hψ
  rw [derivedComparison_eq_of _ I h' a J ψ hψ, derivedComparison_eq_of _ I h _ J (αI ≫ ψ) hψ']
  congr 3
  ext n
  change (θ.app _ ≫ G.map (α.app _)) ≫ G.map (ψ.f n) = θ.app _ ≫ G.map (α.app _ ≫ ψ.f n)
  rw [G.map_comp, assoc]

/-- Change of the functor `F`. -/
lemma rightDerived_comp_derivedComparison {F' : A ⥤ B} [F'.Additive] (β : F' ⟶ F) (θ : F ⟶ E ⋙ G)
    (a : E.obj X ⟶ Y) (p : ℕ) :
    (NatTrans.rightDerived β p).app X ≫ derivedComparison θ I h a p =
      derivedComparison (β ≫ θ) I h a p := by
  have h₁ : (NatTrans.rightDerived β p).app X = (I.isoRightDerivedObj' F' p).hom ≫
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex β _).app I.cocomplex) p ≫
      (I.isoRightDerivedObj' F p).inv := InjectiveResolution.rightDerived_app_eq β I p
  rw [h₁, derivedComparison, derivedComparison, assoc, assoc, Iso.inv_hom_id_assoc, ← assoc (HomologicalComplex.homologyMap _ _),
    ← HomologicalComplex.homologyMap_comp]
  rfl

/-- Change of the functor `G`. -/
lemma derivedComparison_rightDerived {G' : A' ⥤ B} [G'.Additive] (θ : F ⟶ E ⋙ G) (δ : G ⟶ G')
    (a : E.obj X ⟶ Y) (p : ℕ) :
    derivedComparison θ I h a p ≫ (NatTrans.rightDerived δ p).app Y =
      derivedComparison (θ ≫ Functor.whiskerLeft E δ) I h a p := by
  let J := injectiveResolution Y
  let ψ := (I.mapOfExact h).desc J a
  have hψ : E.map I.aug ≫ ψ.f 0 = a ≫ J.aug := (I.mapOfExact h).ι_desc J a
  have h₁ : (NatTrans.rightDerived δ p).app Y = (J.isoRightDerivedObj' G p).hom ≫
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex δ _).app J.cocomplex) p ≫
      (J.isoRightDerivedObj' G' p).inv := InjectiveResolution.rightDerived_app_eq δ J p
  rw [derivedComparison_eq_of θ I h a J ψ hψ, derivedComparison_eq_of _ I h a J ψ hψ, h₁, assoc, assoc,
    Iso.inv_hom_id_assoc, ← assoc (HomologicalComplex.homologyMap _ _), ← HomologicalComplex.homologyMap_comp]
  congr 3
  ext n
  change (θ.app _ ≫ G.map (ψ.f n)) ≫ δ.app _ = (θ.app _ ≫ δ.app _) ≫ G'.map (ψ.f n)
  have := δ.naturality (ψ.f n)
  rw [assoc, assoc, this]
  rfl

end Whisker

section Comp

variable {A'' : Type*} [Category* A''] [Abelian A''] [HasInjectiveResolutions A'']
  {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} {E' : A' ⥤ A''} {G' : A'' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
  [E'.Additive] [G'.Additive] (θ : F ⟶ E ⋙ G) (θ' : G ⟶ E' ⋙ G') {X : A} (I : InjectiveResolution X)
  (h : I.IsExactUnder E) {Y : A'} (a : E.obj X ⟶ Y) (J : InjectiveResolution Y) (h' : J.IsExactUnder E') {Z : A''}
  (b : E'.obj Y ⟶ Z) (hc : I.IsExactUnder (E ⋙ E'))

/-- Composition of two comparison maps. -/
lemma derivedComparison_comp (p : ℕ) :
    derivedComparison θ I h a p ≫ derivedComparison θ' J h' b p =
      derivedComparison (θ ≫ Functor.whiskerLeft E θ' ≫ (Functor.associator E E' G').inv :
        F ⟶ (E ⋙ E') ⋙ G') I hc (E'.map a ≫ b) p := by
  let K := injectiveResolution Z
  let ψ := (I.mapOfExact h).desc J a
  have hψ : E.map I.aug ≫ ψ.f 0 = a ≫ J.aug := (I.mapOfExact h).ι_desc J a
  let χ := (J.mapOfExact h').desc K b
  have hχ : E'.map J.aug ≫ χ.f 0 = b ≫ K.aug := (J.mapOfExact h').ι_desc K b
  let κ : ((E ⋙ E').mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ K.cocomplex :=
    (E'.mapHomologicalComplex (.up ℕ)).map ψ ≫ χ
  have hκ : (E ⋙ E').map I.aug ≫ κ.f 0 = (E'.map a ≫ b) ≫ K.aug := by
    change E'.map (E.map I.aug) ≫ E'.map (ψ.f 0) ≫ χ.f 0 = _
    rw [← assoc, ← E'.map_comp, hψ, E'.map_comp, assoc, hχ, assoc]
  rw [derivedComparison_eq_of θ I h a J ψ hψ, derivedComparison_eq_of θ' J h' b K χ hχ,
    derivedComparison_eq_of _ I hc _ K κ hκ, assoc, assoc, Iso.inv_hom_id_assoc,
    ← assoc (HomologicalComplex.homologyMap _ _), ← HomologicalComplex.homologyMap_comp]
  congr 3
  ext n
  change (θ.app _ ≫ G.map (ψ.f n)) ≫ θ'.app _ ≫ G'.map (χ.f n) =
    (θ.app _ ≫ θ'.app _ ≫ 𝟙 _) ≫ G'.map (E'.map (ψ.f n) ≫ χ.f n)
  have := θ'.naturality (ψ.f n)
  rw [assoc, reassoc_of% this, comp_id, G'.map_comp, assoc]
  rfl

variable {E₀ : A ⥤ A''} [E₀.Additive] (θ₀ : F ⟶ E₀ ⋙ G') (α : E₀ ⟶ E ⋙ E') (h₀ : I.IsExactUnder E₀)

/-- Composition of two comparison maps, if the composite natural transformation factors through `E₀` and if `E₀` maps
`I` to a resolution. -/
lemma derivedComparison_comp_of_factor
    (hθ : ∀ M : A, θ₀.app M ≫ G'.map (α.app M) = θ.app M ≫ θ'.app (E.obj M)) (p : ℕ) :
    derivedComparison θ I h a p ≫ derivedComparison θ' J h' b p =
      derivedComparison θ₀ I h₀ (α.app X ≫ E'.map a ≫ b) p := by
  let K := injectiveResolution Z
  let ψ := (I.mapOfExact h).desc J a
  have hψ : E.map I.aug ≫ ψ.f 0 = a ≫ J.aug := (I.mapOfExact h).ι_desc J a
  let χ := (J.mapOfExact h').desc K b
  have hχ : E'.map J.aug ≫ χ.f 0 = b ≫ K.aug := (J.mapOfExact h').ι_desc K b
  let αI : (E₀.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶
      (E'.mapHomologicalComplex (.up ℕ)).obj ((E.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) :=
    (NatTrans.mapHomologicalComplex α (.up ℕ)).app I.cocomplex
  let κ : (E₀.mapHomologicalComplex (.up ℕ)).obj I.cocomplex ⟶ K.cocomplex :=
    αI ≫ (E'.mapHomologicalComplex (.up ℕ)).map ψ ≫ χ
  have hκ : E₀.map I.aug ≫ κ.f 0 = (α.app X ≫ E'.map a ≫ b) ≫ K.aug := by
    change E₀.map I.aug ≫ α.app _ ≫ E'.map (ψ.f 0) ≫ χ.f 0 = _
    have hα : E₀.map I.aug ≫ α.app _ = α.app X ≫ E'.map (E.map I.aug) := α.naturality I.aug
    rw [reassoc_of% hα, ← assoc (E'.map (E.map I.aug)), ← E'.map_comp, hψ, E'.map_comp, assoc, hχ, assoc, assoc]
  rw [derivedComparison_eq_of θ I h a J ψ hψ, derivedComparison_eq_of θ' J h' b K χ hχ,
    derivedComparison_eq_of _ I h₀ _ K κ hκ, assoc, assoc, Iso.inv_hom_id_assoc,
    ← assoc (HomologicalComplex.homologyMap _ _), ← HomologicalComplex.homologyMap_comp]
  congr 3
  ext n
  change (θ.app _ ≫ G.map (ψ.f n)) ≫ θ'.app _ ≫ G'.map (χ.f n) =
    θ₀.app _ ≫ G'.map (α.app _ ≫ E'.map (ψ.f n) ≫ χ.f n)
  have := θ'.naturality (ψ.f n)
  rw [assoc, reassoc_of% this, G'.map_comp, reassoc_of% (hθ (I.cocomplex.X n)), G'.map_comp]
  rfl

end Comp

omit [HasInjectiveResolutions A'] in
/-- The derived functors of isomorphic functors are isomorphic. -/
lemma isIso_rightDerived_app {F F' : A ⥤ B} [F.Additive] [F'.Additive] (β : F ⟶ F') [IsIso β] (p : ℕ) (X : A) :
    IsIso ((NatTrans.rightDerived β p).app X) := by
  have h₁ : NatTrans.rightDerived β p ≫ NatTrans.rightDerived (inv β) p = 𝟙 _ := by
    rw [← NatTrans.rightDerived_comp, IsIso.hom_inv_id, NatTrans.rightDerived_id]
  have h₂ : NatTrans.rightDerived (inv β) p ≫ NatTrans.rightDerived β p = 𝟙 _ := by
    rw [← NatTrans.rightDerived_comp, IsIso.inv_hom_id, NatTrans.rightDerived_id]
  exact ⟨(NatTrans.rightDerived (inv β) p).app X, congrArg (fun t ↦ NatTrans.app t X) h₁,
    congrArg (fun t ↦ NatTrans.app t X) h₂⟩

section Delta

variable {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
  (θ : F ⟶ E ⋙ G) {S : ShortComplex A} (H : Horseshoe S) (h₁ : H.J₁.IsExactUnder E)
  (h₂ : H.J₂.IsExactUnder E) (h₃ : H.J₃.IsExactUnder E) [Epi (E.map S.g)] (H' : Horseshoe (S.map E))

include h₂ in
/-- The comparison maps commute with the connecting maps. -/
theorem derivedComparison_delta (n : ℕ) :
    derivedComparison θ H.J₃ h₃ (𝟙 _) n ≫ H'.delta G n =
      H.delta F n ≫ derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1) := by
  let f' := (E.mapHomologicalComplex (.up ℕ)).map H.f
  let g' := (E.mapHomologicalComplex (.up ℕ)).map H.g
  have w' : f' ≫ g' = 0 := by rw [← Functor.map_comp, H.w, Functor.map_zero]
  have hE : (ShortComplex.mk f' g' w').ShortExact := H.shortExact_mapSequence E
  have hG : (ShortComplex.mk ((G.mapHomologicalComplex (.up ℕ)).map f')
      ((G.mapHomologicalComplex (.up ℕ)).map g')
      (by rw [← Functor.map_comp, w', Functor.map_zero])).ShortExact := H.shortExact_mapSequence (E ⋙ G)
  have hepi : Epi (S.map E).g := inferInstanceAs (Epi (E.map S.g))
  have key := ExactResolution.toRightDerived_delta (S := S.map E) (H.J₁.mapOfExact h₁) (H.J₂.mapOfExact h₂)
    (H.J₃.mapOfExact h₃) f' g' w' hE
    (by
      change E.map H.J₁.aug ≫ E.map (H.f.f 0) = E.map S.f ≫ E.map H.J₂.aug
      rw [← E.map_comp, ← E.map_comp]
      exact congrArg E.map H.comm₁)
    (by
      change E.map H.J₂.aug ≫ E.map (H.g.f 0) = E.map S.g ≫ E.map H.J₃.aug
      rw [← E.map_comp, ← E.map_comp]
      exact congrArg E.map H.comm₂) G H' hG n
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (S₁ := H.mapSequence F) (S₂ := ShortComplex.mk ((G.mapHomologicalComplex (.up ℕ)).map f')
      ((G.mapHomologicalComplex (.up ℕ)).map g') (by rw [← Functor.map_comp, w', Functor.map_zero]))
    { τ₁ := natTransMap θ H.J₁.cocomplex
      τ₂ := natTransMap θ H.J₂.cocomplex
      τ₃ := natTransMap θ H.J₃.cocomplex
      comm₁₂ := by
        ext m
        exact (θ.naturality (H.f.f m)).symm
      comm₂₃ := by
        ext m
        exact (θ.naturality (H.g.f m)).symm }
    (H.shortExact_mapSequence F) hG n (n + 1) (ComplexShape.up_rel_succ n)
  have e₁ : derivedComparison θ H.J₃ h₃ (𝟙 (E.obj S.X₃)) n ≫ H'.delta G n =
      (H.J₃.isoRightDerivedObj' F n).hom ≫ HomologicalComplex.homologyMap (natTransMap θ H.J₃.cocomplex) n ≫
        (H.J₃.mapOfExact h₃).toRightDerived G (𝟙 _) n ≫ H'.delta G n :=
    (assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _))
  have e₂ : H.delta F n ≫ derivedComparison θ H.J₁ h₁ (𝟙 (E.obj S.X₁)) (n + 1) =
      (H.J₃.isoRightDerivedObj' F n).hom ≫ (H.shortExact_mapSequence F).δ n (n + 1) (ComplexShape.up_rel_succ n) ≫
        HomologicalComplex.homologyMap (natTransMap θ H.J₁.cocomplex) (n + 1) ≫
        (H.J₁.mapOfExact h₁).toRightDerived G (𝟙 _) (n + 1) := by
    rw [derivedComparison, Horseshoe.delta, assoc, assoc, Iso.inv_hom_id_assoc]
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine congrArg ((H.J₃.isoRightDerivedObj' F n).hom ≫ ·) ?_
  refine (congrArg (HomologicalComplex.homologyMap (natTransMap θ H.J₃.cocomplex) n ≫ ·) key).trans ?_
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat.symm).trans (assoc _ _ _))

/-- The comparison maps give a map between the long exact sequences. -/
def derivedComparisonLadder (n : ℕ) :
    ComposableArrows.mk₅ ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g) (H.delta F n)
        ((F.rightDerived (n + 1)).map S.f) ((F.rightDerived (n + 1)).map S.g) ⟶
      ComposableArrows.mk₅ ((G.rightDerived n).map (E.map S.f)) ((G.rightDerived n).map (E.map S.g))
        (H'.delta G n) ((G.rightDerived (n + 1)).map (E.map S.f)) ((G.rightDerived (n + 1)).map (E.map S.g)) :=
  ComposableArrows.homMk₅ (derivedComparison θ H.J₁ h₁ (𝟙 _) n) (derivedComparison θ H.J₂ h₂ (𝟙 _) n)
    (derivedComparison θ H.J₃ h₃ (𝟙 _) n) (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1))
    (derivedComparison θ H.J₂ h₂ (𝟙 _) (n + 1)) (derivedComparison θ H.J₃ h₃ (𝟙 _) (n + 1))
    (derivedComparison_square θ H.J₁ h₁ H.J₂ h₂ S.f n)
    (derivedComparison_square θ H.J₂ h₂ H.J₃ h₃ S.g n)
    (derivedComparison_delta θ H h₁ h₂ h₃ H' n).symm
    (derivedComparison_square θ H.J₁ h₁ H.J₂ h₂ S.f (n + 1))
    (derivedComparison_square θ H.J₂ h₂ H.J₃ h₃ S.g (n + 1))

end Delta

section FourLemma

variable {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
  (θ : F ⟶ E ⋙ G) {S : ShortComplex A} (H : Horseshoe S) (h₁ : H.J₁.IsExactUnder E)
  (h₂ : H.J₂.IsExactUnder E) (h₃ : H.J₃.IsExactUnder E) (hS : (S.map E).ShortExact)
  [EnoughInjectives A']

include h₁ h₂ h₃ hS

lemma epi_derivedComparison_X₂ (n : ℕ) (c₁ : Epi (derivedComparison θ H.J₁ h₁ (𝟙 _) n))
    (c₃ : Epi (derivedComparison θ H.J₃ h₃ (𝟙 _) n))
    (c₁' : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1))) :
    Epi (derivedComparison θ H.J₂ h₂ (𝟙 _) n) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  exact Abelian.epi_of_epi_of_epi_of_mono'' (n := 5) (k := 0) (by omega) (H.exact_composableArrows₅ F n)
    (H'.exact_composableArrows₅ G n) (derivedComparisonLadder θ H h₁ h₂ h₃ H' n) 0 1 2 3 rfl rfl rfl rfl c₁ c₃ c₁'

lemma epi_derivedComparison_X₃ (n : ℕ) (c₂ : Epi (derivedComparison θ H.J₂ h₂ (𝟙 _) n))
    (c₁ : Epi (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1)))
    (c₂' : Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) (n + 1))) :
    Epi (derivedComparison θ H.J₃ h₃ (𝟙 _) n) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  exact Abelian.epi_of_epi_of_epi_of_mono'' (n := 5) (k := 1) (by omega) (H.exact_composableArrows₅ F n)
    (H'.exact_composableArrows₅ G n) (derivedComparisonLadder θ H h₁ h₂ h₃ H' n) 1 2 3 4 rfl rfl rfl rfl c₂ c₁ c₂'

lemma epi_derivedComparison_X₁ (n : ℕ) (c₃ : Epi (derivedComparison θ H.J₃ h₃ (𝟙 _) n))
    (c₂ : Epi (derivedComparison θ H.J₂ h₂ (𝟙 _) (n + 1)))
    (c₃' : Mono (derivedComparison θ H.J₃ h₃ (𝟙 _) (n + 1))) :
    Epi (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1)) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  exact Abelian.epi_of_epi_of_epi_of_mono'' (n := 5) (k := 2) (by omega) (H.exact_composableArrows₅ F n)
    (H'.exact_composableArrows₅ G n) (derivedComparisonLadder θ H h₁ h₂ h₃ H' n) 2 3 4 5 rfl rfl rfl rfl c₃ c₂ c₃'

lemma mono_derivedComparison_X₃ (n : ℕ) (c₁ : Epi (derivedComparison θ H.J₁ h₁ (𝟙 _) n))
    (c₂ : Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) n))
    (c₁' : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1))) :
    Mono (derivedComparison θ H.J₃ h₃ (𝟙 _) n) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  exact Abelian.mono_of_epi_of_mono_of_mono'' (n := 5) (k := 0) (by omega) (H.exact_composableArrows₅ F n)
    (H'.exact_composableArrows₅ G n) (derivedComparisonLadder θ H h₁ h₂ h₃ H' n) 0 1 2 3 rfl rfl rfl rfl c₁ c₂ c₁'

lemma mono_derivedComparison_X₁ (n : ℕ) (c₂ : Epi (derivedComparison θ H.J₂ h₂ (𝟙 _) n))
    (c₃ : Mono (derivedComparison θ H.J₃ h₃ (𝟙 _) n))
    (c₂' : Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) (n + 1))) :
    Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1)) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  exact Abelian.mono_of_epi_of_mono_of_mono'' (n := 5) (k := 1) (by omega) (H.exact_composableArrows₅ F n)
    (H'.exact_composableArrows₅ G n) (derivedComparisonLadder θ H h₁ h₂ h₃ H' n) 1 2 3 4 rfl rfl rfl rfl c₂ c₃ c₂'

lemma mono_derivedComparison_X₂ (n : ℕ) (c₃ : Epi (derivedComparison θ H.J₃ h₃ (𝟙 _) n))
    (c₁ : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) (n + 1)))
    (c₃' : Mono (derivedComparison θ H.J₃ h₃ (𝟙 _) (n + 1))) :
    Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) (n + 1)) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  exact Abelian.mono_of_epi_of_mono_of_mono'' (n := 5) (k := 2) (by omega) (H.exact_composableArrows₅ F n)
    (H'.exact_composableArrows₅ G n) (derivedComparisonLadder θ H h₁ h₂ h₃ H' n) 2 3 4 5 rfl rfl rfl rfl c₃ c₁ c₃'

omit h₃ hS [EnoughInjectives A'] in
lemma mono_derivedComparison_X₁_zero (c₂ : Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) 0)) :
    Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) 0) := by
  have := H.mono_rightDerived_zero_map_f F
  have h := derivedComparison_square θ H.J₁ h₁ H.J₂ h₂ S.f 0
  have : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) 0 ≫ (G.rightDerived 0).map (E.map S.f)) := h ▸ inferInstance
  exact mono_of_mono _ ((G.rightDerived 0).map (E.map S.f))

lemma mono_derivedComparison_X₂_zero (c₁ : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) 0))
    (c₃ : Mono (derivedComparison θ H.J₃ h₃ (𝟙 _) 0)) :
    Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) 0) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  have := H'.mono_rightDerived_zero_map_f G
  have e₁ := (H.exact_composableArrows₅ F 0).exact 0
  have e₂ := derivedComparison_square θ H.J₁ h₁ H.J₂ h₂ S.f 0
  have e₃ := derivedComparison_square θ H.J₂ h₂ H.J₃ h₃ S.g 0
  refine Preadditive.mono_of_cancel_zero _ fun {T} t ht ↦ ?_
  have h₀ : t ≫ (F.rightDerived 0).map S.g = 0 := by
    rw [← cancel_mono (derivedComparison θ H.J₃ h₃ (𝟙 _) 0), assoc, e₃, reassoc_of% ht, zero_comp, zero_comp]
  obtain ⟨T', π, hπ, x, hx⟩ := e₁.exact_up_to_refinements t h₀
  have hx' : π ≫ t = x ≫ (F.rightDerived 0).map S.f := hx
  have hx0 : x = 0 := by
    have : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) 0 ≫ (G.rightDerived 0).map (E.map S.f)) :=
      mono_comp' c₁ (H'.mono_rightDerived_zero_map_f G)
    rw [← cancel_mono (derivedComparison θ H.J₁ h₁ (𝟙 _) 0 ≫ (G.rightDerived 0).map (E.map S.f)), ← e₂, ← assoc,
      ← hx', assoc, ht, comp_zero, zero_comp]
  rw [← cancel_epi π, hx', hx0, zero_comp, comp_zero]

lemma epi_derivedComparison_X₁_zero (c₂ : Epi (derivedComparison θ H.J₂ h₂ (𝟙 _) 0))
    (c₃ : Mono (derivedComparison θ H.J₃ h₃ (𝟙 _) 0)) :
    Epi (derivedComparison θ H.J₁ h₁ (𝟙 _) 0) := by
  have : Epi (E.map S.g) := hS.epi_g
  let H' := horseshoe hS
  have hm : Mono ((G.rightDerived 0).map (E.map S.f)) := H'.mono_rightDerived_zero_map_f G
  have e₁ := (H.exact_composableArrows₅ F 0).exact 0
  have e₂ := derivedComparison_square θ H.J₁ h₁ H.J₂ h₂ S.f 0
  have e₃ := derivedComparison_square θ H.J₂ h₂ H.J₃ h₃ S.g 0
  have hc₂ := c₂
  rw [epi_iff_surjective_up_to_refinements] at hc₂ ⊢
  intro T y
  obtain ⟨T₁, π₁, hπ₁, x, hx⟩ := hc₂ (y ≫ (G.rightDerived 0).map (E.map S.f))
  have e₄ : (G.rightDerived 0).map (E.map S.f) ≫ (G.rightDerived 0).map (E.map S.g) = 0 :=
    (H'.exact_composableArrows₅ G 0).toIsComplex.zero 0
  have h₀ : x ≫ (F.rightDerived 0).map S.g = 0 := by
    rw [← cancel_mono (derivedComparison θ H.J₃ h₃ (𝟙 _) 0), assoc, e₃, ← reassoc_of% hx, e₄, comp_zero,
      comp_zero, zero_comp]
  obtain ⟨T₂, π₂, hπ₂, z, hz⟩ := e₁.exact_up_to_refinements x h₀
  have hz' : π₂ ≫ x = z ≫ (F.rightDerived 0).map S.f := hz
  refine ⟨T₂, π₂ ≫ π₁, epi_comp _ _, z, ?_⟩
  rw [← cancel_mono ((G.rightDerived 0).map (E.map S.f))]
  refine Eq.trans ?_ (assoc _ _ _).symm
  rw [← e₂, ← reassoc_of% hz', ← hx, assoc, assoc]

lemma isIso_derivedComparison_X₁ (c₂ : ∀ n, IsIso (derivedComparison θ H.J₂ h₂ (𝟙 _) n))
    (c₃ : ∀ n, IsIso (derivedComparison θ H.J₃ h₃ (𝟙 _) n)) (n : ℕ) :
    IsIso (derivedComparison θ H.J₁ h₁ (𝟙 _) n) := by
  cases n with
  | zero =>
    have := mono_derivedComparison_X₁_zero θ H h₁ h₂ inferInstance
    have := epi_derivedComparison_X₁_zero θ H h₁ h₂ h₃ hS inferInstance inferInstance
    exact isIso_of_mono_of_epi _
  | succ n =>
    have := mono_derivedComparison_X₁ θ H h₁ h₂ h₃ hS n inferInstance inferInstance inferInstance
    have := epi_derivedComparison_X₁ θ H h₁ h₂ h₃ hS n inferInstance inferInstance inferInstance
    exact isIso_of_mono_of_epi _

lemma isIso_derivedComparison_X₂ (c₁ : ∀ n, IsIso (derivedComparison θ H.J₁ h₁ (𝟙 _) n))
    (c₃ : ∀ n, IsIso (derivedComparison θ H.J₃ h₃ (𝟙 _) n)) (n : ℕ) :
    IsIso (derivedComparison θ H.J₂ h₂ (𝟙 _) n) := by
  have := epi_derivedComparison_X₂ θ H h₁ h₂ h₃ hS n inferInstance inferInstance inferInstance
  have : Mono (derivedComparison θ H.J₂ h₂ (𝟙 _) n) := by
    cases n with
    | zero => exact mono_derivedComparison_X₂_zero θ H h₁ h₂ h₃ hS inferInstance inferInstance
    | succ n => exact mono_derivedComparison_X₂ θ H h₁ h₂ h₃ hS n inferInstance inferInstance inferInstance
  exact isIso_of_mono_of_epi _

lemma isIso_derivedComparison_X₃ (c₁ : ∀ n, IsIso (derivedComparison θ H.J₁ h₁ (𝟙 _) n))
    (c₂ : ∀ n, IsIso (derivedComparison θ H.J₂ h₂ (𝟙 _) n)) (n : ℕ) :
    IsIso (derivedComparison θ H.J₃ h₃ (𝟙 _) n) := by
  have := epi_derivedComparison_X₃ θ H h₁ h₂ h₃ hS n inferInstance inferInstance inferInstance
  have := mono_derivedComparison_X₃ θ H h₁ h₂ h₃ hS n inferInstance inferInstance inferInstance
  exact isIso_of_mono_of_epi _

end FourLemma

section Iso

variable {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
  (θ : F ⟶ E ⋙ G) [PreservesFiniteLimits E] [PreservesFiniteLimits G]

omit [PreservesFiniteLimits E] in
/-- In degree `0` the comparison map is an isomorphism if `θ` is. -/
lemma isIso_derivedComparison_zero [PreservesFiniteLimits F] {X : A} (I : InjectiveResolution X)
    (h : I.IsExactUnder E) [IsIso (θ.app X)] : IsIso (derivedComparison θ I h (𝟙 _) 0) := by
  let J := injectiveResolution (E.obj X)
  let φ := (I.mapOfExact h).desc J (𝟙 _)
  have hφ : E.map I.aug ≫ φ.f 0 = 𝟙 _ ≫ J.aug := (I.mapOfExact h).ι_desc J (𝟙 _)
  let τ := natTransMap θ I.cocomplex ≫ (G.mapHomologicalComplex _).map φ
  let a : F.obj X ⟶ F.obj (I.cocomplex.X 0) := F.map I.aug
  let b : G.obj (E.obj X) ⟶ G.obj (J.cocomplex.X 0) := G.map J.aug
  have hab : a ≫ τ.f 0 = θ.app X ≫ b := by
    change F.map I.aug ≫ θ.app _ ≫ G.map (φ.f 0) = θ.app X ≫ G.map J.aug
    have h₁ : F.map I.aug ≫ θ.app _ = θ.app X ≫ G.map (E.map I.aug) := θ.naturality _
    rw [reassoc_of% h₁, ← G.map_comp, hφ, id_comp]
  have hma : Mono a := inferInstanceAs (Mono (F.map I.aug))
  have hmb : Mono b := inferInstanceAs (Mono (G.map J.aug))
  have hτ : IsIso (HomologicalComplex.homologyMap τ 0) :=
    isIso_homologyMap_zero τ a b
      (by
        change F.map I.aug ≫ F.map (I.cocomplex.d 0 1) = 0
        rw [← F.map_comp, I.aug_d, F.map_zero])
      (by
        change G.map J.aug ≫ G.map (J.cocomplex.d 0 1) = 0
        rw [← G.map_comp, J.aug_d, G.map_zero])
      (I.exact₀.map_of_mono_of_preservesKernel F (inferInstanceAs (Mono I.aug)) inferInstance)
      (J.exact₀.map_of_mono_of_preservesKernel G (inferInstanceAs (Mono J.aug)) inferInstance) (θ.app X) hab
  rw [derivedComparison_eq_of θ I h (𝟙 _) J φ hφ]
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hτ (Iso.isIso_inv _))

omit [PreservesFiniteLimits E] [PreservesFiniteLimits G] in
/-- In degree `0` the comparison map is given by `θ`. -/
lemma toRightDerivedZero_derivedComparison {X : A} (I : InjectiveResolution X) (h : I.IsExactUnder E) :
    F.toRightDerivedZero.app X ≫ derivedComparison θ I h (𝟙 _) 0 =
      θ.app X ≫ G.toRightDerivedZero.app (E.obj X) := by
  let J := injectiveResolution (E.obj X)
  let φ := (I.mapOfExact h).desc J (𝟙 _)
  have hφ : E.map I.aug ≫ φ.f 0 = 𝟙 _ ≫ J.aug := (I.mapOfExact h).ι_desc J (𝟙 _)
  let τ := natTransMap θ I.cocomplex ≫ (G.mapHomologicalComplex _).map φ
  have h₁ : F.toRightDerivedZero.app X = I.toRightDerivedZero' F ≫
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homologyπ 0 ≫ (I.isoRightDerivedObj' F 0).inv :=
    I.toRightDerivedZero_eq F
  have h₂ : G.toRightDerivedZero.app (E.obj X) = J.toRightDerivedZero' G ≫
      ((G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).homologyπ 0 ≫ (J.isoRightDerivedObj' G 0).inv :=
    J.toRightDerivedZero_eq G
  have h₃ : I.toRightDerivedZero' F ≫ HomologicalComplex.cyclesMap τ 0 = θ.app X ≫ J.toRightDerivedZero' G := by
    rw [← cancel_mono (((G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).iCycles 0), assoc, assoc,
      HomologicalComplex.cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles]
    change F.map I.aug ≫ θ.app _ ≫ G.map (φ.f 0) = θ.app X ≫ G.map J.aug
    have h₁ : F.map I.aug ≫ θ.app _ = θ.app X ≫ G.map (E.map I.aug) := θ.naturality _
    rw [reassoc_of% h₁, ← G.map_comp, hφ, id_comp]
  rw [derivedComparison_eq_of θ I h (𝟙 _) J φ hφ, h₁, h₂, assoc, assoc, Iso.inv_hom_id_assoc,
    HomologicalComplex.homologyπ_naturality_assoc, reassoc_of% h₃]

omit [PreservesFiniteLimits E] in
/-- In degree `0` the comparison map is an isomorphism if and only if `θ` is. -/
lemma isIso_derivedComparison_zero_iff [PreservesFiniteLimits F] [EnoughInjectives A] [EnoughInjectives A'] {X : A}
    (I : InjectiveResolution X) (h : I.IsExactUnder E) :
    IsIso (derivedComparison θ I h (𝟙 _) 0) ↔ IsIso (θ.app X) := by
  have e := toRightDerivedZero_derivedComparison θ I h
  constructor
  · intro _
    have : IsIso (θ.app X ≫ G.toRightDerivedZero.app (E.obj X)) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (G.toRightDerivedZero.app (E.obj X))
  · intro _
    have : IsIso (F.toRightDerivedZero.app X ≫ derivedComparison θ I h (𝟙 _) 0) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_left (F.toRightDerivedZero.app X) _

/-- The comparison map `Rᵖ F (X) ⟶ Rᵖ G (E X)` is an isomorphism if `θ` is an isomorphism and if `E` maps injective
objects to `G`-acyclic objects. -/
theorem isIso_derivedComparison [PreservesFiniteLimits F] [EnoughInjectives A] [EnoughInjectives A'] [IsIso θ]
    (hG : ∀ (J : A) [Injective J] (q : ℕ), IsZero ((G.rightDerived (q + 1)).obj (E.obj J))) (p : ℕ) :
    ∀ {X : A} (I : InjectiveResolution X) (h : I.IsExactUnder E),
      IsIso (derivedComparison θ I h (𝟙 _) p) := by
  induction p with
  | zero => exact fun I h ↦ isIso_derivedComparison_zero θ I h
  | succ p ih =>
    intro X I h
    let S : ShortComplex A := ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        mono_f := inferInstanceAs (Mono (Injective.ι X))
        epi_g := inferInstanceAs (Epi (cokernel.π _)) }
    have hinj : Injective S.X₂ := inferInstanceAs (Injective (Injective.under X))
    let H := horseshoe hS
    have hz₁ (q : ℕ) : IsZero ((E.rightDerived (q + 1)).obj S.X₁) := h.isZero_rightDerived q
    have hz₂ (q : ℕ) : IsZero ((E.rightDerived (q + 1)).obj S.X₂) :=
      E.isZero_rightDerived_obj_injective_succ q S.X₂
    have h₁ := H.J₁.isExactUnder_of_isZero E hz₁
    have h₂ := H.J₂.isExactUnder_of_isZero E hz₂
    have h₃ := H.J₃.isExactUnder_of_isZero E
      fun q ↦ H.isZero_rightDerived_X₃ E (q + 1) (hz₂ q) (hz₁ (q + 1))
    have hSE : (S.map E).ShortExact := by
      have hep : Epi ((E.rightDerived 0).map S.g) :=
        (ShortComplex.exact_iff_epi _ ((hz₁ 0).eq_of_tgt (H.delta E 0) 0)).mp ((H.exact_composableArrows₅ E 0).exact 1)
      have hnat := E.rightDerivedZeroIsoSelf.hom.naturality S.g
      have hep' : Epi (E.map S.g) := by
        have : Epi (E.rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ E.map S.g) :=
          (show _ = _ from hnat) ▸ epi_comp' hep inferInstance
        exact epi_of_epi (E.rightDerivedZeroIsoSelf.hom.app S.X₂) (E.map S.g)
      have hm : Mono S.f := hS.mono_f
      exact { exact := hS.exact.map_of_mono_of_preservesKernel E hS.mono_f inferInstance
              mono_f := inferInstanceAs (Mono (E.map S.f))
              epi_g := hep' }
    have hF : IsZero ((F.rightDerived (p + 1)).obj S.X₂) := F.isZero_rightDerived_obj_injective_succ p S.X₂
    have hG₂ : IsZero ((G.rightDerived (p + 1)).obj (E.obj S.X₂)) := hG S.X₂ p
    have c₂ : IsIso (derivedComparison θ H.J₂ h₂ (𝟙 _) (p + 1)) := hF.isIso hG₂ _
    have c₂' : IsIso (derivedComparison θ H.J₂ h₂ (𝟙 _) p) := ih _ _
    have c₃ : IsIso (derivedComparison θ H.J₃ h₃ (𝟙 _) p) := ih _ _
    have c₁ : Mono (derivedComparison θ H.J₁ h₁ (𝟙 _) (p + 1)) :=
      mono_derivedComparison_X₁ θ H h₁ h₂ h₃ hSE p inferInstance inferInstance inferInstance
    have c₁' : Epi (derivedComparison θ H.J₁ h₁ (𝟙 _) (p + 1)) := by
      have : Epi (E.map S.g) := hSE.epi_g
      have hδ : Epi ((horseshoe hSE).delta G p) := (horseshoe hSE).epi_delta G p hG₂
      have hep : Epi (H.delta F p ≫ derivedComparison θ H.J₁ h₁ (𝟙 _) (p + 1)) := by
        rw [← derivedComparison_delta θ H h₁ h₂ h₃ (horseshoe hSE) p]
        exact epi_comp' inferInstance hδ
      exact epi_of_epi (H.delta F p) _
    rw [derivedComparison_eq θ I h (𝟙 _) H.J₁ h₁]
    exact isIso_of_mono_of_epi _

end Iso

section Post

variable {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B} [F.Additive] [E.Additive] [G.Additive]
  (K K' : B ⥤ B') [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K] [K'.Additive]
  [PreservesFiniteLimits K'] [PreservesFiniteColimits K']

/-- For `K` exact, `K (Hᵖ(L)) ≅ Hᵖ(K L)`. -/
def mapHomologyIsoOfExact (L : CochainComplex B ℕ) (p : ℕ) :
    K.obj (L.homology p) ≅ ((K.mapHomologicalComplex (.up ℕ)).obj L).homology p :=
  ((L.sc p).mapHomologyIso K).symm

variable {K K'} in
lemma mapHomologyIsoOfExact_natTrans (β : K ⟶ K') (L : CochainComplex B ℕ) (p : ℕ) :
    β.app (L.homology p) ≫ (mapHomologyIsoOfExact K' L p).hom =
      (mapHomologyIsoOfExact K L p).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex β (.up ℕ)).app L) p := by
  have h := NatTrans.app_homology β (L.sc p)
  exact (Iso.comp_inv_eq ((L.sc p).mapHomologyIso K')).mpr (h.trans (assoc _ _ _).symm)

lemma mapHomologyIsoOfExact_homologyMap {L L' : CochainComplex B ℕ} (f : L ⟶ L') (p : ℕ) :
    K.map (HomologicalComplex.homologyMap f p) ≫ (mapHomologyIsoOfExact K L' p).hom =
      (mapHomologyIsoOfExact K L p).hom ≫
        HomologicalComplex.homologyMap ((K.mapHomologicalComplex (.up ℕ)).map f) p :=
  ShortComplex.mapHomologyIso_inv_naturality ((HomologicalComplex.shortComplexFunctor B (.up ℕ) p).map f) K

/-- `K (Rᵖ F (X)) ≅ Rᵖ (F ⋙ K) (X)` for `K` exact, computed with an injective resolution. -/
def rightDerivedPostIso {X : A} (I : InjectiveResolution X) (p : ℕ) :
    K.obj ((F.rightDerived p).obj X) ≅ ((F ⋙ K).rightDerived p).obj X :=
  K.mapIso (I.isoRightDerivedObj' F p) ≪≫ mapHomologyIsoOfExact K _ p ≪≫ (I.isoRightDerivedObj' (F ⋙ K) p).symm

/-- The isomorphism is natural in the exact functor. -/
lemma rightDerivedPostIso_natTrans {X : A} (I : InjectiveResolution X) (β : K ⟶ K') (p : ℕ) :
    β.app ((F.rightDerived p).obj X) ≫ (rightDerivedPostIso (F := F) K' I p).hom =
      (rightDerivedPostIso (F := F) K I p).hom ≫
        (NatTrans.rightDerived (Functor.whiskerLeft F β) p).app X := by
  have h₁ : (NatTrans.rightDerived (Functor.whiskerLeft F β) p).app X = (I.isoRightDerivedObj' (F ⋙ K) p).hom ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (Functor.whiskerLeft F β) _).app I.cocomplex) p ≫
      (I.isoRightDerivedObj' (F ⋙ K') p).inv := InjectiveResolution.rightDerived_app_eq _ I p
  have h₂ := β.naturality (I.isoRightDerivedObj' F p).hom
  have h₃ := mapHomologyIsoOfExact_natTrans β ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) p
  simp only [rightDerivedPostIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc, h₁, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h₂]
  exact congrArg (K.map (I.isoRightDerivedObj' F p).hom ≫ ·)
    (by rw [reassoc_of% h₃]; rfl)

/-- If `β : K ⟶ K'` is an isomorphism at `Rᵖ F (X)`, then `Rᵖ (F ⋙ K) (X) ⟶ Rᵖ (F ⋙ K') (X)` is an isomorphism. -/
lemma isIso_rightDerived_whiskerLeft_app {X : A} (β : K ⟶ K') (p : ℕ)
    [EnoughInjectives A] [IsIso (β.app ((F.rightDerived p).obj X))] :
    IsIso ((NatTrans.rightDerived (Functor.whiskerLeft F β) p).app X) := by
  have h := rightDerivedPostIso_natTrans (F := F) K K' (injectiveResolution X) β p
  have : IsIso ((rightDerivedPostIso (F := F) K (injectiveResolution X) p).hom ≫
      (NatTrans.rightDerived (Functor.whiskerLeft F β) p).app X) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (rightDerivedPostIso (F := F) K (injectiveResolution X) p).hom _

variable (θ : F ⟶ E ⋙ G) {X : A} (I : InjectiveResolution X) (h : I.IsExactUnder E) {Y : A'} (a : E.obj X ⟶ Y)

/-- The comparison map of `F ⋙ K ⟶ E ⋙ G ⋙ K` is the image under `K` of the comparison map of `F ⟶ E ⋙ G`. -/
lemma rightDerivedPostIso_derivedComparison (J : InjectiveResolution Y) (p : ℕ) :
    (rightDerivedPostIso (F := F) K I p).hom ≫
        derivedComparison (Functor.whiskerRight θ K ≫ (Functor.associator E G K).hom : F ⋙ K ⟶ E ⋙ G ⋙ K) I h a p =
      K.map (derivedComparison θ I h a p) ≫ (rightDerivedPostIso (F := G) K J p).hom := by
  let ψ := (I.mapOfExact h).desc J a
  have hψ : E.map I.aug ≫ ψ.f 0 = a ≫ J.aug := (I.mapOfExact h).ι_desc J a
  rw [derivedComparison_eq_of _ I h a J ψ hψ, derivedComparison_eq_of _ I h a J ψ hψ]
  simp only [rightDerivedPostIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc, Functor.map_comp,
    Iso.inv_hom_id_assoc]
  refine congrArg (K.map (I.isoRightDerivedObj' F p).hom ≫ ·) ?_
  have h₁ := mapHomologyIsoOfExact_homologyMap K
    (natTransMap θ I.cocomplex ≫ (G.mapHomologicalComplex _).map ψ) p
  have h₂ : K.map (J.isoRightDerivedObj' G p).inv ≫ K.map (J.isoRightDerivedObj' G p).hom = 𝟙 _ := by
    rw [← K.map_comp, Iso.inv_hom_id, K.map_id]
  rw [reassoc_of% h₂, reassoc_of% h₁]
  congr 3
  ext n
  change (K.map (θ.app _) ≫ 𝟙 _) ≫ K.map (G.map (ψ.f n)) = K.map (θ.app _ ≫ G.map (ψ.f n))
  rw [comp_id, K.map_comp]

/-- The comparison map of `F ⋙ K ⟶ E ⋙ G ⋙ K` is an isomorphism if and only if the image under `K` of the comparison
map of `F ⟶ E ⋙ G` is. -/
lemma isIso_derivedComparison_whiskerRight_iff (J : InjectiveResolution Y) (p : ℕ) :
    IsIso (derivedComparison (Functor.whiskerRight θ K ≫ (Functor.associator E G K).hom : F ⋙ K ⟶ E ⋙ G ⋙ K)
      I h a p) ↔ IsIso (K.map (derivedComparison θ I h a p)) := by
  have e := rightDerivedPostIso_derivedComparison K θ I h a J p
  constructor
  · intro _
    have : IsIso (K.map (derivedComparison θ I h a p) ≫ (rightDerivedPostIso (F := G) K J p).hom) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (rightDerivedPostIso (F := G) K J p).hom
  · intro _
    have : IsIso ((rightDerivedPostIso (F := F) K I p).hom ≫ derivedComparison
        (Functor.whiskerRight θ K ≫ (Functor.associator E G K).hom : F ⋙ K ⟶ E ⋙ G ⋙ K) I h a p) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_left (rightDerivedPostIso (F := F) K I p).hom _

end Post

section BaseChange

variable {F : A ⥤ B} {E : A ⥤ A'} {G : A' ⥤ B'} {D : B ⥤ B'} [F.Additive] [E.Additive] [G.Additive]
  [D.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [PreservesFiniteLimits D]
  [PreservesFiniteColimits D] (θ : F ⋙ D ⟶ E ⋙ G) {X : A}

/-- The map `θ_p` of `derivedBaseChange` is an isomorphism if and only if the comparison map of
`F ⋙ D ⟶ E ⋙ G` is. -/
lemma isIso_derivedBaseChange_iff (I : InjectiveResolution X) (h : I.IsExactUnder E) (p : ℕ) :
    IsIso (derivedBaseChange E θ X p) ↔ IsIso (derivedComparison θ I h (𝟙 _) p) := by
  let I₀ := injectiveResolution X
  have e : (rightDerivedPostIso (F := F) D I₀ p).hom ≫ derivedComparison θ I h (𝟙 _) p =
      derivedBaseChange E θ X p := by
    rw [derivedComparison_eq θ I h (𝟙 _) I₀ (I₀.isExactUnder E)]
    simp only [rightDerivedPostIso, derivedComparison, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc,
      Iso.inv_hom_id_assoc, derivedBaseChange, derivedBaseChangeOf, mapRightDerivedIso, baseChangeComplexMap,
      HomologicalComplex.homologyMap_comp]
    refine (assoc _ _ _).symm.trans ?_
    exact congrArg (_ ≫ ·) (assoc _ _ _).symm
  constructor
  · intro _
    have : IsIso ((rightDerivedPostIso (F := F) D I₀ p).hom ≫ derivedComparison θ I h (𝟙 _) p) := e ▸ inferInstance
    exact IsIso.of_isIso_comp_left (rightDerivedPostIso (F := F) D I₀ p).hom _
  · intro _
    rw [← e]
    infer_instance

end BaseChange

end CategoryTheory
