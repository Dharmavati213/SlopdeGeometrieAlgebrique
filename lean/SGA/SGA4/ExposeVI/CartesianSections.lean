/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVI.BaseChangeCartesian
import SGA.SGA1.ExposeVI.CartesianFunctors
import SGA.SGA1.ExposeVI.InternalHom

/-!
# SGA 4 VI 6.9: cartesian sections

Let `F` be a category over `E`. The cartesian `E`-functors `E × C ⥤ F` are the same as the functors from `C` to the category of
cartesian sections of `F`.
-/

universe v u v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Functor SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {E : Type u} [Category.{v} E] {C : Type u₃} [Category.{v₃} C]

/-- The category `E × C` over `E`. -/
abbrev baseTimes (E : Type u) [Category.{v} E] (C : Type u₃) [Category.{v₃} C] :=
  prodRight (BasedCategory.ofFunctor (𝟭 E)) C

/-- An arrow of `E × C` over `f` has first part `f`. -/
theorem fst_eq_of_isHomLift {X Y : E × C} {f : X.1 ⟶ Y.1} {φ : X ⟶ Y} (h : IsHomLift (baseTimes E C).p f φ) : φ.1 = f :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ (baseTimes E C).p X Y f φ h).symm

/-- An arrow of `E × C` is over its first part. -/
theorem isHomLift_fst {X Y : E × C} (φ : X ⟶ Y) : IsHomLift (baseTimes E C).p φ.1 φ :=
  IsHomLift.map (baseTimes E C).p φ

/-- An arrow of `E × C` is cartesian over `E` if its second part is an isomorphism. -/
theorem isCartesian_baseTimes {X Y : E × C} (φ : X ⟶ Y) [IsIso φ.2] : IsCartesian (baseTimes E C).p φ.1 φ := by
  refine @IsCartesian.mk _ _ _ _ (baseTimes E C).p X.1 Y.1 X Y φ.1 φ (isHomLift_fst φ) ?_
  rintro ⟨Z1, Z2⟩ ψ hψ
  have hZ : Z1 = X.1 := @IsHomLift.domain_eq _ _ _ _ (baseTimes E C).p _ _ _ _ φ.1 ψ hψ
  subst hZ
  have h1 : ψ.1 = φ.1 := fst_eq_of_isHomLift (X := (X.1, Z2)) (Y := Y) hψ
  refine ⟨(𝟙 X.1, ψ.2 ≫ inv φ.2), ⟨?_, ?_⟩, ?_⟩
  · exact isHomLift_fst ((𝟙 X.1, ψ.2 ≫ inv φ.2) : ((X.1, Z2) : E × C) ⟶ X)
  · refine _root_.Prod.ext ?_ ?_
    · change 𝟙 _ ≫ φ.1 = ψ.1
      rw [Category.id_comp, h1]
    · change (ψ.2 ≫ inv φ.2) ≫ φ.2 = ψ.2
      simp
  · rintro q ⟨hq, hqφ⟩
    refine _root_.Prod.ext ?_ ?_
    · exact fst_eq_of_isHomLift (X := (X.1, Z2)) (Y := X) (f := 𝟙 X.1) hq
    · change q.2 = ψ.2 ≫ inv φ.2
      rw [← hqφ]
      change q.2 = (q.2 ≫ φ.2) ≫ inv φ.2
      simp

/-- The second part of a cartesian arrow of `E × C` is an isomorphism. -/
theorem isIso_of_isCartesian_baseTimes {X Y : E × C} (φ : X ⟶ Y) (hφ : IsCartesian (baseTimes E C).p φ.1 φ) :
    IsIso φ.2 := by
  -- compare with the arrow `(φ.1, 𝟙)`
  let ψ : ((X.1, Y.2) : E × C) ⟶ Y := (φ.1, 𝟙 Y.2)
  have hψ : IsHomLift (baseTimes E C).p φ.1 ψ := isHomLift_fst ψ
  obtain ⟨q, ⟨hq', hq⟩, -⟩ := hφ.universal_property ψ
  have hq2 : q.2 ≫ φ.2 = 𝟙 Y.2 := congrArg (fun k => k.2) hq
  let r : X ⟶ X := (𝟙 X.1, φ.2 ≫ q.2)
  have hr : IsHomLift (baseTimes E C).p (𝟙 X.1) r := isHomLift_fst r
  have hi : IsHomLift (baseTimes E C).p (𝟙 X.1) (𝟙 X) := isHomLift_fst (𝟙 X)
  have hrr : r = 𝟙 X := by
    have hl : IsHomLift (baseTimes E C).p φ.1 φ := isHomLift_fst φ
    refine (@IsCartesian.universal_property _ _ _ _ (baseTimes E C).p _ _ _ _ φ.1 φ hφ X φ hl).unique
      ⟨hr, _root_.Prod.ext ?_ ?_⟩ ⟨hi, Category.id_comp _⟩
    · exact Category.id_comp _
    · change (φ.2 ≫ q.2) ≫ φ.2 = φ.2
      rw [Category.assoc, hq2, Category.comp_id]
  exact ⟨q.2, congrArg (fun k => k.2) hrr, hq2⟩

/-- A cartesian arrow of `E × C`, over any arrow. -/
theorem exists_eq_of_isCartesian_baseTimes {R S : E} (f : R ⟶ S) {X Y : E × C} (φ : X ⟶ Y)
    (hφ : IsCartesian (baseTimes E C).p f φ) : ∃ (hR : X.1 = R) (hS : Y.1 = S), f = eqToHom hR.symm ≫ φ.1 ≫ eqToHom hS := by
  have hl := hφ.toIsHomLift
  have hR : X.1 = R := @IsHomLift.domain_eq _ _ _ _ (baseTimes E C).p _ _ _ _ f φ hl
  have hS : Y.1 = S := @IsHomLift.codomain_eq _ _ _ _ (baseTimes E C).p _ _ _ _ f φ hl
  exact ⟨hR, hS, @IsHomLift.fac _ _ _ _ (baseTimes E C).p _ _ _ _ f φ hl⟩

variable {Y : BasedCategory.{v₂, u₂} E}

/-- A functor `E × C ⥤ F` over `E` is cartesian iff all the sections that it defines are cartesian. -/
theorem isCartesianFunctor_basedUncurry_iff (Φ : C ⥤ BasedFunctor (BasedCategory.ofFunctor (𝟭 E)) Y) :
    IsCartesianFunctor (basedUncurry Φ) ↔ ∀ c, IsCartesianFunctor (Φ.obj c) := by
  constructor
  · intro h c
    refine ⟨fun {R S a b} f φ hφ => ?_⟩
    have hl := hφ.toIsHomLift
    obtain rfl : a = R := @IsHomLift.domain_eq _ _ _ _ (𝟭 E) _ _ _ _ f φ hl
    obtain rfl : b = S := @IsHomLift.codomain_eq _ _ _ _ (𝟭 E) _ _ _ _ f φ hl
    obtain rfl : f = φ := @IsHomLift.eq_of_isHomLift _ _ _ _ (𝟭 E) a b f φ hl
    let ψ : ((a, c) : E × C) ⟶ (b, c) := (f, 𝟙 c)
    have : IsIso ψ.2 := inferInstanceAs (IsIso (𝟙 c))
    have h1 : IsCartesian (baseTimes E C).p f ψ := isCartesian_baseTimes ψ
    have h2 : IsCartesian Y.p f ((basedUncurry Φ).map ψ) := h.map_isCartesian f ψ
    have h3 : (basedUncurry Φ).map ψ = (Φ.obj c).map f := by
      change (Φ.obj c).map f ≫ (Φ.map (𝟙 c)).toNatTrans.app b = _
      rw [Φ.map_id]
      exact Category.comp_id _
    rwa [h3] at h2
  · intro h
    refine ⟨fun {R S a b} f φ hφ => ?_⟩
    obtain ⟨rfl, rfl, hf⟩ := exists_eq_of_isCartesian_baseTimes f φ hφ
    have hf' : f = φ.1 := by
      rw [hf, eqToHom_refl, eqToHom_refl]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [hf'] at hφ ⊢
    have hi : IsIso φ.2 := isIso_of_isCartesian_baseTimes φ hφ
    have h2 : IsCartesian Y.p φ.1 ((Φ.obj a.2).map φ.1) :=
      @IsCartesianFunctor.map_isCartesian _ _ _ _ (Φ.obj a.2) (h a.2) a.1 b.1 a.1 b.1 φ.1 φ.1 (isCartesian_id_functor φ.1)
    have h3 : IsIso (Φ.map φ.2) := inferInstance
    let e := asIso (Φ.map φ.2)
    let i : (Φ.obj a.2).obj b.1 ≅ (Φ.obj b.2).obj b.1 :=
      { hom := e.hom.toNatTrans.app b.1
        inv := e.inv.toNatTrans.app b.1
        hom_inv_id := congrArg (fun α => α.toNatTrans.app b.1) e.hom_inv_id
        inv_hom_id := congrArg (fun α => α.toNatTrans.app b.1) e.inv_hom_id }
    have h4 : IsHomLift Y.p (𝟙 b.1) i.hom := (Φ.map φ.2).isHomLift' b.1
    exact @IsCartesian.of_comp_iso _ _ _ _ Y.p a.1 b.1 _ _ φ.1 ((Φ.obj a.2).map φ.1) h2 _ i h4

/-- VI.6.9: the cartesian `E`-functors `E × C ⥤ F` are the functors from `C` to the category of cartesian sections of `F`.
SGA writes `C × E`. -/
def cartesianSectionsEquiv :
    (C ⥤ cartesianLimit Y) ≃ {Ψ : BasedFunctor (baseTimes E C) Y // IsCartesianFunctor Ψ} where
  toFun Φ := ⟨basedUncurry (Φ ⋙ (cartesianFunctorProperty).ι),
    (isCartesianFunctor_basedUncurry_iff _).2 fun c => (Φ.obj c).property⟩
  invFun Ψ := (cartesianFunctorProperty).lift (basedCurry Ψ.1) fun c => by
    have h := Ψ.2
    rw [← basedUncurry_basedCurry Ψ.1, isCartesianFunctor_basedUncurry_iff] at h
    exact h c
  left_inv Φ := by
    have h := basedCurry_basedUncurry (Φ ⋙ (cartesianFunctorProperty).ι)
    have key : ∀ (G : C ⥤ BasedFunctor (BasedCategory.ofFunctor (𝟭 E)) Y) (hG : ∀ c, cartesianFunctorProperty (G.obj c)),
        G = Φ ⋙ (cartesianFunctorProperty).ι → (cartesianFunctorProperty).lift G hG = Φ := by
      rintro _ hG rfl
      rfl
    exact key _ _ h
  right_inv Ψ := Subtype.ext (basedUncurry_basedCurry Ψ.1)

end SGA.SGA4.ExposeVI
