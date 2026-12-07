/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorModule

/-!
# SGA 3, Exposé I, 3.1.3, 3.1.4 and 3.2: the functors `Hom_O` and `Aut_O`

Let `O` be a presheaf of rings and let `F`, `F'` be `O`-modules.

* 3.1.3: modules over the constant presheaf `ℤ` are presheaves of abelian groups.
* 3.1.4: the presheaf of abelian groups `Hom_O(F, F')` and the group functor `Aut_O(F)`.
* 3.2: a structure of `G`-`O`-module on `F` is a homomorphism `G ⟶ Aut_O(F)`.
-/

universe t w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C]

/-- I.3.1.3: the category of modules over the presheaf of rings with the constant value `ℤ` is
equivalent to the category of presheaves of abelian groups. -/
theorem isEquivalence_toPresheaf_int :
    (PresheafOfModules.toPresheaf.{t} ((Functor.const Cᵒᵖ).obj (RingCat.of ℤ))).IsEquivalence where
  faithful := inferInstance
  full := ⟨fun {M N} φ ↦ ⟨PresheafOfModules.homMk φ fun U r m ↦ by
    exact (congrArg (φ.app U).hom (int_smul_eq_zsmul (M.obj U).isModule r m)).trans
      ((map_zsmul (φ.app U).hom r m).trans (int_smul_eq_zsmul (N.obj U).isModule r _).symm),
    rfl⟩⟩
  essSurj := ⟨fun M ↦ by
    let (U : Cᵒᵖ) : Module (((Functor.const Cᵒᵖ).obj (RingCat.of ℤ)).obj U) (M.obj U) :=
      inferInstanceAs (Module ℤ (M.obj U))
    exact ⟨PresheafOfModules.ofPresheaf M fun U V f r m ↦ map_zsmul (M.map f).hom r m,
      ⟨Iso.refl _⟩⟩⟩

variable {O : Cᵒᵖ ⥤ RingCat.{w}} (F F' F'' : PresheafOfModules.{t} O)

/-- I.3.1.4: the group `Hom_O(F, F')(S)`: the families of `O(T)`-linear maps `F(T) → F'(T)`, for all `T`
over `S`, compatible with restriction. -/
def linearHomSections (S : Cᵒᵖ) :
    AddSubgroup (∀ (T : Cᵒᵖ) (_ : S ⟶ T), F.obj T →ₗ[O.obj T] F'.obj T) where
  carrier := {φ | ∀ ⦃T T' : Cᵒᵖ⦄ (f : S ⟶ T) (h : T ⟶ T') (x : F.obj T),
    F'.restrictₛₗ h (φ T f x) = φ T' (f ≫ h) (F.restrictₛₗ h x)}
  add_mem' {φ ψ} hφ hψ T T' f h x := by
    change F'.restrictₛₗ h (φ T f x + ψ T f x) = _
    rw [map_add, hφ, hψ]
    rfl
  zero_mem' T T' f h x := map_zero _
  neg_mem' {φ} hφ T T' f h x := by
    change F'.restrictₛₗ h (-φ T f x) = _
    rw [map_neg, hφ]
    rfl

/-- I.3.1.4: the abelian group functor `Hom_O(F, F')`. -/
def linearHomPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{max u v t} where
  obj S := AddCommGrpCat.of (linearHomSections F F' S)
  map {S S'} g := AddCommGrpCat.ofHom
    { toFun φ := ⟨fun T f ↦ φ.1 T (g ≫ f), fun T T' f h x ↦ by
        rw [φ.2 (g ≫ f) h x, Category.assoc]⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ Subtype.ext
    (funext fun T ↦ funext fun f ↦ by
      change φ.1 T (𝟙 S ≫ f) = φ.1 T f
      rw [Category.id_comp]))
  map_comp g g' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ Subtype.ext
    (funext fun T ↦ funext fun f ↦ by
      change φ.1 T ((g ≫ g') ≫ f) = φ.1 T (g ≫ g' ≫ f)
      rw [Category.assoc]))

variable {F F' F''} in
/-- I.3.1.4: a morphism of `O`-modules defines a section of `Hom_O(F, F')` over every object. -/
def linearHomSectionsOfHom (φ : F ⟶ F') (S : Cᵒᵖ) : linearHomSections F F' S :=
  ⟨fun T _ ↦ (φ.app T).hom, fun _ _ _ h x ↦ (PresheafOfModules.naturality_apply φ h x).symm⟩

/-- I.3.1.4: the global sections of `Hom_O(F, F')` are the morphisms of `O`-modules. -/
noncomputable def linearHomGlobalSectionsEquiv :
    {s : ∀ S, linearHomSections F F' S //
      ∀ ⦃S S' : Cᵒᵖ⦄ (g : S ⟶ S'), ((linearHomPresheaf F F').map g).hom (s S) = s S'} ≃
      (F ⟶ F') where
  toFun s := PresheafOfModules.homMk
    { app T := AddCommGrpCat.ofHom ((s.1 T).1 T (𝟙 T)).toAddMonoidHom
      naturality {T T'} h := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
        have h₁ := (s.1 T).2 (𝟙 T) h x
        have h₂ := congr(($(s.2 h)).1 T' (𝟙 T') (F.restrictₛₗ h x))
        change (s.1 T).1 T' (h ≫ 𝟙 T') (F.restrictₛₗ h x) = _ at h₂
        rw [Category.comp_id] at h₂
        rw [Category.id_comp] at h₁
        exact (h₁.trans h₂).symm) }
    fun T r x ↦ map_smul ((s.1 T).1 T (𝟙 T)) r x
  invFun φ := ⟨fun S ↦ linearHomSectionsOfHom φ S, fun _ _ _ ↦ rfl⟩
  left_inv s := Subtype.ext (funext fun S ↦ Subtype.ext (funext fun T ↦ funext fun f ↦ by
    have h := congr(($(s.2 f)).1 T (𝟙 T))
    change (s.1 S).1 T (f ≫ 𝟙 T) = _ at h
    rw [Category.comp_id] at h
    exact h.symm))
  right_inv φ := rfl

/-- I.3.1.4: the group `Aut_O(F)(S)`: the families of `O(T)`-linear automorphisms of `F(T)`, for all `T`
over `S`, compatible with restriction. -/
def linearAutSections (S : Cᵒᵖ) :
    Subgroup (∀ (T : Cᵒᵖ) (_ : S ⟶ T), F.obj T ≃ₗ[O.obj T] F.obj T) where
  carrier := {φ | ∀ ⦃T T' : Cᵒᵖ⦄ (f : S ⟶ T) (h : T ⟶ T') (x : F.obj T),
    F.restrictₛₗ h (φ T f x) = φ T' (f ≫ h) (F.restrictₛₗ h x)}
  mul_mem' {φ ψ} hφ hψ T T' f h x := by
    change F.restrictₛₗ h (φ T f (ψ T f x)) = φ T' (f ≫ h) (ψ T' (f ≫ h) _)
    rw [hφ, hψ]
  one_mem' T T' f h x := rfl
  inv_mem' {φ} hφ T T' f h x := by
    change F.restrictₛₗ h ((φ T f).symm x) = (φ T' (f ≫ h)).symm (F.restrictₛₗ h x)
    rw [LinearEquiv.eq_symm_apply, ← hφ f h, LinearEquiv.apply_symm_apply]

/-- I.3.1.4: the group functor `Aut_O(F)`. -/
def linearAutPresheaf : Cᵒᵖ ⥤ GrpCat.{max u v t} where
  obj S := GrpCat.of (linearAutSections F S)
  map {S S'} g := GrpCat.ofHom
    { toFun φ := ⟨fun T f ↦ φ.1 T (g ≫ f), fun T T' f h x ↦ by
        rw [φ.2 (g ≫ f) h x, Category.assoc]⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id S := GrpCat.hom_ext (MonoidHom.ext fun φ ↦ Subtype.ext
    (funext fun T ↦ funext fun f ↦ by
      change φ.1 T (𝟙 S ≫ f) = φ.1 T f
      rw [Category.id_comp]))
  map_comp g g' := GrpCat.hom_ext (MonoidHom.ext fun φ ↦ Subtype.ext
    (funext fun T ↦ funext fun f ↦ by
      change φ.1 T ((g ≫ g') ≫ f) = φ.1 T (g ≫ g' ≫ f)
      rw [Category.assoc]))

/-- I.3.1.4: `Aut_O(F)` consists of the invertible elements of `End_O(F)`: a section of `Hom_O(F, F)` whose
maps are all bijective comes from exactly one section of `Aut_O(F)`. -/
theorem exists_unique_linearAut {S : Cᵒᵖ} (φ : linearHomSections F F S)
    (hφ : ∀ (T : Cᵒᵖ) (f : S ⟶ T), Function.Bijective (φ.1 T f)) :
    ∃! ψ : linearAutSections F S, ∀ (T : Cᵒᵖ) (f : S ⟶ T) (x : F.obj T),
      ψ.1 T f x = φ.1 T f x :=
  ⟨⟨fun T f ↦ LinearEquiv.ofBijective _ (hφ T f), fun _ _ f h x ↦ φ.2 f h x⟩, fun _ _ _ ↦ rfl,
    fun ψ hψ ↦ Subtype.ext (funext fun T ↦ funext fun f ↦ LinearEquiv.ext fun x ↦ hψ T f x)⟩

/-- A homomorphism of group functors `G ⟶ Aut_O(F)`, as a family of homomorphisms. (The values of the
two group functors may be in different universes.) -/
structure HomToLinearAut (G : Cᵒᵖ ⥤ GrpCat.{w}) where
  /-- The homomorphism `G(S) → Aut_O(F)(S)`. -/
  app (S : Cᵒᵖ) : G.obj S →* linearAutSections F S
  naturality {S S' : Cᵒᵖ} (f : S ⟶ S') (g : G.obj S) :
    ((linearAutPresheaf F).map f).hom (app S g) = app S' ((G.map f).hom g)

variable {F}

/-- I.3.2: a homomorphism `ρ : G ⟶ Aut_O(F)` defines a structure of `G`-`O`-module on `F`. -/
def HomToLinearAut.toGModule {G : Cᵒᵖ ⥤ GrpCat.{w}} (ρ : HomToLinearAut F G) :
    GModule.{t} O G where
  module := F
  act U :=
    { toFun g := ((ρ.app U g).1 U (𝟙 U)).toLinearMap
      map_one' := by
        rw [map_one]
        rfl
      map_mul' g h := by
        rw [map_mul]
        rfl }
  restrict_act {U V} f g x := by
    have h₁ := (ρ.app U g).2 (𝟙 U) f x
    have h₂ := congr(($(ρ.naturality f g)).1 V (𝟙 V) (F.restrictₛₗ f x))
    change (ρ.app U g).1 V (f ≫ 𝟙 V) (F.restrictₛₗ f x) = _ at h₂
    rw [Category.comp_id] at h₂
    rw [Category.id_comp] at h₁
    exact h₁.trans h₂

/-- I.3.2: a `G`-`O`-module defines a homomorphism `G ⟶ Aut_O(F)`. -/
def homToLinearAutOfGModule {G : Cᵒᵖ ⥤ GrpCat.{w}} (M : GModule.{t} O G) :
    HomToLinearAut M.module G where
  app S := MonoidHom.mk' (fun g ↦ ⟨fun T f ↦
      { M.act T ((G.map f).hom g) with
        invFun := M.act T ((G.map f).hom g)⁻¹
        left_inv x := by
          have h := congr($(map_mul (M.act T) ((G.map f).hom g)⁻¹ ((G.map f).hom g)) x)
          rw [inv_mul_cancel, map_one] at h
          exact h.symm
        right_inv x := by
          have h := congr($(map_mul (M.act T) ((G.map f).hom g) ((G.map f).hom g)⁻¹) x)
          rw [mul_inv_cancel, map_one] at h
          exact h.symm },
      fun T T' f h x ↦ by
        refine (M.restrict_act h ((G.map f).hom g) x).trans ?_
        change _ = M.act T' ((G.map (f ≫ h)).hom g) _
        rw [G.map_comp]
        rfl⟩)
    (fun g g' ↦ Subtype.ext (funext fun T ↦ funext fun f ↦ LinearEquiv.ext fun x ↦ by
      change M.act T ((G.map f).hom (g * g')) x = M.act T _ (M.act T _ x)
      rw [map_mul, map_mul]
      rfl))
  naturality {S S'} f g := Subtype.ext (funext fun T ↦ funext fun i ↦ LinearEquiv.ext fun x ↦ by
    change M.act T ((G.map (f ≫ i)).hom g) x = M.act T ((G.map i).hom ((G.map f).hom g)) x
    rw [G.map_comp]
    rfl)

/-- I.3.2: to give a structure of `G`-`O`-module on `F` is to give a homomorphism `G ⟶ Aut_O(F)`. -/
def gModuleEquivHomToLinearAut (F : PresheafOfModules.{t} O) (G : Cᵒᵖ ⥤ GrpCat.{w}) :
    {M : GModule.{t} O G // M.module = F} ≃ HomToLinearAut F G where
  toFun M := M.2 ▸ homToLinearAutOfGModule M.1
  invFun ρ := ⟨ρ.toGModule, rfl⟩
  left_inv := by
    rintro ⟨⟨F, act, h⟩, rfl⟩
    refine Subtype.ext ((GModule.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩)
    funext U
    refine MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ ?_
    change act U ((G.map (𝟙 U)).hom g) x = act U g x
    rw [G.map_id]
    rfl
  right_inv ρ := by
    obtain ⟨app, nat⟩ := ρ
    refine (HomToLinearAut.mk.injEq ..).mpr (funext fun S ↦ MonoidHom.ext fun g ↦ Subtype.ext
      (funext fun T ↦ funext fun f ↦ LinearEquiv.ext fun x ↦ ?_))
    change (app T ((G.map f).hom g)).1 T (𝟙 T) x = (app S g).1 T f x
    rw [← nat]
    change (app S g).1 T (f ≫ 𝟙 T) x = _
    rw [Category.comp_id]

end SGA.SGA3.ExposeI
