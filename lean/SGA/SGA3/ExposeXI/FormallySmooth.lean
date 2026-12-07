/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Yoneda
import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothScheme
import StacksFrontier.AlgebraicGeometry.Smooth.NilpotentLifting

/-!
# SGA 3, Exposé XI, 1.1–1.6: formally smooth functors

Let `S` be a scheme. A functor over `S` is a presheaf on the category of `S`-schemes.

* `IsFormallySmooth`, `IsFormallyUnramified`, `IsFormallyEtale`: 1.1.
* `IsFormallySmoothHom`, `IsFormallyUnramifiedHom`, `IsFormallyEtaleHom`: 1.6, for a morphism of functors.
* `isFormallySmoothHom_iff`: the last sentence of 1.6. A morphism `F ⟶ G` is formally smooth iff all the functors `F ×_G S'` are.
* `smooth_iff_isFormallySmooth`, `unramified_iff_isFormallyUnramified`, `etale_iff_isFormallyEtale`: 1.1 for a scheme agrees with the usual
  definitions.
* `IsFormallySmoothHom.comp`, `IsFormallySmooth.of_hom`: composites.
-/

set_option backward.isDefEq.respectTransparency.types false

universe w w' w'' u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}}

section Definitions

/-- The closed subscheme of `Spec A` defined by an ideal `J`, as a scheme over `S`. -/
noncomputable abbrev nilOver {A : Type u} [CommRing A] (t : Spec (.of A) ⟶ S) (J : Ideal A) : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ t)

/-- The inclusion of the closed subscheme of `Spec A` defined by an ideal `J`. -/
noncomputable abbrev nilIncl {A : Type u} [CommRing A] (t : Spec (.of A) ⟶ S) (J : Ideal A) : nilOver t J ⟶ Over.mk t :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) rfl

variable (F : (Over S)ᵒᵖ ⥤ Type w)

/-- XI 1.1: the functor `F` over `S` is formally smooth if `F(S') → F(S'₀)` is surjective, for every affine scheme `S'` over `S` and every
closed subscheme `S'₀` of `S'` defined by a nilpotent ideal. (We write `S' = Spec A`.) -/
def IsFormallySmooth : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] (J : Ideal A), IsNilpotent J → ∀ t : Spec (.of A) ⟶ S, Function.Surjective (F.map (nilIncl t J).op)

/-- XI 1.1: the functor `F` over `S` is formally unramified if `F(S') → F(S'₀)` is injective, for every affine scheme `S'` over `S` and every
closed subscheme `S'₀` of `S'` defined by a nilpotent ideal. -/
def IsFormallyUnramified : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] (J : Ideal A), IsNilpotent J → ∀ t : Spec (.of A) ⟶ S, Function.Injective (F.map (nilIncl t J).op)

/-- XI 1.1: the functor `F` over `S` is formally étale if `F(S') → F(S'₀)` is bijective, for every affine scheme `S'` over `S` and every
closed subscheme `S'₀` of `S'` defined by a nilpotent ideal. -/
def IsFormallyEtale : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] (J : Ideal A), IsNilpotent J → ∀ t : Spec (.of A) ⟶ S, Function.Bijective (F.map (nilIncl t J).op)

lemma isFormallyEtale_iff : IsFormallyEtale F ↔ IsFormallySmooth F ∧ IsFormallyUnramified F :=
  ⟨fun h ↦ ⟨fun _ _ J hJ t ↦ (h J hJ t).2, fun _ _ J hJ t ↦ (h J hJ t).1⟩, fun ⟨h, h'⟩ _ _ J hJ t ↦ ⟨h' J hJ t, h J hJ t⟩⟩

variable {F} {G : (Over S)ᵒᵖ ⥤ Type w'} (α : ∀ ⦃T : Over S⦄, F.obj (op T) → G.obj (op T))

/-- A family of maps is a morphism of functors. (The two functors may take values in different universes.) -/
def IsNatural : Prop := ∀ ⦃T T' : Over S⦄ (f : T' ⟶ T) (x : F.obj (op T)), α (F.map f.op x) = G.map f.op (α x)

/-- XI 1.6: the morphism `α : F ⟶ G` of functors over `S` is formally smooth if `F(S') → F(S'₀) ×_{G(S'₀)} G(S')` is surjective, for every affine
scheme `S'` over `S` and every closed subscheme `S'₀` of `S'` defined by a nilpotent ideal. -/
def IsFormallySmoothHom : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] (J : Ideal A), IsNilpotent J → ∀ (t : Spec (.of A) ⟶ S) (x₀ : F.obj (op (nilOver t J)))
    (y : G.obj (op (Over.mk t))), α x₀ = G.map (nilIncl t J).op y → ∃ x : F.obj (op (Over.mk t)), F.map (nilIncl t J).op x = x₀ ∧ α x = y

/-- XI 1.6: the morphism `α : F ⟶ G` of functors over `S` is formally unramified if `F(S') → F(S'₀) ×_{G(S'₀)} G(S')` is injective, for every
affine scheme `S'` over `S` and every closed subscheme `S'₀` of `S'` defined by a nilpotent ideal. -/
def IsFormallyUnramifiedHom : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] (J : Ideal A), IsNilpotent J → ∀ (t : Spec (.of A) ⟶ S) (x x' : F.obj (op (Over.mk t))),
    F.map (nilIncl t J).op x = F.map (nilIncl t J).op x' → α x = α x' → x = x'

/-- XI 1.6: formally étale morphisms of functors. -/
def IsFormallyEtaleHom : Prop := IsFormallySmoothHom α ∧ IsFormallyUnramifiedHom α

variable (F) in
/-- For the morphism from `F` to the final functor, XI 1.6 is XI 1.1. -/
lemma isFormallySmooth_iff_hom : IsFormallySmooth F ↔
    IsFormallySmoothHom (F := F) (G := (Functor.const _).obj PUnit.{w' + 1}) fun _ _ ↦ PUnit.unit :=
  ⟨fun h _ _ J hJ t x₀ _ _ ↦ (h J hJ t x₀).imp fun _ hx ↦ ⟨hx, rfl⟩, fun h _ _ J hJ t x₀ ↦ (h J hJ t x₀ PUnit.unit rfl).imp fun _ hx ↦ hx.1⟩

variable {α}

/-- The functor `F ×_G S'` over `S'`, for a point of `G` with values in `S'`. -/
def fibreFunctor (hα : IsNatural α) {T : Over S} (y : G.obj (op T)) : (Over T.left)ᵒᵖ ⥤ Type w where
  obj Z := {x : F.obj (op ((Over.map T.hom).obj Z.unop)) // α x = G.map (Over.homMk Z.unop.hom : (Over.map T.hom).obj Z.unop ⟶ T).op y}
  map {Z Z'} f := TypeCat.ofHom fun x ↦ ⟨F.map ((Over.map T.hom).map f.unop).op x.1, by
    rw [hα, x.2, ← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp]
    have e : (Over.map T.hom).map f.unop ≫ (Over.homMk Z.unop.hom : (Over.map T.hom).obj Z.unop ⟶ T) = Over.homMk Z'.unop.hom :=
      Over.OverMorphism.ext (Over.w f.unop)
    rw [e]⟩
  map_id Z := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    change F.map ((Over.map T.hom).map (𝟙 Z.unop)).op x.1 = x.1
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    rfl)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    change F.map ((Over.map T.hom).map (g.unop ≫ f.unop)).op x.1 = F.map ((Over.map T.hom).map g.unop).op
      (F.map ((Over.map T.hom).map f.unop).op x.1)
    rw [Functor.map_comp, op_comp, Functor.map_comp]
    rfl)

lemma fibreFunctor_map_coe (hα : IsNatural α) {T : Over S} (y : G.obj (op T)) {Z Z' : Over T.left} (f : Z' ⟶ Z)
    (x : (fibreFunctor hα y).obj (op Z)) : ((fibreFunctor hα y).map f.op x).1 = F.map ((Over.map T.hom).map f).op x.1 := rfl

/-- XI 1.6, last sentence: a morphism of functors `F ⟶ G` is formally smooth iff the functors `F ×_G S'` are formally smooth over `S'`, for all
`S'` over `S` and all morphisms `S' ⟶ G`. -/
theorem isFormallySmoothHom_iff (hα : IsNatural α) :
    IsFormallySmoothHom α ↔ ∀ (T : Over S) (y : G.obj (op T)), IsFormallySmooth (fibreFunctor hα y) := by
  constructor
  · intro h T y A _ J hJ t x₀
    have hx₀ := x₀.2
    obtain ⟨x, hx, hxy⟩ := h J hJ (t ≫ T.hom) x₀.1 (G.map (Over.homMk t rfl : Over.mk (t ≫ T.hom) ⟶ T).op y) (by
      refine hx₀.trans ?_
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp]
      rfl)
    exact ⟨⟨x, hxy⟩, Subtype.ext hx⟩
  · intro h A _ J hJ t x₀ y hxy
    obtain ⟨x, hx⟩ := h (Over.mk t) y J hJ (𝟙 _) ⟨F.map (Over.homMk (𝟙 _) : (Over.map t).obj (nilOver (𝟙 _) J) ⟶ nilOver t J).op x₀, by
      rw [hα, hxy, ← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp]
      congr 3⟩
    have hx' : F.map ((Over.map t).map (nilIncl (𝟙 _) J)).op x.1 =
      F.map (Over.homMk (𝟙 _) : (Over.map t).obj (nilOver (𝟙 _) J) ⟶ nilOver t J).op x₀ := congrArg Subtype.val hx
    let e : Over.mk t ⟶ (Over.map t).obj (Over.mk (𝟙 (Spec (.of A)))) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ 𝟙 _ ≫ t = t
      rw [Category.id_comp, Category.id_comp])
    let e₀ : nilOver t J ⟶ (Over.map t).obj (nilOver (𝟙 _) J) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ (Spec.map _ ≫ 𝟙 _) ≫ t = Spec.map _ ≫ t
      rw [Category.id_comp, Category.comp_id])
    refine ⟨F.map e.op x.1, ?_, ?_⟩
    · have h1 := congrArg (F.map e₀.op) hx'
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp] at h1
      have e1 : e₀ ≫ (Over.map t).map (nilIncl (𝟙 _) J) = nilIncl t J ≫ e := by
        ext1
        change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      have e2 : e₀ ≫ (Over.homMk (𝟙 _) : (Over.map t).obj (nilOver (𝟙 _) J) ⟶ nilOver t J) = 𝟙 _ := by
        ext1
        exact Category.id_comp _
      rw [e1, e2, op_id, CategoryTheory.Functor.map_id] at h1
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
      exact h1
    · rw [hα, x.2, ← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp]
      have e3 : e ≫ (Over.homMk (Over.mk (𝟙 (Spec (.of A)))).hom : (Over.map t).obj (Over.mk (𝟙 (Spec (.of A)))) ⟶ Over.mk t) = 𝟙 _ := by
        ext1
        exact Category.id_comp _
      refine (congrArg (fun f ↦ G.map f.op y) e3).trans ?_
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl

variable {E : (Over S)ᵒᵖ ⥤ Type w''} {β : ∀ ⦃T : Over S⦄, G.obj (op T) → E.obj (op T)}

/-- A composite of formally smooth morphisms of functors is formally smooth. -/
lemma IsFormallySmoothHom.comp (hα : IsFormallySmoothHom α) (hβ : IsFormallySmoothHom β) :
    IsFormallySmoothHom (F := F) (G := E) fun _ x ↦ β (α x) := by
  intro A _ J hJ t x₀ z hz
  obtain ⟨y, hy, rfl⟩ := hβ J hJ t (α x₀) z hz
  obtain ⟨x, hx, rfl⟩ := hα J hJ t x₀ y hy.symm
  exact ⟨x, hx, rfl⟩

/-- A functor that is formally smooth over a formally smooth functor is formally smooth. -/
lemma IsFormallySmooth.of_hom (hα : IsFormallySmoothHom α) (hG : IsFormallySmooth G) : IsFormallySmooth F := by
  intro A _ J hJ t x₀
  obtain ⟨y, hy⟩ := hG J hJ t (α x₀)
  obtain ⟨x, hx, -⟩ := hα J hJ t x₀ y hy.symm
  exact ⟨x, hx⟩

/-- A subfunctor of a functor is formally smooth, if points that are in it modulo a nilpotent ideal can be lifted to it. -/
lemma isFormallySmooth_of_isNatural_injective (hα : IsNatural α) (hinj : ∀ T, Function.Injective (@α T))
    (h : ∀ ⦃A : Type u⦄ [CommRing A] (J : Ideal A), IsNilpotent J → ∀ (t : Spec (.of A) ⟶ S) (x₀ : F.obj (op (nilOver t J))),
      ∃ x : F.obj (op (Over.mk t)), G.map (nilIncl t J).op (α x) = α x₀) : IsFormallySmooth F := fun A _ J hJ t x₀ ↦ by
  obtain ⟨x, hx⟩ := h J hJ t x₀
  exact ⟨x, hinj _ (by rw [hα, hx])⟩

end Definitions

section Representable

variable {X : Scheme.{u}} (f : X ⟶ S)

/-- The kernel of the inclusion of `Spec (A / J)` is nilpotent, if `J` is. -/
lemma isNilpotent_ker {A : Type u} [CommRing A] {J : Ideal A} (hJ : IsNilpotent J) :
    IsNilpotent (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨n, (Stacks.Smooth.ker_pow_eq_bot_iff_of_isAffine _ _).mpr ?_⟩
  refine Stacks.Smooth.ker_specMap_appTop_pow_eq_bot _ ?_
  rw [CommRingCat.hom_ofHom, Ideal.mk_ker, hn]
  rfl

/-- XI 1.1: a scheme locally of finite presentation over `S` is smooth over `S` iff its functor of points is formally smooth. -/
theorem smooth_iff_isFormallySmooth [LocallyOfFinitePresentation f] : Smooth f ↔ IsFormallySmooth (yoneda.obj (Over.mk f)) := by
  constructor
  · intro _ A _ J hJ t x₀
    obtain ⟨g, hg, hg'⟩ := Stacks.Smooth.exists_lift_of_isNilpotent f (R := .of A) J hJ x₀.left t (Over.w x₀)
    exact ⟨Over.homMk g hg, Over.OverMorphism.ext hg'⟩
  · intro h
    refine Stacks.Smooth.smooth_of_formallySmooth f fun R A φ hφ hφ2 g b hgb ↦ ?_
    let J : Ideal R := RingHom.ker φ.hom
    let e : CommRingCat.of (R ⧸ J) ≅ A := (RingHom.quotientKerEquivOfSurjective hφ).toCommRingCatIso
    have he : φ = CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ e.hom := by
      ext x
      rfl
    obtain ⟨x, hx⟩ := h (A := R) J ⟨2, hφ2⟩ b (Over.homMk (Spec.map e.inv ≫ g) (by
      change (Spec.map e.inv ≫ g) ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ b
      rw [Category.assoc, hgb, he, Spec.map_comp, Category.assoc, ← Spec.map_comp_assoc, e.hom_inv_id, Spec.map_id, Category.id_comp]))
    have hx' : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ x.left = Spec.map e.inv ≫ g := congrArg CommaMorphism.left hx
    refine ⟨x.left, ?_, Over.w x⟩
    rw [he, Spec.map_comp, Category.assoc, hx', ← Spec.map_comp_assoc, e.inv_hom_id, Spec.map_id, Category.id_comp]

/-- XI 1.1: a morphism of schemes is formally unramified (in mathlib's sense) iff its functor of points is formally unramified. -/
theorem formallyUnramified_iff_isFormallyUnramified : FormallyUnramified f ↔ IsFormallyUnramified (yoneda.obj (Over.mk f)) := by
  constructor
  · intro _ A _ J hJ t x y hxy
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    refine Over.OverMorphism.ext (FormallyUnramified.hom_ext (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) (isNilpotent_ker hJ) f
      (congrArg CommaMorphism.left hxy) ?_)
    exact (Over.w x).trans (Over.w y).symm
  · intro h
    refine FormallyUnramified.of_hom_ext f fun R A φ hφ hφ2 g₁ g₂ hg hgf ↦ ?_
    let J : Ideal R := RingHom.ker φ.hom
    let e : CommRingCat.of (R ⧸ J) ≅ A := (RingHom.quotientKerEquivOfSurjective hφ).toCommRingCatIso
    have he : φ = CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ e.hom := by
      ext x
      rfl
    have hg' : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ g₁ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ g₂ := by
      rw [he, Spec.map_comp, Category.assoc, Category.assoc] at hg
      exact (cancel_epi (Spec.map e.hom)).mp hg
    have key := @h R _ J ⟨2, hφ2⟩ (g₁ ≫ f) (Over.homMk g₁ rfl) (Over.homMk g₂ hgf.symm) (Over.OverMorphism.ext hg')
    exact congrArg CommaMorphism.left key

/-- XI 1.1: a scheme locally of finite presentation over `S` is étale over `S` iff its functor of points is formally étale. -/
theorem etale_iff_isFormallyEtale [LocallyOfFinitePresentation f] : Etale f ↔ IsFormallyEtale (yoneda.obj (Over.mk f)) := by
  rw [isFormallyEtale_iff, ← smooth_iff_isFormallySmooth, ← formallyUnramified_iff_isFormallyUnramified]
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  rw [Etale.iff_flat_and_formallyUnramified]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end Representable

end SGA.SGA3.ExposeXI
