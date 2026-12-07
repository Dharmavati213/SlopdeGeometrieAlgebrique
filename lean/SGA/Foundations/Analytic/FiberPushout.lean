/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Geometry.RingedSpace.OpenImmersion

/-!
# Fibres of a morphism of locally ringed spaces as tensor products of stalks

Let `f : Y → X` be a morphism of locally ringed spaces, `R → Γ(X, 𝒪_X)` and `S → Γ(Y, 𝒪_Y)` ring
homomorphisms and `β : R → S` (e.g. `X = Spec(A)^an`, `Y = Spec(B)^an`, `β : A → B`). For a point
`x ∈ X` consider the square
```
R ------β------> S
|                |
v                v
𝒪_{X,x} ---> ∏_{f(y) = x} 𝒪_{Y,y}
```
(`LocallyRingedSpace.fiberStalkMap`). `LocallyRingedSpace.IsFiberPushout f β aX aY x` says that the
fibre `f⁻¹(x)` is finite and that this square is a pushout of commutative rings, i.e.
`𝒪_{X,x} ⊗_R S ≅ ∏_{f(y) = x} 𝒪_{Y,y}`. For a finite morphism `Spec B → Spec A` of `ℂ`-schemes of
finite type this is the stalk form of the comparison `(f_* 𝒪)^an ≅ f^an_* 𝒪` of SGA 1 XII.4.

* `LocallyRingedSpace.IsFiberPushout.comp`: the property is stable under composition (at `x` for
  `f₁`, at every point of `f₁⁻¹(x)` for `f₂`): `𝒪_{X,x} ⊗_R T = (𝒪_{X,x} ⊗_R S) ⊗_S T =
  ∏_y 𝒪_{Y,y} ⊗_S T = ∏_y ∏_{f₂(z) = y} 𝒪_{Z,z}`, by pasting pushout squares
  (`CategoryTheory.IsPushout.paste_horiz`) and products of pushout squares
  (`CommRingCat.isPushout_pi`, from `IsBaseChange.pi`);
* `LocallyRingedSpace.isFiberPushout_of_iso`: it holds for isomorphisms;
* `CommRingCat.isPushout_of_bijective_lift`: a square is a pushout when `K ⊗_A B → L` is bijective.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace TensorProduct

namespace CommRingCat

section Criterion

variable {A B K L : Type u} [CommRing A] [CommRing B] [CommRing K] [CommRing L]
  [Algebra A B] [Algebra A K] [Algebra K L] [Algebra B L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

/-- A commutative square of rings `A → B → L`, `A → K → L` is a pushout when the induced map
`K ⊗_A B → L` is bijective. -/
lemma isPushout_of_bijective_lift
    (h : Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId K L)
      (IsScalarTower.toAlgHom A B L) fun _ _ ↦ .all _ _)) :
    IsPushout (ofHom (algebraMap A B)) (ofHom (algebraMap A K)) (ofHom (algebraMap B L))
      (ofHom (algebraMap K L)) := by
  have : Algebra.IsPushout A K B L := ⟨IsBaseChange.of_equiv
    (LinearEquiv.ofBijective (Algebra.TensorProduct.lift (Algebra.ofId K L)
      (IsScalarTower.toAlgHom A B L) fun _ _ ↦ .all _ _).toLinearMap h) fun b ↦ by
        change Algebra.TensorProduct.lift (Algebra.ofId K L) (IsScalarTower.toAlgHom A B L)
          (fun _ _ ↦ .all _ _) (1 ⊗ₜ b) = _
        simp⟩
  exact isPushout_iff_isPushout.mpr this.symm

end Criterion

section Pi

variable {S T : CommRingCat.{u}} {ι : Type u} [Finite ι] {L M : ι → CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A finite product of pushout squares with the same top edge `S → T` is a pushout square. -/
lemma isPushout_pi (h : S ⟶ T) (v : ∀ i, S ⟶ L i) (w : ∀ i, T ⟶ M i) (b : ∀ i, L i ⟶ M i)
    (H : ∀ i, IsPushout h (v i) (w i) (b i)) :
    IsPushout h (ofHom (RingHom.pi fun i ↦ (v i).hom))
      (ofHom (RingHom.pi fun i ↦ (w i).hom))
      (ofHom (RingHom.pi fun i ↦ (b i).hom.comp (Pi.evalRingHom _ i))) := by
  let : Algebra S T := h.hom.toAlgebra
  let (i : ι) : Algebra S (L i) := (v i).hom.toAlgebra
  let (i : ι) : Algebra T (M i) := (w i).hom.toAlgebra
  let (i : ι) : Algebra (L i) (M i) := (b i).hom.toAlgebra
  let (i : ι) : Algebra S (M i) := ((w i).hom.comp h.hom).toAlgebra
  have hST (i : ι) : IsScalarTower S T (M i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hSL (i : ι) : IsScalarTower S (L i) (M i) := IsScalarTower.of_algebraMap_eq fun s ↦
    congrArg (fun φ ↦ φ.hom s) (H i).w
  have H' (i : ι) : Algebra.IsPushout S T (L i) (M i) := isPushout_iff_isPushout.mp (H i)
  let : Algebra (∀ i, L i) (∀ i, M i) :=
    (RingHom.pi fun i ↦ (b i).hom.comp (Pi.evalRingHom _ i)).toAlgebra
  have : IsScalarTower S (∀ i, L i) (∀ i, M i) := IsScalarTower.of_algebraMap_eq fun s ↦
    funext fun i ↦ (IsScalarTower.algebraMap_apply S (L i) (M i) s)
  have hpi : Algebra.IsPushout S T (∀ i, L i) (∀ i, M i) := by
    refine ⟨?_⟩
    convert IsBaseChange.pi (S := T)
      (fun i ↦ (IsScalarTower.toAlgHom S (L i) (M i)).toLinearMap) fun i ↦ (H' i).out
    all_goals rfl
  exact isPushout_iff_isPushout.mpr hpi

end Pi

end CommRingCat

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y Z : LocallyRingedSpace.{u}}

/-- The ring homomorphism `𝒪_{X,x} → ∏_{f(y) = x} 𝒪_{Y,y}` given by the stalk maps of `f`. -/
def fiberStalkMap (f : Y ⟶ X) (x : X) :
    X.presheaf.stalk x ⟶ CommRingCat.of (∀ y : f.base ⁻¹' {x}, Y.presheaf.stalk y) :=
  CommRingCat.ofHom (RingHom.pi fun y ↦
    (X.presheaf.stalkSpecializes (specializes_of_eq y.2) ≫ f.stalkMap y.1).hom)

lemma mem_map_obj_of_mem_fiber {f : Y ⟶ X} {x : X} {U : Opens X} (hx : x ∈ U)
    (y : f.base ⁻¹' {x}) : y.1 ∈ (Opens.map f.base).obj U := by
  change f.base y.1 ∈ U
  rw [Set.mem_singleton_iff.mp y.2]
  exact hx

lemma fiberStalkMap_germ (f : Y ⟶ X) {x : X} (U : Opens X) (hx : x ∈ U)
    (s : X.presheaf.obj (op U)) (y : f.base ⁻¹' {x}) :
    fiberStalkMap f x (X.presheaf.germ U x hx s) y =
      Y.presheaf.germ _ y.1 (mem_map_obj_of_mem_fiber hx y) (f.c.app (op U) s) := by
  change f.stalkMap y.1 (X.presheaf.stalkSpecializes _ (X.presheaf.germ U x hx s)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply, stalkMap_germ_apply]

/-- The map `S → ∏_{f(y) = x} 𝒪_{Y,y}` induced by `aY : S → Γ(Y, 𝒪_Y)`. -/
abbrev fiberGerms (f : Y ⟶ X) (x : X) {S : CommRingCat.{u}} (aY : S ⟶ Y.presheaf.obj (op ⊤)) :
    S ⟶ CommRingCat.of (∀ y : f.base ⁻¹' {x}, Y.presheaf.stalk y) :=
  aY ≫ CommRingCat.ofHom (RingHom.pi fun y : f.base ⁻¹' {x} ↦
    (Y.presheaf.germ ⊤ y.1 trivial).hom)

/-- The fibre of `f : Y → X` over `x` is finite and, for ring homomorphisms `aX : R → Γ(X, 𝒪_X)`,
`aY : S → Γ(Y, 𝒪_Y)` and `β : R → S`, the square
`R → S → ∏_{f(y) = x} 𝒪_{Y,y}`, `R → 𝒪_{X,x} → ∏_{f(y) = x} 𝒪_{Y,y}` is a pushout of commutative
rings: `𝒪_{X,x} ⊗_R S ≅ ∏_{f(y) = x} 𝒪_{Y,y}`. -/
structure IsFiberPushout {R S : CommRingCat.{u}} (f : Y ⟶ X) (β : R ⟶ S)
    (aX : R ⟶ X.presheaf.obj (op ⊤)) (aY : S ⟶ Y.presheaf.obj (op ⊤)) (x : X) : Prop where
  finite : (f.base ⁻¹' {x}).Finite
  isPushout : IsPushout β (aX ≫ X.presheaf.germ ⊤ x trivial) (fiberGerms f x aY) (fiberStalkMap f x)

section Comp

variable (f₁ : Y ⟶ X) (f₂ : Z ⟶ Y) (x : X)

/-- The fibre of `f₂ ≫ f₁` over `x` is the disjoint union of the fibres of `f₂` over the points
of the fibre of `f₁` over `x`: the corresponding identification of products of stalks. -/
def fiberCompRingEquiv :
    (∀ (y : f₁.base ⁻¹' {x}) (z : f₂.base ⁻¹' {y.1}), Z.presheaf.stalk z.1) ≃+*
      (∀ w : (f₂ ≫ f₁).base ⁻¹' {x}, Z.presheaf.stalk w.1) where
  toFun m w := m ⟨f₂.base w.1, w.2⟩ ⟨w.1, rfl⟩
  invFun m y z := m ⟨z.1, by
    change f₁.base (f₂.base z.1) = x
    rw [Set.mem_singleton_iff.mp z.2]
    exact y.2⟩
  left_inv m := by
    funext y z
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz⟩ := z
    obtain rfl : f₂.base z = y := hz
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma fiber_comp_subset :
    (f₂ ≫ f₁).base ⁻¹' {x} ⊆ ⋃ y ∈ f₁.base ⁻¹' {x}, f₂.base ⁻¹' {y} := fun w hw ↦
  Set.mem_biUnion (x := f₂.base w) hw rfl

variable {f₁ f₂ x}

/-- Fibre pushouts compose: if the square of `f₁` at `x` is a pushout and the squares of `f₂` at
the points of `f₁⁻¹(x)` are pushouts, then the square of `f₂ ≫ f₁` at `x` is a pushout. -/
theorem IsFiberPushout.comp {R S T : CommRingCat.{u}} {β₁ : R ⟶ S} {β₂ : S ⟶ T}
    {aX : R ⟶ X.presheaf.obj (op ⊤)} {aY : S ⟶ Y.presheaf.obj (op ⊤)}
    {aZ : T ⟶ Z.presheaf.obj (op ⊤)} (h₁ : IsFiberPushout f₁ β₁ aX aY x)
    (h₂ : ∀ y : f₁.base ⁻¹' {x}, IsFiberPushout f₂ β₂ aY aZ y.1) :
    IsFiberPushout (f₂ ≫ f₁) (β₁ ≫ β₂) aX aZ x := by
  have : Finite (f₁.base ⁻¹' {x}) := h₁.finite.to_subtype
  refine ⟨(h₁.finite.biUnion fun y hy ↦ (h₂ ⟨y, hy⟩).finite).subset (fiber_comp_subset f₁ f₂ x),
    ?_⟩
  have h₂' := CommRingCat.isPushout_pi β₂
    (fun y : f₁.base ⁻¹' {x} ↦ aY ≫ Y.presheaf.germ ⊤ y.1 trivial)
    (fun y ↦ fiberGerms f₂ y.1 aZ) (fun y ↦ fiberStalkMap f₂ y.1) fun y ↦ (h₂ y).isPushout
  have h := h₁.isPushout.paste_horiz h₂'
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (fiberCompRingEquiv f₁ f₂ x).toCommRingCatIso (by simp) (by simp) ?_ ?_
  · ext t w
    rfl
  · ext t w
    obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq t
    change fiberStalkMap f₂ (f₂.base w) (fiberStalkMap f₁ x (X.presheaf.germ U x hx s)
      ⟨f₂.base w, w.2⟩) ⟨w, rfl⟩ = fiberStalkMap (f₂ ≫ f₁) x (X.presheaf.germ U x hx s) w
    rw [fiberStalkMap_germ, fiberStalkMap_germ, fiberStalkMap_germ]
    rfl

end Comp

section Iso

/-- Fibre pushouts for an isomorphism `Φ : Y ≅ X` and an isomorphism `β : R ≅ S` compatible with
`aX`, `aY` and `Φ^♯`. -/
theorem isFiberPushout_of_iso {R S : CommRingCat.{u}} (Φ : Y ≅ X) (β : R ⟶ S) [IsIso β]
    (aX : R ⟶ X.presheaf.obj (op ⊤)) (aY : S ⟶ Y.presheaf.obj (op ⊤))
    (h : β ≫ aY = aX ≫ Φ.hom.c.app (op ⊤)) (x : X) :
    IsFiberPushout Φ.hom β aX aY x := by
  obtain ⟨x, rfl⟩ : ∃ x', Φ.hom.base x' = x := ⟨Φ.inv.base x, by simp⟩
  have hfib (y : Φ.hom.base ⁻¹' {Φ.hom.base x}) : y.1 = x := by
    have := congrArg Φ.inv.base (Set.mem_singleton_iff.mp y.2)
    simpa using this
  refine ⟨(Set.finite_singleton x).subset fun y hy ↦ hfib ⟨y, hy⟩, ?_⟩
  let y₀ : Φ.hom.base ⁻¹' {Φ.hom.base x} := ⟨x, rfl⟩
  have hsub : Subsingleton (Φ.hom.base ⁻¹' {Φ.hom.base x}) :=
    ⟨fun y y' ↦ Subtype.ext ((hfib y).trans (hfib y').symm)⟩
  have hκ (t : X.presheaf.stalk (Φ.hom.base x)) :
      fiberStalkMap Φ.hom (Φ.hom.base x) t y₀ = Φ.hom.stalkMap x t := by
    change Φ.hom.stalkMap x (X.presheaf.stalkSpecializes _ t) = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hinj : Function.Injective (Φ.hom.stalkMap x) :=
    (ConcreteCategory.isIso_iff_bijective (Φ.hom.stalkMap x)).mp inferInstance |>.1
  have hsurj : Function.Surjective (Φ.hom.stalkMap x) :=
    (ConcreteCategory.isIso_iff_bijective (Φ.hom.stalkMap x)).mp inferInstance |>.2
  have : IsIso (fiberStalkMap Φ.hom (Φ.hom.base x)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun t t' e ↦ hinj ?_, fun m ↦ ?_⟩
    · rw [← hκ, ← hκ, e]
    · obtain ⟨t, ht⟩ := hsurj (m y₀)
      refine ⟨t, funext fun y ↦ ?_⟩
      obtain rfl : y = y₀ := Subsingleton.elim _ _
      exact (hκ t).trans ht
  refine IsPushout.of_horiz_isIso ⟨?_⟩
  ext s y
  obtain rfl : y = y₀ := Subsingleton.elim _ _
  refine Eq.trans ?_ (fiberStalkMap_germ Φ.hom ⊤ trivial (aX s) y₀).symm
  change Y.presheaf.germ ⊤ x trivial ((β ≫ aY) s) = _
  rw [h]
  rfl

end Iso

end AlgebraicGeometry.LocallyRingedSpace
