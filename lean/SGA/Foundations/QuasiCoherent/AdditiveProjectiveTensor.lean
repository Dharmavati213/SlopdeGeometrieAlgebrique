/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.LinearAlgebra.TensorProduct.Basic
import SGA.Foundations.QuasiCoherent.AdditiveProjective

/-!
# Additive functors on finite projective modules are tensor products

Let `Φ` be an additive functor from `R`-modules to abelian groups. The group `Φ(R)` is an `R`-module
(`ModuleCat.selfModule`), and `Φ(P) ≅ Φ(R) ⊗ P` for every finitely generated projective module `P`
(`ModuleCat.tensorSelfEquiv`): `x ⊗ p` goes to the image of `x` under the map `R ⟶ P`, `1 ↦ p`.
-/

universe u w

open CategoryTheory TensorProduct

/-- Sums of morphisms of abelian groups are computed pointwise. -/
lemma AddCommGrpCat.hom_sum_apply {A B : AddCommGrpCat.{w}} {ι : Type*} (s : Finset ι)
    (f : ι → (A ⟶ B)) (y : A) : (∑ i ∈ s, f i).hom y = ∑ i ∈ s, (f i).hom y := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha h =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← h]
    rfl

namespace ModuleCat

variable {R : Type u} [CommRing R] (Φ : ModuleCat.{u} R ⥤ AddCommGrpCat.{w}) [Φ.Additive]

/-- Multiplication by `r` on `R`, as a morphism of modules. -/
abbrev mulHom (r : R) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R R r)

/-- The morphism `R ⟶ P` with `1 ↦ p`. -/
abbrev spanHom {P : ModuleCat.{u} R} (p : P) : ModuleCat.of R R ⟶ P :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R P p)

/-- For an additive functor `Φ` on `R`-modules, `Φ(R)` is an `R`-module: `r` acts by `Φ(r)`. -/
@[implicit_reducible]
def selfModule : Module R (Φ.obj (ModuleCat.of R R)) where
  smul r x := Φ.map (mulHom r) x
  one_smul x := by
    change Φ.map (mulHom 1) x = x
    have : mulHom (1 : R) = 𝟙 _ := by ext; simp
    rw [this, Φ.map_id]
    rfl
  mul_smul r s x := by
    change Φ.map (mulHom (r * s)) x = Φ.map (mulHom r) (Φ.map (mulHom s) x)
    have : mulHom (r * s) = mulHom s ≫ mulHom r := by ext; simp [mul_comm]
    rw [this, Φ.map_comp]
    rfl
  smul_zero r := map_zero (Φ.map (mulHom r)).hom
  smul_add r x y := map_add (Φ.map (mulHom r)).hom x y
  add_smul r s x := by
    change Φ.map (mulHom (r + s)) x = Φ.map (mulHom r) x + Φ.map (mulHom s) x
    have : mulHom (r + s) = mulHom r + mulHom s := by ext; simp
    rw [this, Φ.map_add]
    rfl
  zero_smul x := by
    change Φ.map (mulHom 0) x = 0
    have : mulHom (0 : R) = 0 := by ext; simp
    rw [this, Φ.map_zero]
    rfl

lemma selfModule_smul (r : R) (x : Φ.obj (ModuleCat.of R R)) :
    letI := selfModule Φ
    r • x = Φ.map (mulHom r) x := rfl

/-- The map `Φ(R) ⊗ P ⟶ Φ(P)`, `x ⊗ p ↦ Φ(1 ↦ p)(x)`. -/
noncomputable def tensorSelfHom (P : ModuleCat.{u} R) :
    letI := selfModule Φ
    Φ.obj (ModuleCat.of R R) ⊗[R] P →+ Φ.obj P :=
  letI := selfModule Φ
  TensorProduct.liftAddHom
    { toFun x :=
        { toFun p := Φ.map (spanHom p) x
          map_zero' := by
            have : spanHom (0 : P) = 0 := by ext; simp
            rw [this, Φ.map_zero]
            rfl
          map_add' p q := by
            have : spanHom (p + q) = spanHom p + spanHom q := by ext; simp
            rw [this, Φ.map_add]
            rfl }
      map_zero' := by
        ext p
        exact map_zero (Φ.map (spanHom p)).hom
      map_add' x y := by
        ext p
        exact map_add (Φ.map (spanHom p)).hom x y }
    fun r x p ↦ by
      change Φ.map (spanHom p) (Φ.map (mulHom r) x) = Φ.map (spanHom (r • p)) x
      have : spanHom (r • p) = mulHom r ≫ spanHom p := by ext; simp
      rw [this, Φ.map_comp]
      rfl

lemma tensorSelfHom_tmul (P : ModuleCat.{u} R) (x : Φ.obj (ModuleCat.of R R)) (p : P) :
    letI := selfModule Φ
    tensorSelfHom Φ P (x ⊗ₜ[R] p) = Φ.map (spanHom p) x := rfl

/-- The map `Φ(R) ⊗ P ⟶ Φ(P)` is bijective if `P` is finitely generated and projective. -/
theorem tensorSelfHom_bijective (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P] :
    Function.Bijective (tensorSelfHom Φ P) := by
  let := selfModule Φ
  obtain ⟨n, a, b, hab⟩ := exists_sum_comp_eq_id P
  let p (i : Fin n) : P := (b i).hom (1 : R)
  have hb (i : Fin n) : b i = spanHom (p i) := by
    ext
    simp [p]
  have hp (x : P) : ∑ i, (a i).hom x • p i = x := by
    have := congrArg (fun f : P ⟶ P ↦ f.hom x) hab
    simp only [ModuleCat.hom_sum, ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.id_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simpa [hb] using this
  let inv : Φ.obj P →+ Φ.obj (ModuleCat.of R R) ⊗[R] P :=
    ∑ i, ((TensorProduct.mk R (Φ.obj (ModuleCat.of R R)) P).flip (p i)).toAddMonoidHom.comp
      (Φ.map (a i)).hom
  have hinv (y : Φ.obj P) : inv y = ∑ i, (Φ.map (a i) y : Φ.obj (ModuleCat.of R R)) ⊗ₜ[R] p i := by
    simp only [inv, AddMonoidHom.finsetSum_apply]
    rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun y ↦ ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add z z' h h' => rw [map_add, map_add, h, h']
    | tmul x q =>
      rw [tensorSelfHom_tmul, hinv]
      have h (i : Fin n) : (Φ.map (a i) (Φ.map (spanHom q) x) : Φ.obj (ModuleCat.of R R)) =
          (a i).hom q • x := by
        have : spanHom q ≫ a i = mulHom ((a i).hom q) := by
          ext
          simp
        change _ = Φ.map (mulHom ((a i).hom q)) x
        rw [← this, Φ.map_comp]
        rfl
      simp only [h, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hp]
  · rw [hinv, map_sum]
    simp only [tensorSelfHom_tmul, ← hb]
    have h : ∑ i, Φ.map (a i) ≫ Φ.map (b i) = 𝟙 (Φ.obj P) := by
      rw [← Φ.map_id, ← hab, Functor.map_sum]
      simp only [Functor.map_comp]
    refine Eq.trans ?_ (congrArg (fun f : Φ.obj P ⟶ Φ.obj P ↦ f.hom y) h)
    exact (AddCommGrpCat.hom_sum_apply Finset.univ (fun i ↦ Φ.map (a i) ≫ Φ.map (b i)) y).symm

/-- `Φ(R) ⊗ P ≅ Φ(P)` for an additive functor `Φ` from `R`-modules to abelian groups and a finitely
generated projective module `P`. -/
noncomputable def tensorSelfEquiv (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P] :
    letI := selfModule Φ
    Φ.obj (ModuleCat.of R R) ⊗[R] P ≃+ Φ.obj P :=
  letI := selfModule Φ
  AddEquiv.ofBijective (tensorSelfHom Φ P) (tensorSelfHom_bijective Φ P)

end ModuleCat
