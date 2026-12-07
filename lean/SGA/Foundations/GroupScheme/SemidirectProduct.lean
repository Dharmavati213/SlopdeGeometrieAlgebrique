/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import SGA.Foundations.GroupScheme.GroupFunctorAction

/-!
# Semidirect products of group objects

Let `C` be a category with finite products, `H` and `Q` group objects of `C`, and `a` an action
of the group functor of `Q` on the group functor of `H` by group automorphisms (SGA 3 I 2.3.5 a)).
The semidirect product of the two group functors (I 2.3.5 b)) is represented by the product
`H × Q`; SGA defines it this way for group objects in the text after I 2.3.7. SGA 3 XIX 1.4 uses
this group `H · Q` for a torus `Q`.

* `PresheafGroupAction.semidirectGrp a`: the group object `H ⋊ Q`; its underlying object is
  `H × Q`.
* `PresheafGroupAction.semidirectEquiv a X`: its points with values in `X` form the semidirect
  product of the points of `H` by the points of `Q`. The formulas: `fstMap_mul`, `sndMap_mul`.
* `semidirectInl`, `semidirectInr`, `semidirectProj`: the homomorphisms `H ⟶ H ⋊ Q`,
  `Q ⟶ H ⋊ Q` and `H ⋊ Q ⟶ Q`.
* `isMonHom_of_comp_mul`: a morphism of group objects which is multiplicative on points is a
  homomorphism.
-/

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A morphism of group objects which is multiplicative on points is a homomorphism. -/
lemma isMonHom_of_comp_mul {A B : C} [GrpObj A] [GrpObj B] (v : A ⟶ B)
    (h : ∀ ⦃T : C⦄ (x y : T ⟶ A), (x * y) ≫ v = (x ≫ v) * (y ≫ v)) : IsMonHom v := by
  refine ⟨?_, ?_⟩
  · have h1 := h (1 : 𝟙_ C ⟶ A) 1
    rw [_root_.mul_one] at h1
    have h2 : (1 : 𝟙_ C ⟶ A) ≫ v = 1 := left_eq_mul.mp h1
    rw [Hom.one_def, Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp,
      Category.id_comp] at h2
    exact h2
  · have h1 := h (fst A A) (snd A A)
    have h2 : fst A A * snd A A = μ[A] := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [h2] at h1
    rw [h1, Hom.mul_def, lift_fst_comp_snd_comp]

namespace PresheafGroupAction

variable {H Q : Grp C} (a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X))

/-- The action of a point `q` of `Q` on a point `h` of `H`, both with values in `X`. -/
def act {X : C} (q : X ⟶ Q.X) (h : X ⟶ H.X) : X ⟶ H.X := a.toMulAut (op X) q h

lemma comp_act {X Y : C} (f : Y ⟶ X) (q : X ⟶ Q.X) (h : X ⟶ H.X) :
    f ≫ a.act q h = a.act (f ≫ q) (f ≫ h) :=
  a.map_toMulAut f.op q h

lemma act_mul {X : C} (q : X ⟶ Q.X) (h h' : X ⟶ H.X) : a.act q (h * h') = a.act q h * a.act q h' :=
  map_mul (a.toMulAut (op X) q) h h'

lemma act_one {X : C} (q : X ⟶ Q.X) : a.act q (1 : X ⟶ H.X) = 1 :=
  map_one (a.toMulAut (op X) q)

lemma act_inv {X : C} (q : X ⟶ Q.X) (h : X ⟶ H.X) : a.act q h⁻¹ = (a.act q h)⁻¹ :=
  map_inv (a.toMulAut (op X) q) h

lemma one_act {X : C} (h : X ⟶ H.X) : a.act (1 : X ⟶ Q.X) h = h :=
  DFunLike.congr_fun (map_one (a.toMulAut (op X))) h

lemma mul_act {X : C} (q q' : X ⟶ Q.X) (h : X ⟶ H.X) : a.act (q * q') h = a.act q (a.act q' h) :=
  DFunLike.congr_fun (map_mul (a.toMulAut (op X)) q q') h

/-- The points of `H × Q` are the points of the semidirect product of the group functors. -/
def semidirectRepresentableBy : (a.semidirect ⋙ forget GrpCat).RepresentableBy (H.X ⊗ Q.X) where
  homEquiv {X} :=
    { toFun f := SemidirectProduct.mk (φ := a.toMulAut (op X)) (f ≫ fst H.X Q.X) (f ≫ snd H.X Q.X)
      invFun x := lift (SemidirectProduct.left (φ := a.toMulAut (op X)) x)
        (SemidirectProduct.right (φ := a.toMulAut (op X)) x)
      left_inv f := lift_comp_fst_snd f
      right_inv _ := SemidirectProduct.ext (lift_fst _ _) (lift_snd _ _) }
  homEquiv_comp _ _ := SemidirectProduct.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The semidirect product `H ⋊ Q` of group objects. The underlying object is `H × Q`; on points,
the multiplication is `(h, q) (h', q') = (h · q(h'), q q')`. -/
noncomputable def semidirectGrp : Grp C where
  X := H.X ⊗ Q.X
  grp := GrpObj.ofRepresentableBy _ a.semidirect a.semidirectRepresentableBy

/-- The first projection `H ⋊ Q ⟶ H` (not a homomorphism). -/
def fstMap : a.semidirectGrp.X ⟶ H.X := fst H.X Q.X

/-- The second projection `H ⋊ Q ⟶ Q`. -/
def sndMap : a.semidirectGrp.X ⟶ Q.X := snd H.X Q.X

/-- The point `(h, q)` of `H ⋊ Q`. -/
def liftMap {X : C} (h : X ⟶ H.X) (q : X ⟶ Q.X) : X ⟶ a.semidirectGrp.X := lift h q

/-- The points of `H ⋊ Q` with values in `X` form the semidirect product of the points of `H` by
the points of `Q`. -/
noncomputable def semidirectEquiv (X : C) : (X ⟶ a.semidirectGrp.X) ≃* a.semidirect.obj (op X) :=
  { a.semidirectRepresentableBy.homEquiv with
    map_mul' := ((yonedaGrpObjIsoOfRepresentableBy (H.X ⊗ Q.X) a.semidirect
      a.semidirectRepresentableBy).hom.app (op X)).hom.map_mul }

variable {a}

@[reassoc (attr := simp)]
lemma liftMap_fstMap {X : C} (h : X ⟶ H.X) (q : X ⟶ Q.X) : a.liftMap h q ≫ a.fstMap = h :=
  lift_fst h q

@[reassoc (attr := simp)]
lemma liftMap_sndMap {X : C} (h : X ⟶ H.X) (q : X ⟶ Q.X) : a.liftMap h q ≫ a.sndMap = q :=
  lift_snd h q

/-- Two points of `H ⋊ Q` with the same coordinates are equal. -/
lemma semidirect_hom_ext {X : C} {f g : X ⟶ a.semidirectGrp.X} (h₁ : f ≫ a.fstMap = g ≫ a.fstMap)
    (h₂ : f ≫ a.sndMap = g ≫ a.sndMap) : f = g :=
  CartesianMonoidalCategory.hom_ext _ _ h₁ h₂

/-- The first coordinate of a product: `(h, q) (h', q') = (h · q(h'), q q')`. -/
lemma fstMap_mul {X : C} (f g : X ⟶ a.semidirectGrp.X) :
    (f * g) ≫ a.fstMap = (f ≫ a.fstMap) * a.act (f ≫ a.sndMap) (g ≫ a.fstMap) :=
  congrArg (SemidirectProduct.left (φ := a.toMulAut (op X))) (map_mul (a.semidirectEquiv X) f g)

/-- The second coordinate of a product. -/
lemma sndMap_mul {X : C} (f g : X ⟶ a.semidirectGrp.X) :
    (f * g) ≫ a.sndMap = (f ≫ a.sndMap) * (g ≫ a.sndMap) :=
  congrArg (SemidirectProduct.right (φ := a.toMulAut (op X))) (map_mul (a.semidirectEquiv X) f g)

lemma fstMap_one {X : C} : (1 : X ⟶ a.semidirectGrp.X) ≫ a.fstMap = 1 :=
  congrArg (SemidirectProduct.left (φ := a.toMulAut (op X))) (map_one (a.semidirectEquiv X))

lemma sndMap_one {X : C} : (1 : X ⟶ a.semidirectGrp.X) ≫ a.sndMap = 1 :=
  congrArg (SemidirectProduct.right (φ := a.toMulAut (op X))) (map_one (a.semidirectEquiv X))

variable (a)

/-- The map `h ↦ (h, 1)`. -/
noncomputable def inlMap : H.X ⟶ a.semidirectGrp.X := a.liftMap (𝟙 H.X) (toUnit H.X ≫ η[Q.X])

/-- The map `q ↦ (1, q)`. -/
noncomputable def inrMap : Q.X ⟶ a.semidirectGrp.X := a.liftMap (toUnit Q.X ≫ η[H.X]) (𝟙 Q.X)

variable {a}

@[reassoc (attr := simp)]
lemma inlMap_fstMap : a.inlMap ≫ a.fstMap = 𝟙 H.X := liftMap_fstMap _ _

@[reassoc (attr := simp)]
lemma inrMap_sndMap : a.inrMap ≫ a.sndMap = 𝟙 Q.X := liftMap_sndMap _ _

lemma comp_inlMap_sndMap {X : C} (h : X ⟶ H.X) : h ≫ a.inlMap ≫ a.sndMap = 1 := by
  rw [inlMap, liftMap_sndMap, ← Category.assoc, toUnit_unique (h ≫ toUnit H.X) (toUnit X)]
  rfl

lemma comp_inrMap_fstMap {X : C} (q : X ⟶ Q.X) : q ≫ a.inrMap ≫ a.fstMap = 1 := by
  rw [inrMap, liftMap_fstMap, ← Category.assoc, toUnit_unique (q ≫ toUnit Q.X) (toUnit X)]
  rfl

lemma comp_inlMap_mul {X : C} (h h' : X ⟶ H.X) :
    (h * h') ≫ a.inlMap = (h ≫ a.inlMap) * (h' ≫ a.inlMap) := by
  refine semidirect_hom_ext ?_ ?_
  · simp only [fstMap_mul, Category.assoc, comp_inlMap_sndMap, inlMap_fstMap, Category.comp_id,
      one_act]
  · simp only [sndMap_mul, Category.assoc, comp_inlMap_sndMap, _root_.mul_one]

lemma comp_inrMap_mul {X : C} (q q' : X ⟶ Q.X) :
    (q * q') ≫ a.inrMap = (q ≫ a.inrMap) * (q' ≫ a.inrMap) := by
  refine semidirect_hom_ext ?_ ?_
  · simp only [fstMap_mul, Category.assoc, comp_inrMap_fstMap, inrMap_sndMap, Category.comp_id,
      act_one, _root_.mul_one]
  · simp only [sndMap_mul, Category.assoc, inrMap_sndMap, Category.comp_id]

instance : IsMonHom a.inlMap := isMonHom_of_comp_mul _ fun _ ↦ comp_inlMap_mul

instance : IsMonHom a.inrMap := isMonHom_of_comp_mul _ fun _ ↦ comp_inrMap_mul

instance : IsMonHom a.sndMap := isMonHom_of_comp_mul _ fun _ ↦ sndMap_mul

variable (a)

/-- The homomorphism `H ⟶ H ⋊ Q`, `h ↦ (h, 1)`. -/
noncomputable def semidirectInl : H ⟶ a.semidirectGrp := Grp.homMk a.inlMap

/-- The homomorphism `Q ⟶ H ⋊ Q`, `q ↦ (1, q)`. -/
noncomputable def semidirectInr : Q ⟶ a.semidirectGrp := Grp.homMk a.inrMap

/-- The homomorphism `H ⋊ Q ⟶ Q`, `(h, q) ↦ q`. -/
noncomputable def semidirectProj : a.semidirectGrp ⟶ Q := Grp.homMk a.sndMap

lemma semidirectInl_hom : (a.semidirectInl).hom.hom = a.inlMap := rfl

lemma semidirectInr_hom : (a.semidirectInr).hom.hom = a.inrMap := rfl

lemma semidirectProj_hom : (a.semidirectProj).hom.hom = a.sndMap := rfl

variable {a}

/-- Every point of `H ⋊ Q` is `(h, 1) (1, q)`. -/
lemma eq_inlMap_mul_inrMap {X : C} (f : X ⟶ a.semidirectGrp.X) :
    f = (f ≫ a.fstMap ≫ a.inlMap) * (f ≫ a.sndMap ≫ a.inrMap) := by
  refine semidirect_hom_ext ?_ ?_
  · simp only [fstMap_mul, Category.assoc, inlMap_fstMap, comp_inlMap_sndMap, comp_inrMap_fstMap,
      Category.comp_id, MonObj.comp_one, act_one, _root_.mul_one]
  · simp only [sndMap_mul, Category.assoc, comp_inlMap_sndMap, inrMap_sndMap, Category.comp_id,
      MonObj.comp_one, _root_.one_mul]

/-- `(1, q) (h, 1) (1, q)⁻¹ = (q(h), 1)`. -/
lemma inrMap_mul_inlMap_mul_inv {X : C} (q : X ⟶ Q.X) (h : X ⟶ H.X) :
    (q ≫ a.inrMap) * (h ≫ a.inlMap) * (q ≫ a.inrMap)⁻¹ = a.act q h ≫ a.inlMap := by
  have hinv : (q ≫ a.inrMap)⁻¹ = q⁻¹ ≫ a.inrMap := (GrpObj.inv_comp q a.inrMap).symm
  refine semidirect_hom_ext ?_ ?_
  · simp only [hinv, fstMap_mul, sndMap_mul, Category.assoc, comp_inrMap_fstMap, comp_inlMap_sndMap,
      inlMap_fstMap, inrMap_sndMap, Category.comp_id, act_one, _root_.mul_one, _root_.one_mul]
  · simp only [hinv, sndMap_mul, Category.assoc, comp_inlMap_sndMap, inrMap_sndMap,
      Category.comp_id, _root_.mul_one, mul_inv_cancel]

variable (a)

/-- The point `h` of `H` over `X` is invariant: `q(h) = h` for every point `q` of `Q` over every
`Z ⟶ X`. -/
def IsInvariant {X : C} (h : X ⟶ H.X) : Prop :=
  ∀ ⦃Z : C⦄ (f : Z ⟶ X) (q : Z ⟶ Q.X), a.act q (f ≫ h) = f ≫ h

variable {a}

lemma IsInvariant.mul {X : C} {h h' : X ⟶ H.X} (hh : a.IsInvariant h) (hh' : a.IsInvariant h') :
    a.IsInvariant (h * h') := fun Z f q ↦ by
  rw [MonObj.comp_mul, act_mul, hh f q, hh' f q]

lemma isInvariant_one {X : C} : a.IsInvariant (1 : X ⟶ H.X) := fun Z f q ↦ by
  rw [MonObj.comp_one, act_one]

lemma IsInvariant.inv {X : C} {h : X ⟶ H.X} (hh : a.IsInvariant h) : a.IsInvariant h⁻¹ :=
  fun Z f q ↦ by rw [GrpObj.comp_inv, act_inv, hh f q]

lemma IsInvariant.comp {X Y : C} {h : X ⟶ H.X} (hh : a.IsInvariant h) (g : Y ⟶ X) :
    a.IsInvariant (g ≫ h) := fun Z f q ↦ by
  rw [← Category.assoc]
  exact hh _ q

variable (a)

/-- The subgroup functor of invariants `H^Q` (SGA 3 I 2.3.2). -/
def invariants : SubgroupFunctor (yonedaGrpObj H.X) where
  obj U :=
    { carrier := {h | a.IsInvariant (X := U.unop) h}
      mul_mem' := fun hh hh' ↦ hh.mul hh'
      one_mem' := isInvariant_one
      inv_mem' := fun hh ↦ hh.inv }
  map_mem g _ hh := hh.comp g.unop

variable {a}

lemma mem_invariants_iff {X : C} (h : X ⟶ H.X) : h ∈ a.invariants.obj (op X) ↔ a.IsInvariant h :=
  Iff.rfl

/-- An invariant point `h` of `H` gives a point `(h, 1)` of `H ⋊ Q` which commutes with `Q`. -/
lemma IsInvariant.commute_inrMap {X : C} {h : X ⟶ H.X} (hh : a.IsInvariant h) {Z : C}
    (f : Z ⟶ X) (q : Z ⟶ Q.X) : Commute (f ≫ h ≫ a.inlMap) (q ≫ a.inrMap) := by
  have h1 := inrMap_mul_inlMap_mul_inv q (f ≫ h) (a := a)
  rw [hh f q, mul_inv_eq_iff_eq_mul] at h1
  rw [← Category.assoc]
  exact h1.symm

/-- A point `(h, p)` of `H ⋊ Q` which commutes with `Q` has an invariant first coordinate `h`. -/
lemma isInvariant_fstMap {X : C} {g : X ⟶ a.semidirectGrp.X}
    (hg : ∀ ⦃Z : C⦄ (f : Z ⟶ X) (q : Z ⟶ Q.X), Commute (f ≫ g) (q ≫ a.inrMap)) :
    a.IsInvariant (g ≫ a.fstMap) := fun Z f q ↦ by
  have h1 := congrArg (· ≫ a.fstMap) (hg f q).eq
  simp only [fstMap_mul, Category.assoc, comp_inrMap_fstMap, inrMap_sndMap, Category.comp_id,
    act_one, _root_.mul_one, _root_.one_mul] at h1
  exact h1.symm

end PresheafGroupAction

end CategoryTheory
