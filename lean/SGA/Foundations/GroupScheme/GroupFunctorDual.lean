/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The dual of a group functor

Let `G` be a presheaf of groups and `I` a presheaf of commutative groups on a category `C`.

* `dualGroup G I`: the presheaf of commutative groups `D(G) = Hom_gr(G, I)`, whose sections over `S`
  are the homomorphisms `G_S ⟶ I_S` of presheaves of groups over `S`.
* `bidualHom G I`: the canonical homomorphism `G ⟶ D(D(G))`.
* `IsReflexive G I`: `G` is reflexive if this homomorphism is an isomorphism.
* `GroupPairing G G' I`: the bimultiplicative maps `G × G' ⟶ I`. They are the homomorphisms
  `G ⟶ D(G')`, and also the homomorphisms `G' ⟶ D(G)`.

## References

* SGA 3, Exposé VIII, 1.0.
-/

universe w₁ w₂ w₃ v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section Dual

variable (G : Cᵒᵖ ⥤ GrpCat.{w₁}) (I : Cᵒᵖ ⥤ CommGrpCat.{w₂})

/-- The group of homomorphisms `G_S ⟶ I_S` of presheaves of groups over `S`: the families of
homomorphisms `G(T) → I(T)`, for all `T` over `S`, compatible with restriction. -/
def dualSubgroup (S : Cᵒᵖ) : Subgroup (∀ (T : Cᵒᵖ) (_ : S ⟶ T), G.obj T →* I.obj T) where
  carrier := {φ | ∀ ⦃T T' : Cᵒᵖ⦄ (f : S ⟶ T) (h : T ⟶ T') (x : G.obj T),
    (I.map h).hom (φ T f x) = φ T' (f ≫ h) ((G.map h).hom x)}
  one_mem' _ _ _ h _ := map_one (I.map h).hom
  mul_mem' hφ hψ _ _ f h x :=
    (map_mul (I.map h).hom _ _).trans (congrArg₂ _ (hφ f h x) (hψ f h x))
  inv_mem' hφ _ _ f h x := (map_inv (I.map h).hom _).trans (congrArg _ (hφ f h x))

variable {G I}

namespace dualSubgroup

variable {S : Cᵒᵖ}

lemma map_apply (φ : dualSubgroup G I S) {T T' : Cᵒᵖ} (f : S ⟶ T) (h : T ⟶ T') (x : G.obj T) :
    (I.map h).hom (φ.1 T f x) = φ.1 T' (f ≫ h) ((G.map h).hom x) := φ.2 f h x

@[ext]
lemma ext {φ ψ : dualSubgroup G I S} (h : ∀ T (f : S ⟶ T) x, φ.1 T f x = ψ.1 T f x) : φ = ψ :=
  Subtype.ext (funext fun T ↦ funext fun f ↦ MonoidHom.ext fun x ↦ h T f x)

/-- Restriction along a map. -/
def restrict {S' : Cᵒᵖ} (g : S ⟶ S') : dualSubgroup G I S →* dualSubgroup G I S' where
  toFun φ := ⟨fun T f ↦ φ.1 T (g ≫ f), fun T T' f h x ↦ by
    refine (map_apply φ (g ≫ f) h x).trans ?_
    rw [Category.assoc]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma restrict_apply {S' : Cᵒᵖ} (g : S ⟶ S') (φ : dualSubgroup G I S) {T : Cᵒᵖ} (f : S' ⟶ T)
    (x : G.obj T) : (restrict g φ).1 T f x = φ.1 T (g ≫ f) x := rfl

end dualSubgroup

variable (G I)

/-- The dual `D(G) = Hom_gr(G, I)` of a presheaf of groups `G`, for a presheaf of commutative groups
`I` (SGA 3 VIII 1.0). -/
def dualGroup : Cᵒᵖ ⥤ CommGrpCat.{max u v w₁ w₂} where
  obj S := CommGrpCat.of (dualSubgroup G I S)
  map g := CommGrpCat.ofHom (dualSubgroup.restrict g)
  map_id S := CommGrpCat.hom_ext <| MonoidHom.ext fun φ ↦ dualSubgroup.ext fun T f x ↦ by
    change φ.1 T (𝟙 S ≫ f) x = φ.1 T f x
    rw [Category.id_comp]
  map_comp g g' := CommGrpCat.hom_ext <| MonoidHom.ext fun φ ↦ dualSubgroup.ext fun T f x ↦ by
    change φ.1 T ((g ≫ g') ≫ f) x = φ.1 T (g ≫ g' ≫ f) x
    rw [Category.assoc]

/-- The presheaf of groups underlying `D(G)`. -/
abbrev dualGroup' : Cᵒᵖ ⥤ GrpCat.{max u v w₁ w₂} := dualGroup G I ⋙ forget₂ CommGrpCat GrpCat

/-- The canonical homomorphism `G ⟶ D(D(G))`, on sections over `S`. -/
def bidualHom (S : Cᵒᵖ) : G.obj S →* dualSubgroup (dualGroup' G I) I S where
  toFun x := ⟨fun T f ↦
    { toFun := fun φ : dualSubgroup G I T ↦ φ.1 T (𝟙 T) ((G.map f).hom x)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }, fun T T' f h φ ↦ by
    refine (dualSubgroup.map_apply (show dualSubgroup G I T from φ) (𝟙 T) h _).trans ?_
    change (show dualSubgroup G I T from φ).1 T' (𝟙 T ≫ h) _ =
      (show dualSubgroup G I T from φ).1 T' (h ≫ 𝟙 T') _
    rw [Category.id_comp, Category.comp_id, G.map_comp]
    rfl⟩
  map_one' := dualSubgroup.ext fun T f φ ↦ by
    change (show dualSubgroup G I T from φ).1 T (𝟙 T) _ = 1
    rw [map_one, map_one]
  map_mul' x y := dualSubgroup.ext fun T f φ ↦ by
    change (show dualSubgroup G I T from φ).1 T (𝟙 T) _ = _
    rw [map_mul, map_mul]
    rfl

lemma bidualHom_apply {S T : Cᵒᵖ} (x : G.obj S) (f : S ⟶ T) (φ : dualSubgroup G I T) :
    (bidualHom G I S x).1 T f φ = φ.1 T (𝟙 T) ((G.map f).hom x) := rfl

/-- The presheaf of groups `G` is reflexive with respect to `I` if the canonical homomorphism from
`G` to `D(D(G))` is an isomorphism (SGA 3 VIII 1.0). -/
def IsReflexive : Prop := ∀ S : Cᵒᵖ, Function.Bijective (bidualHom G I S)

variable {G I} in
/-- A reflexive presheaf of groups is commutative. -/
lemma IsReflexive.mul_comm (h : IsReflexive G I) {S : Cᵒᵖ} (x y : G.obj S) : x * y = y * x :=
  (h S).1 (by rw [map_mul, map_mul, _root_.mul_comm])

end Dual

section Pairing

variable (G : Cᵒᵖ ⥤ GrpCat.{w₁}) (G' : Cᵒᵖ ⥤ GrpCat.{w₃}) (I : Cᵒᵖ ⥤ CommGrpCat.{w₂})

/-- A pairing of two presheaves of groups `G` and `G'` with values in `I`: a family of
bimultiplicative maps `G(S) × G'(S) → I(S)`, compatible with restriction. -/
@[ext]
structure GroupPairing where
  /-- The bimultiplicative map over `S`. -/
  toHom (S : Cᵒᵖ) : G.obj S →* G'.obj S →* I.obj S
  map_toHom {S T : Cᵒᵖ} (f : S ⟶ T) (x : G.obj S) (y : G'.obj S) :
    (I.map f).hom (toHom S x y) = toHom T ((G.map f).hom x) ((G'.map f).hom y)

namespace GroupPairing

variable {G G' I} (p : GroupPairing G G' I)

/-- The pairing with the two factors exchanged. -/
def symm : GroupPairing G' G I where
  toHom S := (p.toHom S).flip
  map_toHom f x y := p.map_toHom f y x

/-- The homomorphism `G ⟶ D(G')` defined by a pairing, on sections over `S`. -/
def left (S : Cᵒᵖ) : G.obj S →* dualSubgroup G' I S where
  toFun x := ⟨fun T f ↦ p.toHom T ((G.map f).hom x), fun T T' f h y ↦ by
    dsimp only
    rw [p.map_toHom, Functor.map_comp]
    rfl⟩
  map_one' := dualSubgroup.ext fun T f y ↦ by
    change p.toHom T ((G.map f).hom 1) y = 1
    rw [map_one, map_one]
    rfl
  map_mul' x x' := dualSubgroup.ext fun T f y ↦ by
    change p.toHom T ((G.map f).hom (x * x')) y = _
    rw [map_mul, map_mul]
    rfl

lemma left_apply {S T : Cᵒᵖ} (x : G.obj S) (f : S ⟶ T) (y : G'.obj T) :
    (p.left S x).1 T f y = p.toHom T ((G.map f).hom x) y := rfl

/-- The homomorphisms defined by a pairing are compatible with restriction. -/
lemma restrict_left {S S' : Cᵒᵖ} (g : S ⟶ S') (x : G.obj S) :
    dualSubgroup.restrict g (p.left S x) = p.left S' ((G.map g).hom x) :=
  dualSubgroup.ext fun T f y ↦ by
    change p.toHom T ((G.map (g ≫ f)).hom x) y = p.toHom T ((G.map f).hom ((G.map g).hom x)) y
    rw [Functor.map_comp]
    rfl

/-- A pairing is the same thing as a homomorphism `G ⟶ D(G')` (SGA 3 VIII 1.0, formula (xx)). -/
def equiv : GroupPairing G G' I ≃
    {φ : ∀ S, G.obj S →* dualSubgroup G' I S // ∀ ⦃S S' : Cᵒᵖ⦄ (g : S ⟶ S') (x : G.obj S),
      dualSubgroup.restrict g (φ S x) = φ S' ((G.map g).hom x)} where
  toFun p := ⟨p.left, fun _ _ g x ↦ p.restrict_left g x⟩
  invFun φ :=
    { toHom S :=
        { toFun x := (φ.1 S x).1 S (𝟙 S)
          map_one' := by rw [map_one]; rfl
          map_mul' x x' := by rw [map_mul]; rfl }
      map_toHom {S T} f x y := by
        refine (dualSubgroup.map_apply (φ.1 S x) (𝟙 S) f y).trans ?_
        change _ = (φ.1 T ((G.map f).hom x)).1 T (𝟙 T) ((G'.map f).hom y)
        rw [← φ.2 f x, dualSubgroup.restrict_apply, Category.id_comp, Category.comp_id] }
  left_inv p := by
    refine GroupPairing.ext (funext fun S ↦ MonoidHom.ext fun x ↦ MonoidHom.ext fun y ↦ ?_)
    change p.toHom S ((G.map (𝟙 S)).hom x) y = _
    rw [G.map_id]
    rfl
  right_inv φ := by
    refine Subtype.ext (funext fun S ↦ MonoidHom.ext fun x ↦ dualSubgroup.ext fun T f y ↦ ?_)
    change (φ.1 T ((G.map f).hom x)).1 T (𝟙 T) y = (φ.1 S x).1 T f y
    rw [← φ.2 f x, dualSubgroup.restrict_apply, Category.comp_id]

/-- A pairing for which both homomorphisms `G ⟶ D(G')` and `G' ⟶ D(G)` are isomorphisms. -/
def IsPerfect : Prop :=
  (∀ S, Function.Bijective (p.left S)) ∧ ∀ S, Function.Bijective (p.symm.left S)

lemma IsPerfect.symm {p : GroupPairing G G' I} (h : p.IsPerfect) : p.symm.IsPerfect := ⟨h.2, h.1⟩

/-- If a pairing of `G` and `G'` is perfect, then `G` is reflexive. -/
lemma IsPerfect.isReflexive {p : GroupPairing G G' I} (h : p.IsPerfect) : IsReflexive G I := by
  intro S
  -- the map `D(D(G)) → D(G')` given by composition with the isomorphism `G' → D(G)`
  let r : dualSubgroup (dualGroup' G I) I S → dualSubgroup G' I S := fun ψ ↦
    ⟨fun T f ↦ (ψ.1 T f).comp (p.symm.left T), fun T T' f i y ↦ by
      refine (dualSubgroup.map_apply ψ f i (p.symm.left T y)).trans ?_
      exact congrArg (ψ.1 T' (f ≫ i)) (p.symm.restrict_left i y)⟩
  have hr : Function.Injective r := by
    intro ψ ψ' hψ
    refine dualSubgroup.ext fun T f φ ↦ ?_
    obtain ⟨y, hy⟩ := (h.2 T).2 (show dualSubgroup G I T from φ)
    have e := congr(($hψ).1 T f y)
    change ψ.1 T f (p.symm.left T y) = ψ'.1 T f (p.symm.left T y) at e
    rwa [hy] at e
  have hrb (x : G.obj S) : r (bidualHom G I S x) = p.left S x := by
    refine dualSubgroup.ext fun T f y ↦ ?_
    change p.toHom T ((G.map f).hom x) ((G'.map (𝟙 T)).hom y) = p.toHom T ((G.map f).hom x) y
    rw [G'.map_id]
    rfl
  constructor
  · intro x x' hx
    refine (h.1 S).1 ?_
    rw [← hrb, ← hrb, hx]
  · intro ψ
    obtain ⟨x, hx⟩ := (h.1 S).2 (r ψ)
    exact ⟨x, hr ((hrb x).trans hx)⟩

end GroupPairing

end Pairing

section BaseChange

variable (G : Cᵒᵖ ⥤ GrpCat.{w₁}) (I : Cᵒᵖ ⥤ CommGrpCat.{w₂}) (X : C)

/-- The formation of `D(G)` commutes with extension of the base (SGA 3 VIII 1.0.3). -/
def dualSubgroupOverEquiv (U : (Over X)ᵒᵖ) :
    dualSubgroup ((Over.forget X).op ⋙ G) ((Over.forget X).op ⋙ I) U ≃*
      dualSubgroup G I (op U.unop.left) where
  toFun φ := ⟨fun T f ↦ φ.1 (op (Over.mk (f.unop ≫ U.unop.hom)))
      (Over.homMk f.unop : Over.mk (f.unop ≫ U.unop.hom) ⟶ U.unop).op, fun T T' f h x ↦ by
    have e := dualSubgroup.map_apply φ
      (Over.homMk f.unop : Over.mk (f.unop ≫ U.unop.hom) ⟶ U.unop).op
      (Over.homMk h.unop : Over.mk ((f ≫ h).unop ≫ U.unop.hom) ⟶
        Over.mk (f.unop ≫ U.unop.hom)).op x
    exact e⟩
  invFun φ := ⟨fun T f ↦ φ.1 (op T.unop.left) f.unop.left.op, fun T T' f h x ↦
    dualSubgroup.map_apply φ f.unop.left.op h.unop.left.op x⟩
  left_inv φ := dualSubgroup.ext fun T f x ↦ by
    let V : Over X := Over.mk (f.unop.left ≫ U.unop.hom)
    let i : V ⟶ U.unop := Over.homMk f.unop.left
    let k : T.unop ⟶ V := Over.homMk (𝟙 T.unop.left) (by
      change 𝟙 _ ≫ f.unop.left ≫ U.unop.hom = T.unop.hom
      rw [Category.id_comp]
      exact Over.w f.unop)
    have hk : i.op ≫ k.op = f := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Category.id_comp _))
    have e := dualSubgroup.map_apply φ i.op k.op x
    rw [hk] at e
    have h₁ (y : I.obj (op T.unop.left)) : (I.map (𝟙 (op T.unop.left))).hom y = y := by
      rw [I.map_id]
      rfl
    have h₂ (y : G.obj (op T.unop.left)) : (G.map (𝟙 (op T.unop.left))).hom y = y := by
      rw [G.map_id]
      rfl
    exact ((h₁ _).symm.trans e).trans (congrArg (φ.1 T f) (h₂ x))
  right_inv _ := rfl
  map_mul' _ _ := rfl

end BaseChange

end CategoryTheory
