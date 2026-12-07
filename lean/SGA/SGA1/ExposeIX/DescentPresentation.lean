/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.DescentGroup
import SGA.SGA1.ExposeIX.FundamentalGroupDescent

/-!
# SGA 1, IX.5.1 for abstract multi-Galois categories

SGA remarks that its computation of `π₁(S)` "is in fact valid in the general framework of
multi-Galois categories". This file proves it there; `DescentPresentationScheme` deduces the
statement for schemes.

Let `D` be a descent diagram `C' ⇉ C'' ⇶ C'''` (`DescentDiagram`), with families of functors
`F'`, `F''`, `F'''` to finite sets indexed by sets `E'`, `E''`, `E'''` (the fibre functors at one
geometric point of every component), and "classes of paths" `PathData`. Let `C` be a Galois
category with a functor `H : C ⥤ C'` and descent data such that the comparison functor
`C ⥤ D.Datum` is full and essentially surjective. Then the automorphism group of the fibre functor
`H ⋙ F' s₀` is the group of Galois type with generators the `Aut (F' s')` and elements `g_{s''}`,
and SGA's relations a), b), c): `isGaloisTypeCompletion_descentHom`.

The proof is SGA's. The category of finite sets with the action of the group is equivalent to the
category of objects of `C'` with descent data. Precisely:

* `exists_datum`: a family of finite `Aut (F' s')`-sets `T s'` with bijections
  `T (q₁ s'') ≃ T (q₂ s'')` satisfying a) and c) comes from an object with a descent datum;
* `exists_datum_hom`: the same for morphisms;
* hence the image of the group is dense in `Aut (H ⋙ F' s₀)` (it acts transitively on the fibres
  of connected objects), and every finite quotient of the group is seen by `Aut (H ⋙ F' s₀)`.

That `C'`, `C''` and `C'''` are multi-Galois categories is used in the weaker form
`IsMultiFiber` (for `C'`), `IsFullFiber` (for `C''`) and `IsFaithfulFiber` (for `C'''`).
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w t₁ t₂ t₃

namespace SGA.SGA1.ExposeIX

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits PreGaloisCategory

section Fiber

variable {C : Type u₁} [Category.{v₁} C] {E : Type t₁} (F : E → C ⥤ FintypeCat.{w})

/-- A family of functors to finite sets is jointly faithful. -/
structure IsFaithfulFiber : Prop where
  faithful {Y Z : C} {f g : Y ⟶ Z} : (∀ s, (F s).map f = (F s).map g) → f = g

/-- A family of functors `F s` to finite sets is jointly faithful, and full on families of
`Aut (F s)`-equivariant maps. -/
structure IsFullFiber : Prop extends IsFaithfulFiber F where
  full {Y Z : C} (h : ∀ s, (F s).obj Y → (F s).obj Z) :
    (∀ s (σ : Aut (F s)) (y : (F s).obj Y), h s (σ • y) = σ • h s y) →
      ∃ f : Y ⟶ Z, ∀ s y, (F s).map f y = h s y

/-- A family of functors `F s` to finite sets defines an equivalence of `C` with the category of
families of finite sets with continuous actions of the groups `Aut (F s)`: `C` is a multi-Galois
category with fundamental groups `Aut (F s)` (V.9). -/
structure IsMultiFiber : Prop extends IsFullFiber F where
  essSurj (T : E → Type w) [∀ s, Finite (T s)] [∀ s, MulAction (Aut (F s)) (T s)] :
    (∀ s (x : T s), IsOpen (MulAction.stabilizer (Aut (F s)) x : Set (Aut (F s)))) →
      ∃ (Y : C) (e : ∀ s, (F s).obj Y ≃ T s), ∀ s (σ : Aut (F s)) y, e s (σ • y) = σ • e s y

end Fiber

namespace DescentDiagram

variable {C' : Type u₂} [Category.{v₂} C'] {C'' : Type u₃} [Category.{v₃} C'']
  {C''' : Type u₄} [Category.{v₄} C'''] (D : DescentDiagram C' C'' C''')
  {E' : Type t₁} {E'' : Type t₂} {E''' : Type t₃} (F' : E' → C' ⥤ FintypeCat.{w})
  (F'' : E'' → C'' ⥤ FintypeCat.{w}) (F''' : E''' → C''' ⥤ FintypeCat.{w})

/-- IX.5: the simplicial maps between the sets of components, and the chosen classes of paths
`F''_{s''} ∘ p_i^* ≅ F'_{q_i(s'')}`, `F'''_{s'''} ∘ p_{ij}^* ≅ F''_{q_{ij}(s''')}`. -/
structure PathData where
  /-- the map `π₀(S'') → π₀(S')` of the first projection -/
  q₁ : E'' → E'
  /-- the map `π₀(S'') → π₀(S')` of the second projection -/
  q₂ : E'' → E'
  /-- the map `π₀(S''') → π₀(S'')` of the projection to the factors `1, 2` -/
  q₂₁ : E''' → E''
  /-- the map `π₀(S''') → π₀(S'')` of the projection to the factors `2, 3` -/
  q₃₂ : E''' → E''
  /-- the map `π₀(S''') → π₀(S'')` of the projection to the factors `1, 3` -/
  q₃₁ : E''' → E''
  h₁ (t : E''') : q₁ (q₂₁ t) = q₁ (q₃₁ t)
  h₂ (t : E''') : q₂ (q₂₁ t) = q₁ (q₃₂ t)
  h₃ (t : E''') : q₂ (q₃₁ t) = q₂ (q₃₂ t)
  /-- the class of paths `F''_{s''} ∘ p₁^* ≅ F'_{q₁(s'')}` -/
  d₁ (k : E'') : D.p₁ ⋙ F'' k ≅ F' (q₁ k)
  /-- the class of paths `F''_{s''} ∘ p₂^* ≅ F'_{q₂(s'')}` -/
  d₂ (k : E'') : D.p₂ ⋙ F'' k ≅ F' (q₂ k)
  /-- the class of paths `F'''_{s'''} ∘ p₂₁^* ≅ F''_{q₂₁(s''')}` -/
  d₂₁ (t : E''') : D.p₂₁ ⋙ F''' t ≅ F'' (q₂₁ t)
  /-- the class of paths `F'''_{s'''} ∘ p₃₂^* ≅ F''_{q₃₂(s''')}` -/
  d₃₂ (t : E''') : D.p₃₂ ⋙ F''' t ≅ F'' (q₃₂ t)
  /-- the class of paths `F'''_{s'''} ∘ p₃₁^* ≅ F''_{q₃₁(s''')}` -/
  d₃₁ (t : E''') : D.p₃₁ ⋙ F''' t ≅ F'' (q₃₁ t)

namespace PathData

variable {D F' F'' F'''} (P : D.PathData F' F'' F''')

/-- The homomorphism `q₁^{s''}` of IX.5 (2). -/
def f₁ (k : E'') : Aut (F'' k) →* Aut (F' (P.q₁ k)) :=
  (P.d₁ k).conjAut.toMonoidHom.comp (autMap D.p₁ (F'' k))

/-- The homomorphism `q₂^{s''}` of IX.5 (2). -/
def f₂ (k : E'') : Aut (F'' k) →* Aut (F' (P.q₂ k)) :=
  (P.d₂ k).conjAut.toMonoidHom.comp (autMap D.p₂ (F'' k))

lemma f₁_smul (k : E'') (σ : Aut (F'' k)) {Y : C'} (z : (F'' k).obj (D.p₁.obj Y)) :
    P.f₁ k σ • (P.d₁ k).hom.app Y z = (P.d₁ k).hom.app Y (σ • z) := by
  change (P.f₁ k σ).hom.app Y ((P.d₁ k).hom.app Y z) = _
  simp [f₁, Iso.conjAut_hom, Iso.conj_apply, mulAction_def]

lemma f₂_smul (k : E'') (σ : Aut (F'' k)) {Y : C'} (z : (F'' k).obj (D.p₂.obj Y)) :
    P.f₂ k σ • (P.d₂ k).hom.app Y z = (P.d₂ k).hom.app Y (σ • z) := by
  change (P.f₂ k σ).hom.app Y ((P.d₂ k).hom.app Y z) = _
  simp [f₂, Iso.conjAut_hom, Iso.conj_apply, mulAction_def]

/-- The comparison of the two classes of paths from `s'''` to the component of its first projection
to `S'`, through the factors `1, 2` and `1, 3`. -/
def α₁ (t : E''') : F' (P.q₁ (P.q₂₁ t)) ≅ F' (P.q₁ (P.q₃₁ t)) :=
  (P.d₁ (P.q₂₁ t)).symm ≪≫ isoWhiskerLeft D.p₁ (P.d₂₁ t).symm ≪≫
    (associator D.p₁ D.p₂₁ (F''' t)).symm ≪≫ isoWhiskerRight D.e₁ (F''' t) ≪≫
      associator D.p₁ D.p₃₁ (F''' t) ≪≫ isoWhiskerLeft D.p₁ (P.d₃₁ t) ≪≫ P.d₁ (P.q₃₁ t)

/-- The comparison of the two classes of paths from `s'''` to the component of its second
projection to `S'`, through the factors `1, 2` and `2, 3`. -/
def α₂ (t : E''') : F' (P.q₂ (P.q₂₁ t)) ≅ F' (P.q₁ (P.q₃₂ t)) :=
  (P.d₂ (P.q₂₁ t)).symm ≪≫ isoWhiskerLeft D.p₂ (P.d₂₁ t).symm ≪≫
    (associator D.p₂ D.p₂₁ (F''' t)).symm ≪≫ isoWhiskerRight D.e₂ (F''' t) ≪≫
      associator D.p₁ D.p₃₂ (F''' t) ≪≫ isoWhiskerLeft D.p₁ (P.d₃₂ t) ≪≫ P.d₁ (P.q₃₂ t)

/-- The comparison of the two classes of paths from `s'''` to the component of its third projection
to `S'`, through the factors `1, 3` and `2, 3`. -/
def α₃ (t : E''') : F' (P.q₂ (P.q₃₁ t)) ≅ F' (P.q₂ (P.q₃₂ t)) :=
  (P.d₂ (P.q₃₁ t)).symm ≪≫ isoWhiskerLeft D.p₂ (P.d₃₁ t).symm ≪≫
    (associator D.p₂ D.p₃₁ (F''' t)).symm ≪≫ isoWhiskerRight D.e₃ (F''' t) ≪≫
      associator D.p₂ D.p₃₂ (F''' t) ≪≫ isoWhiskerLeft D.p₂ (P.d₃₂ t) ≪≫ P.d₂ (P.q₃₂ t)

lemma α₁_app (t : E''') (Y : C') (z : (F''' t).obj (D.p₂₁.obj (D.p₁.obj Y))) :
    (P.α₁ t).hom.app Y ((P.d₁ _).hom.app Y ((P.d₂₁ t).hom.app _ z)) =
      (P.d₁ _).hom.app Y ((P.d₃₁ t).hom.app _ ((F''' t).map (D.e₁.hom.app Y) z)) := by
  simp [α₁]

lemma α₂_app (t : E''') (Y : C') (z : (F''' t).obj (D.p₂₁.obj (D.p₂.obj Y))) :
    (P.α₂ t).hom.app Y ((P.d₂ _).hom.app Y ((P.d₂₁ t).hom.app _ z)) =
      (P.d₁ _).hom.app Y ((P.d₃₂ t).hom.app _ ((F''' t).map (D.e₂.hom.app Y) z)) := by
  simp [α₂]

lemma α₃_app (t : E''') (Y : C') (z : (F''' t).obj (D.p₃₁.obj (D.p₂.obj Y))) :
    (P.α₃ t).hom.app Y ((P.d₂ _).hom.app Y ((P.d₃₁ t).hom.app _ z)) =
      (P.d₂ _).hom.app Y ((P.d₃₂ t).hom.app _ ((F''' t).map (D.e₃.hom.app Y) z)) := by
  simp [α₃]

/-- An isomorphism `F' i ≅ F' j`, with `i = j`, as an automorphism of `F' i`. -/
def toAutOfEq {i j : E'} (h : i = j) (α : F' i ≅ F' j) : Aut (F' i) :=
  α ≪≫ eqToIso (congrArg F' h.symm)

/-- The element `a₁^{s'''}` of IX.5 (3). -/
def a₁ (t : E''') : Aut (F' (P.q₁ (P.q₂₁ t))) := toAutOfEq (P.h₁ t) (P.α₁ t)

/-- The element `a₂^{s'''}` of IX.5 (3). -/
def a₂ (t : E''') : Aut (F' (P.q₂ (P.q₂₁ t))) := toAutOfEq (P.h₂ t) (P.α₂ t)

/-- The element `a₃^{s'''}` of IX.5 (3). -/
def a₃ (t : E''') : Aut (F' (P.q₂ (P.q₃₁ t))) := toAutOfEq (P.h₃ t) (P.α₃ t)

/-- The comparison of the action of `a_i` with the natural transformation `α_i`, for a family of
sets with equivariant maps to the fibres of an object. -/
lemma map_cast_smul {i j : E'} (h : i = j) (α : F' i ≅ F' j) {T : E' → Type w}
    [∀ s, MulAction (Aut (F' s)) (T s)] {Y : C'} (v : ∀ s, T s → (F' s).obj Y)
    (hv : ∀ s (σ : Aut (F' s)) x, v s (σ • x) = σ • v s x) (x : T i) :
    v j (cast (congrArg T h) (toAutOfEq h α • x)) =
      α.hom.app Y (v i x) := by
  subst h
  rw [cast_eq, hv]
  simp only [toAutOfEq, eqToIso_refl, Iso.trans_refl]
  rfl

/-- The gluing datum `φ : p₁^* Y ≅ p₂^* Y` on fibres: `F'_{q₁(s'')}(Y) → F'_{q₂(s'')}(Y)`. -/
def glue {Y : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y) (k : E'') :
    (F' (P.q₁ k)).obj Y ⟶ (F' (P.q₂ k)).obj Y :=
  (P.d₁ k).inv.app Y ≫ (F'' k).map φ ≫ (P.d₂ k).hom.app Y

lemma glue_app {Y : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y) (k : E'') (z : (F'' k).obj (D.p₁.obj Y)) :
    P.glue φ k ((P.d₁ k).hom.app Y z) = (P.d₂ k).hom.app Y ((F'' k).map φ z) := by
  simp [glue]

lemma exists_d₁ (k : E'') {Y : C'} (x : (F' (P.q₁ k)).obj Y) :
    ∃ z, (P.d₁ k).hom.app Y z = x :=
  ⟨(P.d₁ k).inv.app Y x, by simp⟩

lemma exists_d₂₁ (t : E''') {Y : C'} (x : (F' (P.q₁ (P.q₂₁ t))).obj Y) :
    ∃ z, (P.d₁ _).hom.app Y ((P.d₂₁ t).hom.app _ z) = x :=
  ⟨(P.d₂₁ t).inv.app _ ((P.d₁ _).inv.app Y x), by simp⟩

lemma d₁_injective (k : E'') (Y : C') : Function.Injective ((P.d₁ k).hom.app Y) :=
  Function.LeftInverse.injective (g := (P.d₁ k).inv.app Y) fun x ↦ by simp

lemma d₂_injective (k : E'') (Y : C') : Function.Injective ((P.d₂ k).hom.app Y) :=
  Function.LeftInverse.injective (g := (P.d₂ k).inv.app Y) fun x ↦ by simp

lemma d₃₂_injective (t : E''') (Y : C'') : Function.Injective ((P.d₃₂ t).hom.app Y) :=
  Function.LeftInverse.injective (g := (P.d₃₂ t).inv.app Y) fun x ↦ by simp

/-- IX.5, relation a) for a gluing datum. -/
lemma glue_smul {Y : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y) (k : E'') (σ : Aut (F'' k))
    (x : (F' (P.q₁ k)).obj Y) : P.glue φ k (P.f₁ k σ • x) = P.f₂ k σ • P.glue φ k x := by
  obtain ⟨z, rfl⟩ := P.exists_d₁ k x
  rw [f₁_smul, glue_app, glue_app, f₂_smul]
  congr 1
  exact (NatTrans.naturality_apply σ.hom φ z).symm

/-- A morphism compatible with gluing data is compatible with them on the fibres. -/
lemma map_glue {Y Z : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y) (χ : D.p₁.obj Z ⟶ D.p₂.obj Z) (f : Y ⟶ Z)
    (h : D.p₁.map f ≫ χ = φ ≫ D.p₂.map f) (k : E'') (x : (F' (P.q₁ k)).obj Y) :
    (F' (P.q₂ k)).map f (P.glue φ k x) = P.glue χ k ((F' (P.q₁ k)).map f x) := by
  obtain ⟨z, rfl⟩ := P.exists_d₁ k x
  have n1 := NatTrans.naturality_apply (P.d₁ k).hom f z
  have n2 := NatTrans.naturality_apply (P.d₂ k).hom f ((F'' k).map φ z)
  have e := congrArg (fun m ↦ (P.d₂ k).hom.app Z ((F'' k).map m z)) h
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at e
  rw [glue_app, ← n1]
  exact n2.symm.trans (e.symm.trans (P.glue_app χ k _).symm)

/-- A morphism of `C'` compatible with gluing data on fibres is compatible with them. -/
lemma comm_of_forall_glue (h'' : IsFaithfulFiber F'') {Y Z : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y)
    (χ : D.p₁.obj Z ⟶ D.p₂.obj Z) (f : Y ⟶ Z)
    (h : ∀ k x, (F' (P.q₂ k)).map f (P.glue φ k x) = P.glue χ k ((F' (P.q₁ k)).map f x)) :
    D.p₁.map f ≫ χ = φ ≫ D.p₂.map f := by
  refine h''.faithful fun k ↦ FintypeCat.hom_ext _ _ fun z ↦ P.d₂_injective k Z ?_
  have h1 := h k ((P.d₁ k).hom.app Y z)
  have n1 := NatTrans.naturality_apply (P.d₁ k).hom f z
  have n2 := NatTrans.naturality_apply (P.d₂ k).hom f ((F'' k).map φ z)
  rw [glue_app, ← n1] at h1
  rw [Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  refine (P.glue_app χ k _).symm.trans (h1.symm.trans ?_)
  exact n2.symm

lemma triangle_left {Y : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y) (t : E''')
    (z : (F''' t).obj (D.p₂₁.obj (D.p₁.obj Y))) :
    (P.α₃ t).hom.app Y (P.glue φ (P.q₃₁ t)
      ((P.α₁ t).hom.app Y ((P.d₁ _).hom.app Y ((P.d₂₁ t).hom.app _ z)))) =
      (P.d₂ _).hom.app Y ((P.d₃₂ t).hom.app _ ((F''' t).map (D.e₃.hom.app Y)
        ((F''' t).map (D.p₃₁.map φ) ((F''' t).map (D.e₁.hom.app Y) z)))) := by
  rw [α₁_app, glue_app]
  have n := NatTrans.naturality_apply (P.d₃₁ t).hom φ ((F''' t).map (D.e₁.hom.app Y) z)
  refine (congrArg (fun y ↦ (P.α₃ t).hom.app Y ((P.d₂ (P.q₃₁ t)).hom.app Y y)) n.symm).trans ?_
  exact α₃_app P t Y _

lemma triangle_right {Y : C'} (φ : D.p₁.obj Y ⟶ D.p₂.obj Y) (t : E''')
    (z : (F''' t).obj (D.p₂₁.obj (D.p₁.obj Y))) :
    P.glue φ (P.q₃₂ t) ((P.α₂ t).hom.app Y (P.glue φ (P.q₂₁ t)
      ((P.d₁ _).hom.app Y ((P.d₂₁ t).hom.app _ z)))) =
      (P.d₂ _).hom.app Y ((P.d₃₂ t).hom.app _ ((F''' t).map (D.p₃₂.map φ)
        ((F''' t).map (D.e₂.hom.app Y) ((F''' t).map (D.p₂₁.map φ) z)))) := by
  rw [glue_app]
  have n := NatTrans.naturality_apply (P.d₂₁ t).hom φ z
  refine (congrArg (fun y ↦ P.glue φ (P.q₃₂ t) ((P.α₂ t).hom.app Y
    ((P.d₂ (P.q₂₁ t)).hom.app Y y))) n.symm).trans ?_
  refine (congrArg (P.glue φ (P.q₃₂ t)) (α₂_app P t Y _)).trans ?_
  rw [glue_app]
  exact congrArg _ (NatTrans.naturality_apply (P.d₃₂ t).hom φ _).symm

/-- The descent condition on a gluing datum `φ` in terms of the fibres: relation c) of IX.5. -/
lemma glue_triangle {Y : C'} (φ : D.p₁.obj Y ≅ D.p₂.obj Y) (hφ : D.IsCocycle φ) (t : E''')
    (x : (F' (P.q₁ (P.q₂₁ t))).obj Y) :
    (P.α₃ t).hom.app Y (P.glue φ.hom (P.q₃₁ t) ((P.α₁ t).hom.app Y x)) =
      P.glue φ.hom (P.q₃₂ t) ((P.α₂ t).hom.app Y (P.glue φ.hom (P.q₂₁ t) x)) := by
  obtain ⟨z, rfl⟩ := P.exists_d₂₁ t x
  have e := congrArg (fun m ↦ (F''' t).map m z) hφ
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at e
  rw [P.triangle_left φ.hom t z, P.triangle_right φ.hom t z, e]

/-- The converse of `glue_triangle`. -/
lemma isCocycle_of_forall (h''' : IsFaithfulFiber F''') {Y : C'} (φ : D.p₁.obj Y ≅ D.p₂.obj Y)
    (h : ∀ t x, (P.α₃ t).hom.app Y (P.glue φ.hom (P.q₃₁ t) ((P.α₁ t).hom.app Y x)) =
      P.glue φ.hom (P.q₃₂ t) ((P.α₂ t).hom.app Y (P.glue φ.hom (P.q₂₁ t) x))) :
    D.IsCocycle φ := by
  refine h'''.faithful fun t ↦ FintypeCat.hom_ext _ _ fun z ↦
    P.d₃₂_injective t _ (P.d₂_injective _ Y ?_)
  have e := h t ((P.d₁ _).hom.app Y ((P.d₂₁ t).hom.app _ z))
  rw [P.triangle_left φ.hom t z, P.triangle_right φ.hom t z] at e
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  exact e.symm

/-- Families of finite sets with actions of the `Aut (F' s)` and gluing bijections that satisfy
relations a) and c) come from descent data. -/
theorem exists_datum (h' : IsMultiFiber F') (h'' : IsFullFiber F'') (h''' : IsFaithfulFiber F''')
    (T : E' → Type w) [∀ s, Finite (T s)] [∀ s, MulAction (Aut (F' s)) (T s)]
    (hT : ∀ s (x : T s), IsOpen (MulAction.stabilizer (Aut (F' s)) x : Set (Aut (F' s))))
    (φ : ∀ k, T (P.q₁ k) ≃ T (P.q₂ k))
    (ha : ∀ k (σ : Aut (F'' k)) x, φ k (P.f₁ k σ • x) = P.f₂ k σ • φ k x)
    (hc : ∀ t (x : T (P.q₁ (P.q₂₁ t))),
      cast (congrArg T (P.h₃ t)) (P.a₃ t • φ _ (cast (congrArg T (P.h₁ t)) (P.a₁ t • x))) =
        φ (P.q₃₂ t) (cast (congrArg T (P.h₂ t)) (P.a₂ t • φ _ x))) :
    ∃ (X : D.Datum) (e : ∀ s, (F' s).obj X.obj ≃ T s),
      (∀ s (σ : Aut (F' s)) y, e s (σ • y) = σ • e s y) ∧
      ∀ k y, e _ (P.glue X.φ.hom k y) = φ k (e _ y) := by
  obtain ⟨Y, e, he⟩ := h'.essSurj T hT
  have he' (s) (σ : Aut (F' s)) (x : T s) : (e s).symm (σ • x) = σ • (e s).symm x := by
    rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  -- the gluing datum
  have hd₁ (k) (y : (F' (P.q₁ k)).obj Y) : (P.d₁ k).hom.app Y ((P.d₁ k).inv.app Y y) = y := by simp
  have hd₂ (k) (y : (F' (P.q₂ k)).obj Y) : (P.d₂ k).hom.app Y ((P.d₂ k).inv.app Y y) = y := by simp
  have hf₁ (k) (σ : Aut (F'' k)) (y : (F' (P.q₁ k)).obj Y) :
      (P.d₁ k).inv.app Y (P.f₁ k σ • y) = σ • (P.d₁ k).inv.app Y y := by
    apply P.d₁_injective k Y
    rw [hd₁, ← f₁_smul, hd₁]
  have hf₂ (k) (σ : Aut (F'' k)) (y : (F' (P.q₂ k)).obj Y) :
      (P.d₂ k).inv.app Y (P.f₂ k σ • y) = σ • (P.d₂ k).inv.app Y y := by
    apply P.d₂_injective k Y
    rw [hd₂, ← f₂_smul, hd₂]
  have ha' (k) (σ : Aut (F'' k)) (x : T (P.q₂ k)) :
      (φ k).symm (P.f₂ k σ • x) = P.f₁ k σ • (φ k).symm x := by
    rw [Equiv.symm_apply_eq, ha, Equiv.apply_symm_apply]
  obtain ⟨m, hm⟩ := h''.full (Y := D.p₁.obj Y) (Z := D.p₂.obj Y)
    (fun k z ↦ (P.d₂ k).inv.app Y ((e _).symm (φ k (e _ ((P.d₁ k).hom.app Y z))))) (fun k σ z ↦ by
      rw [← f₁_smul, he, ha, he', hf₂])
  obtain ⟨m', hm'⟩ := h''.full (Y := D.p₂.obj Y) (Z := D.p₁.obj Y)
    (fun k z ↦ (P.d₁ k).inv.app Y ((e _).symm ((φ k).symm (e _ ((P.d₂ k).hom.app Y z)))))
    (fun k σ z ↦ by rw [← f₂_smul, he, ha', he', hf₁])
  have hmm' : m ≫ m' = 𝟙 _ := h''.faithful fun k ↦ FintypeCat.hom_ext _ _ fun z ↦ by
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hm, hm', hd₂]
    simp
  have hm'm : m' ≫ m = 𝟙 _ := h''.faithful fun k ↦ FintypeCat.hom_ext _ _ fun z ↦ by
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hm, hm', hd₁]
    simp
  let ψ : D.p₁.obj Y ≅ D.p₂.obj Y := ⟨m, m', hmm', hm'm⟩
  have hglue (k) (y : (F' (P.q₁ k)).obj Y) : e _ (P.glue m k y) = φ k (e _ y) := by
    obtain ⟨z, rfl⟩ := P.exists_d₁ k y
    rw [glue_app, hm, hd₂, Equiv.apply_symm_apply]
  have hglue' (k) (x : T (P.q₁ k)) : P.glue m k ((e _).symm x) = (e _).symm (φ k x) := by
    rw [Equiv.eq_symm_apply, hglue, Equiv.apply_symm_apply]
  refine ⟨⟨Y, ψ, P.isCocycle_of_forall h''' ψ fun t y ↦ ?_⟩, e, he, hglue⟩
  obtain ⟨x, rfl⟩ := (e _).symm.surjective y
  have c₁ := fun x ↦ map_cast_smul (P.h₁ t) (P.α₁ t) (fun s ↦ (e s).symm) he' x
  have c₂ := fun x ↦ map_cast_smul (P.h₂ t) (P.α₂ t) (fun s ↦ (e s).symm) he' x
  have c₃ := fun x ↦ map_cast_smul (P.h₃ t) (P.α₃ t) (fun s ↦ (e s).symm) he' x
  change (P.α₃ t).hom.app Y (P.glue m _ _) = P.glue m _ ((P.α₂ t).hom.app Y (P.glue m _ _))
  rw [← c₁, hglue', ← c₃, hglue', ← c₂, hglue']
  exact congrArg _ (hc t x)

/-- Families of equivariant maps between the fibres of two objects with descent data, compatible
with the gluing data, come from morphisms. -/
theorem exists_datum_hom (h' : IsFullFiber F') (h'' : IsFaithfulFiber F'') (X Y : D.Datum)
    (h : ∀ s, (F' s).obj X.obj → (F' s).obj Y.obj)
    (hh : ∀ s (σ : Aut (F' s)) x, h s (σ • x) = σ • h s x)
    (hg : ∀ k x, h _ (P.glue X.φ.hom k x) = P.glue Y.φ.hom k (h _ x)) :
    ∃ f : X ⟶ Y, ∀ s x, (F' s).map f.hom x = h s x := by
  obtain ⟨f, hf⟩ := h'.full h hh
  refine ⟨⟨f, P.comm_of_forall_glue h'' _ _ f fun k x ↦ ?_⟩, hf⟩
  rw [hf, hg, hf]

section Main

variable {C : Type u₁} [Category.{v₁} C] (H : C ⥤ C') (ε : H ⋙ D.p₁ ≅ H ⋙ D.p₂)

/-- The gluing data on the fibres of inverse images, as an isomorphism of functors. -/
def edgeIso (k : E'') : H ⋙ F' (P.q₁ k) ≅ H ⋙ F' (P.q₂ k) :=
  isoWhiskerLeft H (P.d₁ k).symm ≪≫ (associator H D.p₁ (F'' k)).symm ≪≫
    isoWhiskerRight ε (F'' k) ≪≫ associator H D.p₂ (F'' k) ≪≫ isoWhiskerLeft H (P.d₂ k)

lemma edgeIso_hom_app (k : E'') (X : C) (x : (F' (P.q₁ k)).obj (H.obj X)) :
    (P.edgeIso H ε k).hom.app X x = P.glue (ε.hom.app X) k x := by
  simp [edgeIso, glue]

/-- The composite of the gluing isomorphisms along a walk. -/
def walkIso {a : E'} : ∀ {b : E'}, DescentWalk P.q₁ P.q₂ a b → (H ⋙ F' a ≅ H ⋙ F' b)
  | _, .nil => Iso.refl _
  | _, .fwd k w => walkIso w ≪≫ P.edgeIso H ε k
  | _, .bwd k w => walkIso w ≪≫ (P.edgeIso H ε k).symm

variable (s₀ : E') (W : ∀ s, DescentWalk P.q₁ P.q₂ s₀ s)

/-- IX.5 (1)–(3): the data from which the fundamental group is computed, for an abstract descent
diagram. -/
@[simps]
def groupData : DescentGroupData E' E'' E''' where
  P s := Aut (F' s)
  Q k := Aut (F'' k)
  q₁ := P.q₁
  q₂ := P.q₂
  q₂₁ := P.q₂₁
  q₃₂ := P.q₃₂
  q₃₁ := P.q₃₁
  f₁ := P.f₁
  f₂ := P.f₂
  continuous_f₁ _ := (continuous_conjAut _).comp (continuous_autMap _ _)
  continuous_f₂ _ := (continuous_conjAut _).comp (continuous_autMap _ _)
  a₁ := P.a₁
  a₂ := P.a₂
  a₃ := P.a₃
  base := s₀
  walk := W

instance (s : E') : IsTopologicalGroup ((P.groupData s₀ W).P s) :=
  inferInstanceAs (IsTopologicalGroup (Aut (F' s)))

/-- The image of `π_{s'}` in the automorphism group of the fibre functor. -/
def vertexHom (s : E') : Aut (F' s) →* Aut (H ⋙ F' s₀) :=
  (P.walkIso H ε (W s)).symm.conjAut.toMonoidHom.comp (autMap H (F' s))

/-- The image of `g_{s''}` in the automorphism group of the fibre functor. -/
def edgeElt (k : E'') : Aut (H ⋙ F' s₀) :=
  P.walkIso H ε (W (P.q₁ k)) ≪≫ P.edgeIso H ε k ≪≫ (P.walkIso H ε (W (P.q₂ k))).symm

lemma aut_ext {F : C ⥤ FintypeCat.{w}} {σ τ : Aut F} (h : ∀ X (x : F.obj X), σ • x = τ • x) :
    σ = τ := by
  ext X x
  exact h X x

/-- The path in `S` from the base component to the component `s`, on the fibres. -/
def transport (s : E') (X : C) : (H ⋙ F' s₀).obj X ⟶ (H ⋙ F' s).obj X :=
  (P.walkIso H ε (W s)).hom.app X

lemma transport_injective (s : E') (X : C) : Function.Injective (P.transport H ε s₀ W s X) :=
  Function.LeftInverse.injective (g := (P.walkIso H ε (W s)).inv.app X) fun x ↦ by simp [transport]

lemma exists_transport (s : E') {X : C} (y : (H ⋙ F' s).obj X) :
    ∃ x, P.transport H ε s₀ W s X x = y :=
  ⟨(P.walkIso H ε (W s)).inv.app X y, by simp [transport]⟩

lemma transport_vertexHom (s : E') (σ : Aut (F' s)) {X : C} (x : (H ⋙ F' s₀).obj X) :
    P.transport H ε s₀ W s X (P.vertexHom H ε s₀ W s σ • x) =
      σ.hom.app (H.obj X) (P.transport H ε s₀ W s X x) := by
  change (P.walkIso H ε (W s)).hom.app X ((P.vertexHom H ε s₀ W s σ).hom.app X x) = _
  simp [vertexHom, transport, Iso.conjAut_hom, Iso.conj_apply]

lemma transport_toAutOfEq {i j : E'} (h : i = j) (α : F' i ≅ F' j) {X : C}
    (x : (H ⋙ F' s₀).obj X) :
    P.transport H ε s₀ W j X (P.vertexHom H ε s₀ W i (toAutOfEq h α) • x) =
      α.hom.app (H.obj X) (P.transport H ε s₀ W i X x) := by
  subst h
  rw [transport_vertexHom]
  simp only [toAutOfEq, eqToIso_refl, Iso.trans_refl]

lemma transport_edgeElt (k : E'') {X : C} (x : (H ⋙ F' s₀).obj X) :
    P.transport H ε s₀ W (P.q₂ k) X (P.edgeElt H ε s₀ W k • x) =
      P.glue (ε.hom.app X) k (P.transport H ε s₀ W (P.q₁ k) X x) := by
  change (P.walkIso H ε (W (P.q₂ k))).hom.app X ((P.edgeElt H ε s₀ W k).hom.app X x) = _
  rw [transport, ← edgeIso_hom_app]
  simp [edgeElt]

/-- Relation a). -/
lemma edgeElt_commute (k : E'') (σ : Aut (F'' k)) :
    P.edgeElt H ε s₀ W k * P.vertexHom H ε s₀ W _ (P.f₁ k σ) =
      P.vertexHom H ε s₀ W _ (P.f₂ k σ) * P.edgeElt H ε s₀ W k := by
  refine aut_ext fun X x ↦ P.transport_injective H ε s₀ W (P.q₂ k) X ?_
  rw [mul_smul, mul_smul, transport_edgeElt, transport_vertexHom, transport_vertexHom,
    transport_edgeElt]
  exact P.glue_smul _ k σ _

/-- The product of the `g_{s''}` along a walk. -/
lemma transport_eval {b : E'} (w : DescentWalk P.q₁ P.q₂ s₀ b) {X : C} (x : (H ⋙ F' s₀).obj X) :
    P.transport H ε s₀ W b X (w.eval (P.edgeElt H ε s₀ W) • x) =
      (P.walkIso H ε w).hom.app X (P.transport H ε s₀ W s₀ X x) := by
  induction w with
  | nil => simp [DescentWalk.eval, walkIso]
  | fwd k w ih =>
    rw [DescentWalk.eval, mul_smul, transport_edgeElt, ih, ← edgeIso_hom_app]
    rfl
  | bwd k w ih =>
    have h := P.transport_edgeElt H ε s₀ W k
      ((P.edgeElt H ε s₀ W k)⁻¹ • (w.eval (P.edgeElt H ε s₀ W) • x))
    rw [smul_inv_smul, ih, ← edgeIso_hom_app] at h
    rw [DescentWalk.eval, mul_smul, walkIso, Iso.trans_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, h]
    simp

/-- Relation b). -/
lemma eval_edgeElt (s : E') : (W s).eval (P.edgeElt H ε s₀ W) =
    (W s₀).eval (P.edgeElt H ε s₀ W) := by
  have h (s) (X : C) (x : (H ⋙ F' s₀).obj X) :
      (W s).eval (P.edgeElt H ε s₀ W) • x = P.transport H ε s₀ W s₀ X x :=
    P.transport_injective H ε s₀ W s X (P.transport_eval H ε s₀ W (W s) x)
  exact aut_ext fun X x ↦ (h s X x).trans (h s₀ X x).symm

variable (hε : ∀ X, D.IsCocycle (ε.app X))

include hε in
/-- Relation c). -/
lemma edgeElt_triangle (t : E''') :
    P.vertexHom H ε s₀ W _ (P.a₃ t) * P.edgeElt H ε s₀ W (P.q₃₁ t) *
        P.vertexHom H ε s₀ W _ (P.a₁ t) =
      P.edgeElt H ε s₀ W (P.q₃₂ t) * P.vertexHom H ε s₀ W _ (P.a₂ t) *
        P.edgeElt H ε s₀ W (P.q₂₁ t) := by
  refine aut_ext fun X x ↦ P.transport_injective H ε s₀ W (P.q₂ (P.q₃₂ t)) X ?_
  rw [mul_smul, mul_smul, mul_smul, mul_smul, a₁, a₂, a₃, transport_toAutOfEq, transport_edgeElt,
    transport_toAutOfEq, transport_edgeElt, transport_toAutOfEq, transport_edgeElt]
  exact P.glue_triangle (ε.app X) (hε X) t _

/-- IX.5: the homomorphism from the group with generators the `π_{s'}` and the `g_{s''}` and
relations a), b), c) to the automorphism group of the fibre functor `H ⋙ F' s₀`. -/
def descentHom : (P.groupData s₀ W).Grp →* Aut (H ⋙ F' s₀) :=
  DescentGroupData.lift (D := P.groupData s₀ W) (P.vertexHom H ε s₀ W) (P.edgeElt H ε s₀ W)
    (P.edgeElt_commute H ε s₀ W) (P.eval_edgeElt H ε s₀ W) (P.edgeElt_triangle H ε s₀ W hε)

@[simp]
lemma descentHom_vertex (s : E') (σ : Aut (F' s)) :
    P.descentHom H ε s₀ W hε ((P.groupData s₀ W).vertex s σ) = P.vertexHom H ε s₀ W s σ :=
  DescentGroupData.lift_vertex (D := P.groupData s₀ W) ..

@[simp]
lemma descentHom_edge (k : E'') :
    P.descentHom H ε s₀ W hε ((P.groupData s₀ W).edge k) = P.edgeElt H ε s₀ W k :=
  DescentGroupData.lift_edge (D := P.groupData s₀ W) ..

variable (h' : IsMultiFiber F') (h'' : IsFullFiber F'') (h''' : IsFaithfulFiber F''')

include h' h'' h''' in
/-- Every finite quotient of the group is the fibre of an object of `C`. -/
theorem exists_fiber_equiv_of_isAdmissible [(D.comparison H ε hε).EssSurj]
    {N : Subgroup (P.groupData s₀ W).Grp} (hN : IsAdmissible (P.groupData s₀ W).vertex N) :
    ∃ (X : C) (e : (H ⋙ F' s₀).obj X ≃ (P.groupData s₀ W).Grp ⧸ N),
      ∀ (g : (P.groupData s₀ W).Grp) x, e (P.descentHom H ε s₀ W hε g • x) = g • e x := by
  have := hN.normal
  have := hN.finiteIndex
  let G := (P.groupData s₀ W).Grp
  obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin (G ⧸ N)
  let j : (G ⧸ N) ≃ ULift.{w} (Fin n) := i.trans Equiv.ulift.symm
  let _ : MulAction G (ULift.{w} (Fin n)) := j.symm.mulAction G
  have hj (g : G) (x : G ⧸ N) : j (g • x) = g • j x := by
    change _ = j (g • j.symm (j x))
    rw [Equiv.symm_apply_apply]
  let T : E' → Type w := fun _ ↦ ULift.{w} (Fin n)
  let _ (s : E') : MulAction (Aut (F' s)) (T s) :=
    MulAction.compHom _ ((P.groupData s₀ W).vertex s)
  have hsmul (s : E') (σ : Aut (F' s)) (x : T s) :
      σ • x = ((P.groupData s₀ W).vertex s σ • (x : ULift.{w} (Fin n)) : ULift.{w} (Fin n)) := rfl
  have htriv (g : G) (hg : g ∈ N) (x : ULift.{w} (Fin n)) : g • x = x := by
    obtain ⟨x, rfl⟩ := j.surjective x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← hj]
    congr 1
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simpa [mul_assoc] using hN.normal.conj_mem _ (N.inv_mem hg) x⁻¹
  obtain ⟨Y, e, he, hg⟩ := P.exists_datum h' h'' h''' T
    (fun s x ↦ Subgroup.isOpen_mono (H₁ := N.comap ((P.groupData s₀ W).vertex s))
      (fun σ hσ ↦ htriv _ hσ x) (hN.isOpen_comap s))
    (fun k ↦ MulAction.toPerm ((P.groupData s₀ W).edge k))
    (fun k σ x ↦ by
      change (P.groupData s₀ W).edge k • ((P.groupData s₀ W).vertex _ (P.f₁ k σ) • x) =
        (P.groupData s₀ W).vertex _ (P.f₂ k σ) • ((P.groupData s₀ W).edge k • x)
      rw [← mul_smul, ← mul_smul]
      exact congrArg (· • x) ((P.groupData s₀ W).edge_mul_vertex k σ))
    (fun t x ↦ by
      simp only [cast_eq]
      change (P.groupData s₀ W).vertex _ (P.a₃ t) • ((P.groupData s₀ W).edge (P.q₃₁ t) •
        ((P.groupData s₀ W).vertex _ (P.a₁ t) • x)) = (P.groupData s₀ W).edge (P.q₃₂ t) •
          ((P.groupData s₀ W).vertex _ (P.a₂ t) • ((P.groupData s₀ W).edge (P.q₂₁ t) • x))
      rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      exact congrArg (· • x) ((P.groupData s₀ W).triangle t))
  let X := (D.comparison H ε hε).objPreimage Y
  let θ : (D.comparison H ε hε).obj X ≅ Y := (D.comparison H ε hε).objObjPreimageIso Y
  let θ' : H.obj X ≅ Y.obj := (Datum.forget D).mapIso θ
  -- the identification of the fibre at the component `s`
  let u (s : E') : (H ⋙ F' s).obj X ≃ ULift.{w} (Fin n) :=
    (FintypeCat.equivEquivIso.symm ((F' s).mapIso θ')).trans (e s)
  have hu (s : E') (y) : u s y = e s ((F' s).map θ.hom.hom y) := rfl
  have hus (s : E') (σ : Aut (F' s)) (y : (H ⋙ F' s).obj X) :
      u s (σ.hom.app (H.obj X) y) = (P.groupData s₀ W).vertex s σ • u s y := by
    rw [hu, hu, ← hsmul, ← he]
    congr 1
    exact (NatTrans.naturality_apply σ.hom θ.hom.hom y).symm
  have hug (k : E'') (y : (H ⋙ F' (P.q₁ k)).obj X) :
      u _ (P.glue (ε.hom.app X) k y) = (P.groupData s₀ W).edge k • u _ y := by
    rw [hu, hu]
    refine Eq.trans ?_ (hg k ((F' (P.q₁ k)).map θ.hom.hom y))
    exact congrArg _ (P.map_glue _ _ _ θ.hom.comm k y)
  have huw {b : E'} (w : DescentWalk P.q₁ P.q₂ s₀ b) (y : (H ⋙ F' s₀).obj X) :
      u b ((P.walkIso H ε w).hom.app X y) = w.eval (P.groupData s₀ W).edge • u s₀ y := by
    induction w with
    | nil => simp [DescentWalk.eval, walkIso]
    | fwd k w ih =>
      rw [DescentWalk.eval, mul_smul, ← ih, ← hug, ← edgeIso_hom_app]
      rfl
    | bwd k w ih =>
      rw [DescentWalk.eval, mul_smul, eq_inv_smul_iff, ← hug, ← ih, ← edgeIso_hom_app, walkIso,
        Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
      congr 1
      simp
  let γ := (W s₀).eval (P.groupData s₀ W).edge
  have hut (s : E') (x : (H ⋙ F' s₀).obj X) : u s (P.transport H ε s₀ W s X x) = γ • u s₀ x := by
    rw [transport, huw]
    exact congrArg (· • u s₀ x) ((P.groupData s₀ W).eval_walk s)
  have hfinal (g : G) (x : (H ⋙ F' s₀).obj X) :
      γ • u s₀ (P.descentHom H ε s₀ W hε g • x) = g • γ • u s₀ x := by
    let K : Subgroup G :=
      { carrier := {g | ∀ x : (H ⋙ F' s₀).obj X,
          γ • u s₀ (P.descentHom H ε s₀ W hε g • x) = g • γ • u s₀ x}
        mul_mem' := fun {a b} ha hb x ↦ by rw [map_mul, mul_smul, ha, hb, mul_smul]
        one_mem' := fun x ↦ by simp
        inv_mem' := fun {a} ha x ↦ by
          rw [eq_inv_smul_iff, ← ha, _root_.map_inv, smul_inv_smul] }
    have hK : K = ⊤ := by
      refine DescentGroupData.eq_top_of_mem (D := P.groupData s₀ W) K (fun s σ x ↦ ?_)
        (fun k x ↦ ?_)
      · have h1 : P.descentHom H ε s₀ W hε ((P.groupData s₀ W).vertex s σ) =
            P.vertexHom H ε s₀ W s σ := descentHom_vertex ..
        rw [h1, ← hut s]
        refine (congrArg (u s) (P.transport_vertexHom H ε s₀ W s σ x)).trans ?_
        refine (hus s σ _).trans ?_
        rw [hut]
      · rw [descentHom_edge, ← hut (P.q₂ k), transport_edgeElt, hug, hut]
    exact (hK ▸ Subgroup.mem_top g : g ∈ K) x
  refine ⟨X, ((u s₀).trans (MulAction.toPerm γ)).trans j.symm, fun g x ↦ ?_⟩
  simp only [Equiv.trans_apply, MulAction.toPerm_apply]
  rw [hfinal, Equiv.symm_apply_eq, hj, Equiv.apply_symm_apply]

include h' h'' h''' in
/-- The group acts transitively on the fibres of the connected objects of `C`. -/
theorem exists_descentHom_smul_eq [GaloisCategory C] [FiberFunctor (H ⋙ F' s₀)]
    [(D.comparison H ε hε).EssSurj] [(D.comparison H ε hε).Full] (X : C) [IsConnected X]
    (a b : (H ⋙ F' s₀).obj X) : ∃ g, P.descentHom H ε s₀ W hε g • a = b := by
  let G := (P.groupData s₀ W).Grp
  let ρ := P.descentHom H ε s₀ W hε
  let O : Set ((H ⋙ F' s₀).obj X) := {x | ∃ g, ρ g • a = x}
  have hO (g : G) {x} (hx : x ∈ O) : ρ g • x ∈ O := by
    obtain ⟨g', rfl⟩ := hx
    exact ⟨g * g', by rw [map_mul, mul_smul]⟩
  -- the part of the fibre at the component `s` that corresponds to the orbit `O`
  let T (s : E') : Type w := {y : (F' s).obj (H.obj X) // ∃ x ∈ O, P.transport H ε s₀ W s X x = y}
  let _ (s : E') : MulAction (Aut (F' s)) (T s) :=
    { smul σ y := ⟨σ • y.1, by
        obtain ⟨y, x, hx, rfl⟩ := y
        refine ⟨ρ ((P.groupData s₀ W).vertex s σ) • x, hO _ hx, ?_⟩
        rw [descentHom_vertex, transport_vertexHom]
        rfl⟩
      one_smul y := Subtype.ext (one_smul _ y.1)
      mul_smul σ τ y := Subtype.ext (mul_smul σ τ y.1) }
  have hval (s : E') (σ : Aut (F' s)) (y : T s) : (σ • y).1 = σ • y.1 := rfl
  let φ (k : E'') : T (P.q₁ k) ≃ T (P.q₂ k) := Equiv.ofBijective
    (fun y ↦ ⟨P.glue (ε.hom.app X) k y.1, by
      obtain ⟨y, x, hx, rfl⟩ := y
      refine ⟨ρ ((P.groupData s₀ W).edge k) • x, hO _ hx, ?_⟩
      rw [descentHom_edge, transport_edgeElt]⟩) ⟨fun y y' h ↦ ?_, fun y ↦ ?_⟩
  rotate_left
  · obtain ⟨y, x, hx, rfl⟩ := y
    obtain ⟨y', x', hx', rfl⟩ := y'
    have h1 := congrArg Subtype.val h
    simp only [← transport_edgeElt] at h1
    have h2 := P.transport_injective H ε s₀ W _ X h1
    obtain rfl := MulAction.injective _ h2
    rfl
  · obtain ⟨y, x, hx, rfl⟩ := y
    refine ⟨⟨_, ρ ((P.groupData s₀ W).edge k)⁻¹ • x, hO _ hx, rfl⟩, Subtype.ext ?_⟩
    change P.glue (ε.hom.app X) k _ = _
    rw [← transport_edgeElt, _root_.map_inv, descentHom_edge, smul_inv_smul]
  have hφ (k) (y : T (P.q₁ k)) : (φ k y).1 = P.glue (ε.hom.app X) k y.1 := rfl
  obtain ⟨Z, e, he, hg⟩ := P.exists_datum h' h'' h''' T
    (fun s x ↦ by
      have : MulAction.stabilizer (Aut (F' s)) x = MulAction.stabilizer (Aut (F' s)) x.1 := by
        ext σ
        simp only [MulAction.mem_stabilizer_iff, ← hval, Subtype.val_inj]
      rw [this]
      exact stabilizer_isOpen _ _)
    φ (fun k σ x ↦ Subtype.ext (P.glue_smul _ k σ x.1))
    (fun t x ↦ Subtype.ext (by
      have c₁ := fun x ↦ map_cast_smul (T := T) (P.h₁ t) (P.α₁ t) (fun s ↦ Subtype.val) hval x
      have c₂ := fun x ↦ map_cast_smul (T := T) (P.h₂ t) (P.α₂ t) (fun s ↦ Subtype.val) hval x
      have c₃ := fun x ↦ map_cast_smul (T := T) (P.h₃ t) (P.α₃ t) (fun s ↦ Subtype.val) hval x
      rw [a₁, a₂, a₃, c₃, hφ, hφ, c₁, c₂, hφ]
      exact P.glue_triangle (ε.app X) (hε X) t x.1))
  obtain ⟨m, hm⟩ := P.exists_datum_hom h'.toIsFullFiber h''.toIsFaithfulFiber Z
    ((D.comparison H ε hε).obj X) (fun s y ↦ (e s y).1)
    (fun s σ y ↦ congrArg Subtype.val (he s σ y))
    (fun k y ↦ by
      rw [hg, hφ]
      rfl)
  -- the subobject of `X` with fibre `O`
  let Z' := (D.comparison H ε hε).objPreimage Z
  let θ : (D.comparison H ε hε).obj Z' ≅ Z := (D.comparison H ε hε).objObjPreimageIso Z
  let f : Z' ⟶ X := (D.comparison H ε hε).preimage (θ.hom ≫ m)
  let θ' : H.obj Z' ≅ Z.obj := (Datum.forget D).mapIso θ
  let i : (H ⋙ F' s₀).obj Z' ≃ T s₀ :=
    (FintypeCat.equivEquivIso.symm ((F' s₀).mapIso θ')).trans (e s₀)
  have hf (z : (H ⋙ F' s₀).obj Z') : (H ⋙ F' s₀).map f z = (i z).1 := by
    have h1 : H.map f = θ.hom.hom ≫ m.hom :=
      congrArg Datum.Hom.hom ((D.comparison H ε hε).map_preimage (θ.hom ≫ m))
    change (F' s₀).map (H.map f) z = _
    rw [h1]
    exact (ConcreteCategory.congr_hom ((F' s₀).map_comp θ.hom.hom m.hom) z).trans (hm s₀ _)
  have : Mono ((H ⋙ F' s₀).map f) := ConcreteCategory.mono_of_injective _ fun z z' h ↦ by
    rw [hf, hf] at h
    exact i.injective (Subtype.ext h)
  have : Mono f := (H ⋙ F' s₀).mono_of_mono_map this
  have hne : IsInitial Z' → False :=
    not_initial_of_inhabited (H ⋙ F' s₀) (i.symm ⟨_, a, ⟨1, by simp⟩, rfl⟩)
  have : IsIso f := IsConnected.noTrivialComponent Z' f hne
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso ((H ⋙ F' s₀).map f)).2
    (P.transport H ε s₀ W s₀ X b)
  rw [hf] at hz
  obtain ⟨x, hx, hx'⟩ := (i z).2
  rw [hz] at hx'
  obtain rfl := P.transport_injective H ε s₀ W s₀ X hx'
  exact hx

include h' h'' h''' in
/-- IX.5: if `C` is a Galois category (`S` connected), the graph with vertices `E'` and edges `E''`
is connected: there is a walk from `s₀` to every `s`. -/
theorem nonempty_walk [GaloisCategory C] [∀ s, FiberFunctor (H ⋙ F' s)]
    [(D.comparison H ε hε).EssSurj] (s : E') : Nonempty (DescentWalk P.q₁ P.q₂ s₀ s) := by
  let T (s : E') : Type w := ULift.{w} (PLift (Nonempty (DescentWalk P.q₁ P.q₂ s₀ s)))
  let _ (s : E') : MulAction (Aut (F' s)) (T s) :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have hsub (s : E') (x y : T s) : x = y := by
    obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    rfl
  let φ (k : E'') : T (P.q₁ k) ≃ T (P.q₂ k) :=
    { toFun x := ⟨⟨x.down.down.map (DescentWalk.fwd k)⟩⟩
      invFun x := ⟨⟨x.down.down.map (DescentWalk.bwd k)⟩⟩
      left_inv x := hsub _ _ _
      right_inv x := hsub _ _ _ }
  obtain ⟨Z, e, -, -⟩ := P.exists_datum h' h'' h''' T
    (fun s x ↦ by
      have : MulAction.stabilizer (Aut (F' s)) x = ⊤ := by
        ext σ
        simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_top, iff_true]
        rfl
      rw [this]
      exact isOpen_univ) φ (fun _ _ _ ↦ hsub _ _ _) (fun _ _ ↦ hsub _ _ _)
  let Z' := (D.comparison H ε hε).objPreimage Z
  let θ' : H.obj Z' ≅ Z.obj :=
    (Datum.forget D).mapIso ((D.comparison H ε hε).objObjPreimageIso Z)
  let i (s : E') : (H ⋙ F' s).obj Z' ≃ T s :=
    (FintypeCat.equivEquivIso.symm ((F' s).mapIso θ')).trans (e s)
  let f : Z' ⟶ ⊤_ C := terminal.from Z'
  have hbij : Function.Bijective ((H ⋙ F' s₀).map f) := by
    refine ⟨fun x y _ ↦ (i s₀).injective (hsub _ _ _), fun y ↦ ?_⟩
    have : Subsingleton ((H ⋙ F' s₀).obj (⊤_ C)) := subsingleton_fiber_terminal (H ⋙ F' s₀)
    exact ⟨(i s₀).symm ⟨⟨⟨.nil⟩⟩⟩, Subsingleton.elim _ _⟩
  have : IsIso ((H ⋙ F' s₀).map f) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso f := isIso_of_reflects_iso f (H ⋙ F' s₀)
  obtain ⟨y⟩ : Nonempty ((H ⋙ F' s).obj (⊤_ C)) := nonempty_fiber_terminal (H ⋙ F' s)
  exact (i s ((H ⋙ F' s).map (inv f) y)).down.down

include h' h'' h''' in
/-- **IX.5.1** for abstract multi-Galois categories: if `C` is a Galois category with a fibre
functor `H ⋙ F' s₀` and the comparison functor from `C` to the category of objects with descent
data is full and essentially surjective, then `Aut (H ⋙ F' s₀)` is the group of Galois type
generated by the `Aut (F' s')` and the `g_{s''}`, with the relations a), b), c). -/
theorem isGaloisTypeCompletion_descentHom [GaloisCategory C] [FiberFunctor (H ⋙ F' s₀)]
    [(D.comparison H ε hε).EssSurj] [(D.comparison H ε hε).Full] :
    IsGaloisTypeCompletion (P.groupData s₀ W).vertex (P.descentHom H ε s₀ W hε) where
  denseRange σ := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hV' : {τ | σ * τ ∈ V} ∈ nhds (1 : Aut (H ⋙ F' s₀)) :=
      (continuous_const_mul σ).continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨⟨A, a, _⟩, -, hA⟩ := (nhds_one_has_basis_stabilizers (H ⋙ F' s₀)).mem_iff.mp hV'
    obtain ⟨g, hg⟩ := P.exists_descentHom_smul_eq H ε s₀ W hε h' h'' h''' A a (σ • a)
    refine ⟨P.descentHom H ε s₀ W hε g, ?_, g, rfl⟩
    have h1 : σ⁻¹ * P.descentHom H ε s₀ W hε g ∈ MulAction.stabilizer (Aut (H ⋙ F' s₀)) a := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hg, inv_smul_smul]
    simpa using hA h1
  continuous_comp s := by
    have : (P.descentHom H ε s₀ W hε).comp ((P.groupData s₀ W).vertex s) =
        P.vertexHom H ε s₀ W s :=
      MonoidHom.ext fun σ ↦ P.descentHom_vertex H ε s₀ W hε s σ
    rw [this]
    exact (continuous_conjAut _).comp (continuous_autMap _ _)
  exists_comap_le {N} hN := by
    obtain ⟨X, e, he⟩ := P.exists_fiber_equiv_of_isAdmissible H ε s₀ W hε h' h'' h''' hN
    refine ⟨fiberKernel (H ⋙ F' s₀) X, inferInstance, ?_, fun g hg ↦ ?_⟩
    · have : (fiberKernel (H ⋙ F' s₀) X : Set (Aut (H ⋙ F' s₀))) =
          ⋂ x : (H ⋙ F' s₀).obj X,
            (MulAction.stabilizer (Aut (H ⋙ F' s₀)) x : Set (Aut (H ⋙ F' s₀))) := by
        ext σ
        simp [mem_fiberKernel]
      rw [this]
      exact isOpen_iInter_of_finite fun x ↦ stabilizer_isOpen _ x
    · have h1 := he g (e.symm (QuotientGroup.mk 1))
      rw [(mem_fiberKernel (H ⋙ F' s₀)).mp hg, Equiv.apply_symm_apply, MulAction.Quotient.smul_mk,
        QuotientGroup.eq] at h1
      simpa using h1

end Main

end PathData

end DescentDiagram

end SGA.SGA1.ExposeIX
