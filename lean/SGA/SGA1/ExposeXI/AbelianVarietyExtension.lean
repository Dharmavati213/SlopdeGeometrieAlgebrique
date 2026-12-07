/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyExtensionLifting
import SGA.SGA1.ExposeXI.FundamentalGroupCohomology

/-!
# SGA 1, Exposé XI.2: principal coverings of an abelian variety are extensions

XI.2: for an abelian variety `A` over an algebraically closed field `k` and an ordinary finite
commutative group `G`, the canonical map `Ext(A, G) → H¹(A, G)` is bijective, "in other words
every principal covering of `A` with commutative structure group `G`, pointed over the origin of
`A`, is endowed in a unique way with a structure of algebraic group admitting the marked point as
origin, and such that `A' → A` is a homomorphism of algebraic groups".

SGA deduces this from Serre's theorem (the image of `Ext(A, G)` is the set of primitive classes)
and the Künneth formula `π₁(A × A) ≅ π₁(A) × π₁(A)` (X.1.7), which makes every class primitive.
We use the same two inputs without the detour through primitive classes:

* the multiplication `A' ×ₖ A' ⟶ A` lifts to `A'` because the map of fibres
  `(0' g, 0' h) ↦ 0' gh` is equivariant along `μ_* : π₁(A × A) → π₁(A)`, which is
  `τ ↦ pr₁_* τ · pr₂_* τ` by X.1.7 (`pointedMap_mul_eq`, `exists_hom_of_fiberMap`);
* the group axioms and the uniqueness hold because a morphism of coverings over a morphism of
  connected bases is determined by its values on one fibre (`hom_ext_of_fiberPoint`).

Main results:

* `PointedPrincipalCovering.existsUnique_grpObj`: the statement for a finite étale `p : A' ⟶ A`
  with a right action of `G` by `A`-automorphisms which is simply transitive on the points over
  the origin;
* `existsUnique_grpObj_principalCovering`: the same for a principal covering in the sense of
  XI.5 (`PrincipalObject`), not assumed connected (the connected case is
  `existsUnique_grpObj_coveringOver`);
* `PointedPrincipalCovering.isCommMonObj`: the group law is commutative.

The uniqueness needs the condition that `G` acts on `A'` through translations (i.e. that
`G ⟶ A' ⟶ A` is an extension, with the given action of `G` on `A'`); SGA leaves it implicit. For
a disconnected `A'` it cannot be omitted: on the trivial covering `A × G`, any group law on the
set `G` with the same unit gives a group structure with origin `(0, 1)` for which the projection
is a homomorphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

section GrpObjOfUniversal

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {X : C} {e : 𝟙_ C ⟶ X}
  {m : X ⊗ X ⟶ X} {i : X ⟶ X}
  (hassoc : lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ m) (snd (X ⊗ X) X) ≫ m =
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd (X ⊗ X) X) ≫ m) ≫ m)
  (hone : lift (toUnit X ≫ e) (𝟙 X) ≫ m = 𝟙 X)
  (hinv : lift i (𝟙 X) ≫ m = toUnit X ≫ e)

include hassoc hone hinv in
/-- The group structure on `S ⟶ X` induced by a multiplication `m`, an inverse `i` and a unit `e`
satisfying associativity and the left unit and inverse laws on the universal elements. -/
abbrev homGroupOfUniversal (S : C) : Group (S ⟶ X) :=
  letI : Mul (S ⟶ X) := ⟨fun f g ↦ lift f g ≫ m⟩
  letI : One (S ⟶ X) := ⟨toUnit S ≫ e⟩
  letI : Inv (S ⟶ X) := ⟨fun f ↦ f ≫ i⟩
  Group.ofLeftAxioms
    (fun f g h ↦ by
      change lift (lift f g ≫ m) h ≫ m = lift f (lift g h ≫ m) ≫ m
      have e₁ : lift (lift f g ≫ m) h ≫ m = lift (lift f g) h ≫
          lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ m) (snd (X ⊗ X) X) ≫ m := by
        simp [comp_lift_assoc]
      have e₂ : lift f (lift g h ≫ m) ≫ m = lift (lift f g) h ≫
          lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd (X ⊗ X) X) ≫ m) ≫ m := by
        simp [comp_lift_assoc]
      rw [e₁, e₂, hassoc])
    (fun f ↦ by
      change lift (toUnit S ≫ e) f ≫ m = f
      have e' : lift (toUnit S ≫ e) f ≫ m = f ≫ lift (toUnit X ≫ e) (𝟙 _) ≫ m := by
        simp [comp_lift_assoc]
      rw [e', hone, Category.comp_id])
    (fun f ↦ by
      change lift (f ≫ i) f ≫ m = toUnit S ≫ e
      have e' : lift (f ≫ i) f ≫ m = f ≫ lift i (𝟙 _) ≫ m := by
        simp [comp_lift_assoc]
      rw [e', hinv, ← Category.assoc, comp_toUnit])

/-- The functor `S ↦ (S ⟶ X)`, with the group structures `homGroupOfUniversal`. -/
def grpFunctorOfUniversal {C : Type*} [Category.{u} C] [CartesianMonoidalCategory C] {X : C}
    {e : 𝟙_ C ⟶ X} {m : X ⊗ X ⟶ X} {i : X ⟶ X}
    (hassoc : lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ m) (snd (X ⊗ X) X) ≫ m =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd (X ⊗ X) X) ≫ m) ≫ m)
    (hone : lift (toUnit X ≫ e) (𝟙 X) ≫ m = 𝟙 X)
    (hinv : lift i (𝟙 X) ≫ m = toUnit X ≫ e) : Cᵒᵖ ⥤ GrpCat.{u} where
  obj S :=
    letI := homGroupOfUniversal hassoc hone hinv S.unop
    GrpCat.of (S.unop ⟶ X)
  map {S T} f :=
    letI := homGroupOfUniversal hassoc hone hinv S.unop
    letI := homGroupOfUniversal hassoc hone hinv T.unop
    GrpCat.ofHom
    { toFun x := f.unop ≫ x
      map_one' := by
        change f.unop ≫ toUnit _ ≫ e = toUnit _ ≫ e
        rw [← Category.assoc, comp_toUnit]
      map_mul' x y := by
        change f.unop ≫ lift x y ≫ m = lift (f.unop ≫ x) (f.unop ≫ y) ≫ m
        rw [comp_lift_assoc] }
  map_id S := GrpCat.ext fun x ↦ Category.id_comp x
  map_comp f g := GrpCat.ext fun x ↦ Category.assoc _ _ x

end GrpObjOfUniversal

section GrpObjOfUniversal'

variable {C : Type*} [Category.{u} C] [CartesianMonoidalCategory C] {X : C} {e : 𝟙_ C ⟶ X}
  {m : X ⊗ X ⟶ X} {i : X ⟶ X}
  (hassoc : lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ m) (snd (X ⊗ X) X) ≫ m =
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd (X ⊗ X) X) ≫ m) ≫ m)
  (hone : lift (toUnit X ≫ e) (𝟙 X) ≫ m = 𝟙 X)
  (hinv : lift i (𝟙 X) ≫ m = toUnit X ≫ e)

/-- A group object from a multiplication `m`, an inverse `i` and a unit `e` satisfying
associativity and the left unit and inverse laws on the universal elements. -/
abbrev grpObjOfUniversal : GrpObj X :=
  GrpObj.ofRepresentableBy _ (grpFunctorOfUniversal hassoc hone hinv)
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ ↦ rfl }

lemma grpObjOfUniversal_one : (grpObjOfUniversal hassoc hone hinv).one = e := by
  change toUnit (𝟙_ _) ≫ e = e
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

lemma grpObjOfUniversal_mul : (grpObjOfUniversal hassoc hone hinv).mul = m := by
  change lift (fst _ _) (snd _ _) ≫ m = m
  rw [lift_fst_snd, Category.id_comp]

end GrpObjOfUniversal'

section Points

/-- The product of two finite étale morphisms of `S`-schemes is finite étale. -/
lemma finiteEtaleHom_tensorHom_left {S : Scheme.{u}} {Z B Z' B' : Over S} (q : Z ⟶ B)
    (q' : Z' ⟶ B') (h : ExposeV.finiteEtaleHom q.left) (h' : ExposeV.finiteEtaleHom q'.left) :
    ExposeV.finiteEtaleHom (q ⊗ₘ q').left := by
  rw [Over.tensorHom_left]
  exact MorphismProperty.pullbackMap h h' (Over.w q).symm (Over.w q').symm

instance isFinite_tensorHom_left {S : Scheme.{u}} {Z B Z' B' : Over S} (q : Z ⟶ B) (q' : Z' ⟶ B')
    [IsFinite q.left] [Etale q.left] [IsFinite q'.left] [Etale q'.left] :
    IsFinite (q ⊗ₘ q').left :=
  (finiteEtaleHom_tensorHom_left q q' ⟨‹_›, ‹_›⟩ ⟨‹_›, ‹_›⟩).1

instance etale_tensorHom_left {S : Scheme.{u}} {Z B Z' B' : Over S} (q : Z ⟶ B) (q' : Z' ⟶ B')
    [IsFinite q.left] [Etale q.left] [IsFinite q'.left] [Etale q'.left] :
    Etale (q ⊗ₘ q').left :=
  (finiteEtaleHom_tensorHom_left q q' ⟨‹_›, ‹_›⟩ ⟨‹_›, ‹_›⟩).2

variable {k : Type u} [Field k]

/-- A finite étale morphism of `k`-schemes, as an étale covering of its target. -/
noncomputable abbrev homCovering {Z B : Over (Spec (.of k))} (q : Z ⟶ B) [IsFinite q.left]
    [Etale q.left] : ExposeV.FEt B.left where
  left := Z.left
  right := ⟨⟨⟩⟩
  hom := q.left
  prop := ⟨‹_›, ‹_›⟩

variable {Z B : Over (Spec (.of k))} (q : Z ⟶ B) [IsFinite q.left] [Etale q.left]
  (b : 𝟙_ (Over (Spec (.of k))) ⟶ B)

/-- The point of the fibre of `q : Z ⟶ B` at the rational point `b` given by a rational point of
`Z` over `b`. -/
noncomputable def fiberOfPoint (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z) (hz : z ≫ q = b) :
    (ExposeV.FEt.fiber k b.left).obj (homCovering q) :=
  fiberMk (homCovering q) z.left (congrArg CommaMorphism.left hz)

@[simp]
lemma fiberPoint_fiberOfPoint (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z) (hz : z ≫ q = b) :
    ExposeV.FEt.fiberPoint k (fiberOfPoint q b z hz) = z.left :=
  fiberPoint_fiberMk _ _ _

/-- The rational point of `Z` underlying a point of the fibre of `q : Z ⟶ B` at `b`. -/
noncomputable def pointOfFiber (w : (ExposeV.FEt.fiber k b.left).obj (homCovering q)) :
    𝟙_ (Over (Spec (.of k))) ⟶ Z :=
  Over.homMk (ExposeV.FEt.fiberPoint k w) (by
    have h1 : ExposeV.FEt.fiberPoint k w ≫ q.left = b.left := ExposeV.FEt.fiberPoint_comp k w
    have h2 : (ExposeV.FEt.fiberPoint k w ≫ q.left) ≫ B.hom = b.left ≫ B.hom :=
      congrArg (fun f ↦ f ≫ B.hom) h1
    have h3 : ExposeV.FEt.fiberPoint k w ≫ q.left ≫ B.hom = ExposeV.FEt.fiberPoint k w ≫ Z.hom :=
      congrArg (fun f ↦ ExposeV.FEt.fiberPoint k w ≫ f) (Over.w q)
    exact h3.symm.trans (((Category.assoc _ _ _).symm.trans h2).trans (Over.w b)))

lemma pointOfFiber_comp (w : (ExposeV.FEt.fiber k b.left).obj (homCovering q)) :
    pointOfFiber q b w ≫ q = b := by
  ext
  exact ExposeV.FEt.fiberPoint_comp k w

variable [IsAlgClosed k] {A X : Over (Spec (.of k))} (p : X ⟶ A) [IsFinite p.left]
  [Etale p.left]

/-- Two morphisms of `k`-schemes `Z ⟶ X` over `u : B ⟶ A`, where `Z ⟶ B` and `X ⟶ A` are finite
étale and `B` is connected, are equal if they agree on the rational points of `Z` over one
rational point `b` of `B`. -/
theorem hom_ext_of_points [ConnectedSpace B.left] (u : B ⟶ A) {f f' : Z ⟶ X}
    (hf : f ≫ p = q ≫ u) (hf' : f' ≫ p = q ≫ u)
    (h : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ Z, z ≫ q = b → z ≫ f = z ≫ f') : f = f' := by
  ext
  refine hom_ext_of_fiberPoint (Ω := k) u.left (Z := homCovering q) (Y := homCovering p) b.left
    (congrArg CommaMorphism.left hf) (congrArg CommaMorphism.left hf') fun w ↦ ?_
  exact congrArg CommaMorphism.left (h (pointOfFiber q b w) (pointOfFiber_comp q b w))

end Points

section Structure

variable {k : Type u} [Field k]

/-- XI.2: a principal covering of the `k`-monoid scheme `A` with group `G`, pointed over the
origin, in the language of `k`-schemes: a finite étale morphism `p : X ⟶ A`, a right action of
`G` on `X` by `A`-automorphisms, and a rational point `pt` over the origin of `A` such that every
rational point over the origin is `pt · g` for a unique `g : G`. Over an algebraically closed
field and a connected `A` this is a principal covering in the sense of V.2.7 and XI.5
(`PrincipalObject`), see `PointedPrincipalCovering.ofPrincipalObject`. -/
structure PointedPrincipalCovering (A : Over (Spec (.of k))) [MonObj A] (G : Type*)
    [CommGroup G] where
  /-- The total space. -/
  X : Over (Spec (.of k))
  /-- The covering map. -/
  p : X ⟶ A
  [isFinite : IsFinite p.left]
  [etale : Etale p.left]
  /-- The right action of `G`. -/
  act : G → (X ⟶ X)
  act_comp (g : G) : act g ≫ p = p
  act_mul (g h : G) : act (g * h) = act g ≫ act h
  /-- The marked point. -/
  pt : 𝟙_ (Over (Spec (.of k))) ⟶ X
  pt_comp : pt ≫ p = η[A]
  existsUnique_pt_act (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (hx : x ≫ p = η[A]) :
    ∃! g : G, pt ≫ act g = x

attribute [instance] PointedPrincipalCovering.isFinite PointedPrincipalCovering.etale

namespace PointedPrincipalCovering

variable {A : Over (Spec (.of k))} [MonObj A] {G : Type*} [CommGroup G]
  (P : PointedPrincipalCovering A G)

/-- The rational point `pt · g` over the origin. -/
noncomputable def point (g : G) : 𝟙_ (Over (Spec (.of k))) ⟶ P.X := P.pt ≫ P.act g

@[reassoc (attr := simp)]
lemma point_comp (g : G) : P.point g ≫ P.p = η[A] := by
  rw [point, Category.assoc, P.act_comp, P.pt_comp]

@[reassoc (attr := simp)]
lemma point_act (g h : G) : P.point g ≫ P.act h = P.point (g * h) := by
  rw [point, point, Category.assoc, ← P.act_mul]

lemma point_injective : Function.Injective P.point := fun _ h hgh ↦
  (P.existsUnique_pt_act (P.point h) (P.point_comp h)).unique hgh rfl

lemma exists_point_eq (x : 𝟙_ (Over (Spec (.of k))) ⟶ P.X) (hx : x ≫ P.p = η[A]) :
    ∃ g : G, P.point g = x :=
  (P.existsUnique_pt_act x hx).exists

@[simp]
lemma point_one : P.point 1 = P.pt := by
  obtain ⟨g, hg⟩ := P.exists_point_eq P.pt P.pt_comp
  have h : P.point (g * g) = P.point g := by
    rw [← P.point_act, hg]
    exact hg
  rw [← hg, (mul_eq_left.mp (P.point_injective h))]

/-- The covering `X ⟶ A`, as an étale covering. -/
noncomputable abbrev cov : ExposeV.FEt A.left := homCovering P.p

/-- The action of `g`, as an automorphism of the covering. -/
noncomputable abbrev actCov (g : G) : P.cov ⟶ P.cov :=
  MorphismProperty.Over.homMk (P.act g).left (congrArg CommaMorphism.left (P.act_comp g))

/-- The point `pt · g` of the fibre at the origin. -/
noncomputable def fib (g : G) : (ExposeV.FEt.fiber k (η[A].left)).obj P.cov :=
  fiberOfPoint P.p η[A] (P.point g) (P.point_comp g)

@[simp]
lemma fiberPoint_fib (g : G) : ExposeV.FEt.fiberPoint k (P.fib g) = (P.point g).left :=
  fiberPoint_fiberOfPoint _ _ _ _

lemma fib_bijective : Function.Bijective P.fib := by
  constructor
  · intro g h hgh
    apply P.point_injective
    ext
    rw [← P.fiberPoint_fib, hgh, P.fiberPoint_fib]
  · intro w
    obtain ⟨g, hg⟩ := P.exists_point_eq (pointOfFiber P.p η[A] w) (pointOfFiber_comp P.p η[A] w)
    refine ⟨g, ExposeV.FEt.fiber_ext_point k ?_⟩
    rw [P.fiberPoint_fib, hg]
    rfl

/-- The fibre of the covering at the origin is a principal homogeneous set under `G`. -/
noncomputable def fibEquiv : G ≃ (ExposeV.FEt.fiber k (η[A].left)).obj P.cov :=
  Equiv.ofBijective P.fib P.fib_bijective

@[simp]
lemma fiberPoint_fibEquiv (g : G) :
    ExposeV.FEt.fiberPoint k (P.fibEquiv g) = (P.point g).left :=
  P.fiberPoint_fib g

lemma map_actCov_fibEquiv (g h : G) :
    (ExposeV.FEt.fiber k (η[A].left)).map (P.actCov g) (P.fibEquiv h) = P.fibEquiv (h * g) := by
  apply ExposeV.FEt.fiber_ext_point k
  rw [ExposeV.FEt.fiberPoint_map, P.fiberPoint_fibEquiv, P.fiberPoint_fibEquiv, ← P.point_act]
  rfl

/-- The monodromy `π₁(A, 0) → G` of a pointed principal covering: `σ · pt = pt · φ(σ)`
(V.5.11). -/
noncomputable def monodromy : ExposeV.etaleFundamentalGroup k (η[A].left) → G :=
  fun σ ↦ P.fibEquiv.symm (σ • P.fibEquiv 1)

lemma smul_fibEquiv (σ : ExposeV.etaleFundamentalGroup k (η[A].left)) (g : G) :
    σ • P.fibEquiv g = P.fibEquiv (P.monodromy σ * g) := by
  have h1 : P.fibEquiv g = (ExposeV.FEt.fiber k (η[A].left)).map (P.actCov g) (P.fibEquiv 1) := by
    rw [map_actCov_fibEquiv, _root_.one_mul]
  rw [h1, mulAction_naturality, ← map_actCov_fibEquiv, monodromy, Equiv.apply_symm_apply]

lemma monodromy_mul (σ τ : ExposeV.etaleFundamentalGroup k (η[A].left)) :
    P.monodromy (σ * τ) = P.monodromy σ * P.monodromy τ := by
  apply P.fibEquiv.injective
  have h := P.smul_fibEquiv (σ * τ) 1
  rw [mul_smul, P.smul_fibEquiv τ 1, P.smul_fibEquiv σ, _root_.mul_one, _root_.mul_one] at h
  exact h.symm

lemma monodromy_inv (σ : ExposeV.etaleFundamentalGroup k (η[A].left)) :
    P.monodromy σ⁻¹ = (P.monodromy σ)⁻¹ := by
  have h1 : P.monodromy 1 = 1 := by
    apply P.fibEquiv.injective
    have h := P.smul_fibEquiv 1 1
    rw [one_smul, _root_.mul_one] at h
    exact h.symm
  rw [eq_inv_iff_mul_eq_one, ← monodromy_mul, inv_mul_cancel, h1]

end PointedPrincipalCovering

end Structure

section Lifts

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- XI.2: on a monoid scheme `A` (proper, connected and reduced over `k`), the multiplication
induces `τ ↦ pr₁_* τ · pr₂_* τ` on `π₁(A ×ₖ A, (0, 0))` (`pointedMap_mul_eq`, from X.1.7). In
SGA's words: every class of `H¹(A, G)` is primitive. -/
theorem pointedMap_mul_left_eq (A : Over (Spec (.of k))) [MonObj A] [IsProper A.hom]
    [IsReduced A.left] [ConnectedSpace A.left]
    (hf : (lift η[A] η[A]).left ≫ (fst A A).left = η[A].left)
    (hs : (lift η[A] η[A]).left ≫ (snd A A).left = η[A].left)
    (hm : (lift η[A] η[A]).left ≫ μ[A].left = η[A].left)
    (τ : ExposeV.etaleFundamentalGroup k (lift η[A] η[A]).left) :
    pointedMap k μ[A].left _ _ hm τ =
      pointedMap k (fst A A).left _ _ hf τ * pointedMap k (snd A A).left _ _ hs τ := by
  have he : (η[A].left : Spec (.of k) ⟶ A.left) ≫ A.hom = 𝟙 _ := Over.w η[A]
  have hm₁ : pullback.lift (𝟙 A.left) (A.hom ≫ η[A].left) (by simp [he]) ≫ μ[A].left =
      𝟙 A.left := by
    have h := congrArg CommaMorphism.left (lift_comp_one_right (𝟙 A) (toUnit A))
    simp only [Over.comp_left, Over.lift_left, Over.id_left, Over.toUnit_left] at h
    exact h
  have hm₂ : pullback.lift (A.hom ≫ η[A].left) (𝟙 A.left) (by simp [he]) ≫ μ[A].left =
      𝟙 A.left := by
    have h := congrArg CommaMorphism.left (lift_comp_one_left (toUnit A) (𝟙 A))
    simp only [Over.comp_left, Over.lift_left, Over.id_left, Over.toUnit_left] at h
    exact h
  exact pointedMap_mul_eq A.hom η[A].left he μ[A].left hm₁ hm₂ (lift η[A] η[A]).left hf hs hm τ

variable {A : Over (Spec (.of k))} [GrpObj A] [IsProper A.hom] [Smooth A.hom]
  [ConnectedSpace A.left] {G : Type*} [CommGroup G] (P : PointedPrincipalCovering A G)

namespace PointedPrincipalCovering

/-- XI.2: the multiplication of `A` lifts to a pointed principal covering with commutative group:
there is `m : A' ×ₖ A' ⟶ A'` over the multiplication of `A` with `m(0' g, 0' h) = 0' gh`. The map
of fibres `(0' g, 0' h) ↦ 0' gh` is equivariant along `μ_*`, since `μ_* τ = pr₁_* τ · pr₂_* τ`. -/
theorem exists_mul :
    ∃ m : P.X ⊗ P.X ⟶ P.X, m ≫ P.p = (P.p ⊗ₘ P.p) ≫ μ[A] ∧
      ∀ g h : G, lift (P.point g) (P.point h) ≫ m = P.point (g * h) := by
  have : IsReduced A.left := ExposeII.isReduced_of_smooth_of_isReduced A.hom
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  have hbf : (lift η[A] η[A]).left ≫ (fst A A).left = η[A].left :=
    congrArg CommaMorphism.left (lift_fst η[A] η[A])
  have hbs : (lift η[A] η[A]).left ≫ (snd A A).left = η[A].left :=
    congrArg CommaMorphism.left (lift_snd η[A] η[A])
  have hbm : (lift η[A] η[A]).left ≫ μ[A].left = η[A].left := by
    have h := lift_comp_one_right η[A] (𝟙 _)
    rw [Category.id_comp] at h
    exact congrArg CommaMorphism.left h
  have hq₁ : (fst P.X P.X).left ≫ P.cov.hom = (homCovering (P.p ⊗ₘ P.p)).hom ≫ (fst A A).left :=
    (congrArg CommaMorphism.left (tensorHom_fst P.p P.p)).symm
  have hq₂ : (snd P.X P.X).left ≫ P.cov.hom = (homCovering (P.p ⊗ₘ P.p)).hom ≫ (snd A A).left :=
    (congrArg CommaMorphism.left (tensorHom_snd P.p P.p)).symm
  let θ : (ExposeV.FEt.fiber k (lift η[A] η[A]).left).obj (homCovering (P.p ⊗ₘ P.p)) →
      (ExposeV.FEt.fiber k (η[A].left)).obj P.cov := fun w ↦
    P.fibEquiv (P.fibEquiv.symm (fiberPush (fst A A).left hbf (fst P.X P.X).left hq₁ w) *
      P.fibEquiv.symm (fiberPush (snd A A).left hbs (snd P.X P.X).left hq₂ w))
  have hθ (σ : ExposeV.etaleFundamentalGroup k (lift η[A] η[A]).left)
      (w : (ExposeV.FEt.fiber k (lift η[A] η[A]).left).obj (homCovering (P.p ⊗ₘ P.p))) :
      θ (σ • w) = pointedMap k μ[A].left _ _ hbm σ • θ w := by
    obtain ⟨g, hg⟩ := P.fibEquiv.surjective
      (fiberPush (fst A A).left hbf (fst P.X P.X).left hq₁ w)
    obtain ⟨h, hh⟩ := P.fibEquiv.surjective
      (fiberPush (snd A A).left hbs (snd P.X P.X).left hq₂ w)
    simp only [θ]
    rw [fiberPush_smul, fiberPush_smul, ← hg, ← hh, P.smul_fibEquiv, P.smul_fibEquiv,
      P.smul_fibEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, pointedMap_mul_left_eq A hbf hbs hbm σ, P.monodromy_mul,
      _root_.mul_mul_mul_comm]
  obtain ⟨f, hf, hfw⟩ := exists_hom_of_fiberMap (Ω := k) μ[A].left hbm
    (Z := homCovering (P.p ⊗ₘ P.p)) (Y := P.cov) θ hθ
  have hf' : f ≫ P.p.left = (P.p ⊗ₘ P.p).left ≫ μ[A].left := hf
  have hfX : f ≫ P.X.hom = (P.X ⊗ P.X).hom := by
    rw [← Over.w P.p, ← Category.assoc, hf', Category.assoc, Over.w μ[A], Over.w (P.p ⊗ₘ P.p)]
  refine ⟨Over.homMk f hfX, ?_, fun g h ↦ ?_⟩
  · ext
    exact hf
  · have hz : lift (P.point g) (P.point h) ≫ (P.p ⊗ₘ P.p) = lift η[A] η[A] := by
      rw [lift_map, P.point_comp, P.point_comp]
    have h₁ : fiberPush (fst A A).left hbf (fst P.X P.X).left hq₁
        (fiberOfPoint (P.p ⊗ₘ P.p) _ _ hz) = P.fibEquiv g := by
      apply ExposeV.FEt.fiber_ext_point k
      rw [fiberPoint_fiberPush, fiberPoint_fiberOfPoint, P.fiberPoint_fibEquiv]
      exact congrArg CommaMorphism.left (lift_fst (P.point g) (P.point h))
    have h₂ : fiberPush (snd A A).left hbs (snd P.X P.X).left hq₂
        (fiberOfPoint (P.p ⊗ₘ P.p) _ _ hz) = P.fibEquiv h := by
      apply ExposeV.FEt.fiber_ext_point k
      rw [fiberPoint_fiberPush, fiberPoint_fiberOfPoint, P.fiberPoint_fibEquiv]
      exact congrArg CommaMorphism.left (lift_snd (P.point g) (P.point h))
    have key := hfw (fiberOfPoint (P.p ⊗ₘ P.p) _ _ hz)
    simp only [θ] at key
    rw [h₁, h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply, fiberPoint_fiberOfPoint,
      P.fiberPoint_fibEquiv] at key
    ext
    exact key

/-- XI.2: the inverse of `A` lifts to a pointed principal covering with commutative group: there
is `i : A' ⟶ A'` over the inverse of `A` with `i(0' g) = 0' g⁻¹`. -/
theorem exists_inv :
    ∃ i : P.X ⟶ P.X, i ≫ P.p = P.p ≫ ι[A] ∧ ∀ g : G, P.point g ≫ i = P.point g⁻¹ := by
  have : IsReduced A.left := ExposeII.isReduced_of_smooth_of_isReduced A.hom
  have hι : (η[A].left : Spec (.of k) ⟶ A.left) ≫ ι[A].left = η[A].left :=
    congrArg CommaMorphism.left (GrpObj.one_inv (G := A))
  let θ : (ExposeV.FEt.fiber k (η[A].left)).obj P.cov →
      (ExposeV.FEt.fiber k (η[A].left)).obj P.cov := fun w ↦
    P.fibEquiv (P.fibEquiv.symm w)⁻¹
  have hθ (σ : ExposeV.etaleFundamentalGroup k (η[A].left))
      (w : (ExposeV.FEt.fiber k (η[A].left)).obj P.cov) :
      θ (σ • w) = pointedMap k ι[A].left _ _ hι σ • θ w := by
    obtain ⟨g, rfl⟩ := P.fibEquiv.surjective w
    simp only [θ]
    rw [P.smul_fibEquiv, P.smul_fibEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      pointedMap_inv A hι, P.monodromy_inv, mul_inv]
  obtain ⟨f, hf, hfw⟩ := exists_hom_of_fiberMap (Ω := k) ι[A].left hι (Z := P.cov) (Y := P.cov)
    θ hθ
  have hf' : f ≫ P.p.left = P.p.left ≫ ι[A].left := hf
  have hfX : f ≫ P.X.hom = P.X.hom := by
    rw [← Over.w P.p, ← Category.assoc, hf', Category.assoc, Over.w ι[A]]
  refine ⟨Over.homMk f hfX, ?_, fun g ↦ ?_⟩
  · ext
    exact hf
  · have key := hfw (P.fibEquiv g)
    simp only [θ] at key
    rw [Equiv.symm_apply_apply, P.fiberPoint_fibEquiv, P.fiberPoint_fibEquiv] at key
    ext
    exact key

end PointedPrincipalCovering

end Lifts

section Group

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (.of k))} [GrpObj A]
  [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] {G : Type*} [CommGroup G]
  (P : PointedPrincipalCovering A G)

namespace PointedPrincipalCovering

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- The rational points of `A' ×ₖ A'` over `(0, 0)` are the `(0' g, 0' h)`. -/
lemma exists_lift_point_eq (z : 𝟙_ (Over (Spec (.of k))) ⟶ P.X ⊗ P.X)
    (hz : z ≫ (P.p ⊗ₘ P.p) = lift η[A] η[A]) :
    ∃ g h : G, z = lift (P.point g) (P.point h) := by
  obtain ⟨g, hg⟩ := P.exists_point_eq (z ≫ fst _ _) (by
    rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, hz, lift_fst])
  obtain ⟨h, hh⟩ := P.exists_point_eq (z ≫ snd _ _) (by
    rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, hz, lift_snd])
  refine ⟨g, h, ?_⟩
  rw [hg, hh]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- The rational points of `(A' ×ₖ A') ×ₖ A'` over `((0, 0), 0)` are the
`((0' g, 0' h), 0' l)`. -/
lemma exists_lift_lift_point_eq (z : 𝟙_ (Over (Spec (.of k))) ⟶ (P.X ⊗ P.X) ⊗ P.X)
    (hz : z ≫ ((P.p ⊗ₘ P.p) ⊗ₘ P.p) = lift (lift η[A] η[A]) η[A]) :
    ∃ g h l : G, z = lift (lift (P.point g) (P.point h)) (P.point l) := by
  obtain ⟨g, h, hgh⟩ := P.exists_lift_point_eq (z ≫ fst _ _) (by
    rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, hz, lift_fst])
  obtain ⟨l, hl⟩ := P.exists_point_eq (z ≫ snd _ _) (by
    rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, hz, lift_snd])
  refine ⟨g, h, l, ?_⟩
  rw [← hgh, hl]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

variable {P} {m : P.X ⊗ P.X ⟶ P.X} {i : P.X ⟶ P.X}
  (hm : m ≫ P.p = (P.p ⊗ₘ P.p) ≫ μ[A])
  (hmp : ∀ g h : G, lift (P.point g) (P.point h) ≫ m = P.point (g * h))
  (hi : i ≫ P.p = P.p ≫ ι[A]) (hip : ∀ g : G, P.point g ≫ i = P.point g⁻¹)

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
include hm in
/-- `m` lifts the multiplication: `p ∘ m(f, g) = p(f) · p(g)` in the group `S ⟶ A`. -/
lemma lift_comp_comp_p {S : Over (Spec (.of k))} (f g : S ⟶ P.X) :
    (lift f g ≫ m) ≫ P.p = (f ≫ P.p) * (g ≫ P.p) := by
  rw [Category.assoc, hm, ← Category.assoc, lift_map, Hom.mul_def]

omit [IsProper A.hom] [Smooth A.hom] in
include hm hmp in
/-- Associativity of `m` on the universal triple: both sides lie over `(x, y, z) ↦ x y z` and
agree on the fibre at the origin. -/
lemma mul_assoc_universal :
    lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ m) (snd (P.X ⊗ P.X) P.X) ≫ m =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd (P.X ⊗ P.X) P.X) ≫ m) ≫ m := by
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  have : ConnectedSpace ((A ⊗ A) ⊗ A).left := connectedSpace_tensor (A ⊗ A) A
  refine hom_ext_of_points ((P.p ⊗ₘ P.p) ⊗ₘ P.p) (lift (lift η[A] η[A]) η[A]) P.p
    (((fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _)) * snd (A ⊗ A) A) ?_ ?_ fun z hz ↦ ?_
  · rw [lift_comp_comp_p hm, lift_comp_comp_p hm, MonObj.comp_mul, MonObj.comp_mul]
    simp
  · rw [lift_comp_comp_p hm, lift_comp_comp_p hm, MonObj.comp_mul, MonObj.comp_mul,
      ← _root_.mul_assoc]
    simp
  · obtain ⟨g, h, l, rfl⟩ := P.exists_lift_lift_point_eq z hz
    simp [comp_lift_assoc, hmp, _root_.mul_assoc]

omit [IsProper A.hom] [Smooth A.hom] in
include hm hmp in
/-- The left unit law for `m`, on the universal element. -/
lemma one_mul_universal : lift (toUnit P.X ≫ P.pt) (𝟙 _) ≫ m = 𝟙 P.X := by
  refine hom_ext_of_points P.p η[A] P.p (𝟙 A) ?_ ?_ fun z hz ↦ ?_
  · rw [lift_comp_comp_p hm, Category.assoc, P.pt_comp, ← Hom.one_def, _root_.one_mul,
      Category.id_comp, Category.comp_id]
  · rw [Category.id_comp, Category.comp_id]
  · obtain ⟨g, rfl⟩ := P.exists_point_eq z hz
    rw [comp_lift_assoc, Category.comp_id, ← Category.assoc,
      toUnit_unique (P.point g ≫ toUnit P.X) (𝟙 _), Category.id_comp, ← P.point_one, hmp,
      _root_.one_mul]

omit [IsProper A.hom] [Smooth A.hom] in
include hm hmp hi hip in
/-- The left inverse law for `m` and `i`, on the universal element. -/
lemma inv_mul_universal : lift i (𝟙 _) ≫ m = toUnit P.X ≫ P.pt := by
  refine hom_ext_of_points P.p η[A] P.p (toUnit A ≫ η[A]) ?_ ?_ fun z hz ↦ ?_
  · rw [lift_comp_comp_p hm, hi, Category.id_comp, ← Hom.inv_def, inv_mul_cancel, Hom.one_def,
      ← Category.assoc, comp_toUnit]
  · rw [Category.assoc, P.pt_comp, ← Category.assoc, comp_toUnit]
  · obtain ⟨g, rfl⟩ := P.exists_point_eq z hz
    rw [comp_lift_assoc, Category.comp_id, hip, hmp, inv_mul_cancel, P.point_one,
      ← Category.assoc, toUnit_unique (P.point g ≫ toUnit P.X) (𝟙 _), Category.id_comp]

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- If `G` acts on `A'` through the translations by the points `0' g`, then
`(0' g) · (0' h) = 0' gh`. -/
lemma lift_point_point_mul (H : GrpObj P.X)
    (hH : ∀ g : G, lift (toUnit P.X ≫ P.point g) (𝟙 P.X) ≫ H.mul = P.act g) (g h : G) :
    lift (P.point g) (P.point h) ≫ H.mul = P.point (g * h) := by
  have key : P.point h ≫ lift (toUnit P.X ≫ P.point g) (𝟙 P.X) ≫ H.mul =
      P.point h ≫ P.act g := by rw [hH]
  rw [comp_lift_assoc, Category.comp_id, ← Category.assoc,
    toUnit_unique (P.point h ≫ toUnit P.X) (𝟙 _), Category.id_comp, P.point_act,
    mul_comm] at key
  exact key

variable (P)

/-- XI.2: every principal covering `A' ⟶ A` of an abelian variety `A` over an algebraically
closed field with commutative structure group `G`, pointed over the origin of `A`, is endowed in a
unique way with a structure of algebraic group admitting the marked point as origin, such that
`A' ⟶ A` is a homomorphism and `G` acts on `A'` through translations, i.e. `g` acts as the
translation by the point `0' g`. In other words `G ⟶ A' ⟶ A` is, in a unique way, an extension
of `A` by `G` inducing the given principal covering.

SGA does not state the last condition; without it the structure is unique only when `A'` is
connected (`existsUnique_grpObj_coveringOver`), see the module docstring. The covering is given
here in the language of `k`-schemes (`PointedPrincipalCovering`);
`existsUnique_grpObj_principalCovering` is the statement for a principal covering in the sense
of XI.5. -/
theorem existsUnique_grpObj :
    ∃! H : GrpObj P.X, H.one = P.pt ∧ @IsMonHom _ _ _ _ _ H.toMonObj _ P.p ∧
      ∀ g : G, lift (toUnit P.X ≫ P.point g) (𝟙 P.X) ≫ H.mul = P.act g := by
  obtain ⟨m, hm, hmp⟩ := P.exists_mul
  obtain ⟨i, hi, hip⟩ := P.exists_inv
  have hassoc := mul_assoc_universal hm hmp
  have hone := one_mul_universal hm hmp
  have hinv := inv_mul_universal hm hmp hi hip
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  refine ⟨grpObjOfUniversal hassoc hone hinv, ⟨grpObjOfUniversal_one hassoc hone hinv, ?_,
    fun g ↦ ?_⟩, fun H ⟨_, hHp, hH⟩ ↦ GrpObj.ext _ _ (MonObj.ext _ _ ?_)⟩
  · let _ := grpObjOfUniversal hassoc hone hinv
    exact
      { one_hom := by
          rw [grpObjOfUniversal_one hassoc hone hinv]
          exact P.pt_comp
        mul_hom := by
          rw [grpObjOfUniversal_mul hassoc hone hinv]
          exact hm }
  · rw [grpObjOfUniversal_mul hassoc hone hinv]
    refine hom_ext_of_points P.p η[A] P.p (𝟙 A) ?_ ?_ fun z hz ↦ ?_
    · rw [lift_comp_comp_p hm, Category.assoc, P.point_comp, ← Hom.one_def, _root_.one_mul,
        Category.id_comp, Category.comp_id]
    · rw [P.act_comp, Category.comp_id]
    · obtain ⟨h, rfl⟩ := P.exists_point_eq z hz
      rw [comp_lift_assoc, Category.comp_id, ← Category.assoc,
        toUnit_unique (P.point h ≫ toUnit P.X) (𝟙 _), Category.id_comp, hmp, P.point_act,
        mul_comm]
  · rw [grpObjOfUniversal_mul hassoc hone hinv]
    refine hom_ext_of_points (P.p ⊗ₘ P.p) (lift η[A] η[A]) P.p μ[A] ?_ hm fun z hz ↦ ?_
    · let _ := H
      exact IsMonHom.mul_hom P.p
    · obtain ⟨g, h, rfl⟩ := P.exists_lift_point_eq z hz
      rw [lift_point_point_mul H hH, hmp]

/-- XI.2: the group law of `existsUnique_grpObj` on a pointed principal covering of an abelian
variety with commutative structure group is commutative (SGA's `Ext(A, G)` is the group of
classes of commutative extensions). -/
theorem isCommMonObj (H : GrpObj P.X) (hHp : @IsMonHom _ _ _ _ _ H.toMonObj _ P.p)
    (hH : ∀ g : G, lift (toUnit P.X ≫ P.point g) (𝟙 P.X) ≫ H.mul = P.act g) :
    @IsCommMonObj _ _ _ _ P.X H.toMonObj := by
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  have := isCommMonObj_of_smooth A
  let _ := H
  refine ⟨hom_ext_of_points (P.p ⊗ₘ P.p) (lift η[A] η[A]) P.p μ[A] ?_ (IsMonHom.mul_hom P.p)
    fun z hz ↦ ?_⟩
  · rw [Category.assoc, IsMonHom.mul_hom P.p, ← Category.assoc,
      ← BraidedCategory.braiding_naturality, Category.assoc, IsCommMonObj.mul_comm A]
  · obtain ⟨g, h, rfl⟩ := P.exists_lift_point_eq z hz
    rw [lift_braiding_hom_assoc]
    exact (lift_point_point_mul H hH h g).trans
      ((congrArg P.point (mul_comm h g)).trans (lift_point_point_mul H hH g h).symm)

end PointedPrincipalCovering

end Group

section PrincipalObject

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (.of k))} [GrpObj A]
  {G : Type u} [CommGroup G] (P : PrincipalObject (ExposeV.FEt.fiber k (unitSection A)) G)

/-- The action of `g : G` on the total space of a principal covering of `A`, as a morphism of
`k`-schemes. -/
noncomputable def PrincipalObject.actOver (g : G) : coveringOver A P.X ⟶ coveringOver A P.X :=
  Over.homMk (P.α g).unop.hom.left (by
    change (P.α g).unop.hom.left ≫ P.X.hom ≫ A.hom = P.X.hom ≫ A.hom
    rw [← Category.assoc, MorphismProperty.Over.w])

omit [IsAlgClosed k] in
lemma PrincipalObject.fiberPoint_act (g : G) (x : (ExposeV.FEt.fiber k (unitSection A)).obj P.X) :
    ExposeV.FEt.fiberPoint k (P.act g x) = ExposeV.FEt.fiberPoint k x ≫ (P.actOver g).left :=
  ExposeV.FEt.fiberPoint_map k _ x

variable (o : Spec (.of k) ⟶ P.X.left) (ho : o ≫ P.X.hom = unitSection A)

/-- A principal covering of `A` with group `G` in the sense of XI.5 (V.2.7), pointed over the
origin, in the language of `k`-schemes. -/
noncomputable def PointedPrincipalCovering.ofPrincipalObject : PointedPrincipalCovering A G where
  X := coveringOver A P.X
  p := coveringHom A P.X
  act := P.actOver
  act_comp g := by
    ext
    exact MorphismProperty.Over.w (P.α g).unop.hom
  act_mul g h := by
    ext
    change (P.α (g * h)).unop.hom.left = (P.α g).unop.hom.left ≫ (P.α h).unop.hom.left
    rw [map_mul]
    rfl
  pt := coveringUnit o ho
  pt_comp := coveringUnit_comp_coveringHom o ho
  existsUnique_pt_act x hx := by
    obtain ⟨g, hg, huniq⟩ := P.isPrincipalHomogeneous (fiberMk P.X o ho)
      (fiberMk P.X x.left (congrArg CommaMorphism.left hx))
    have hg' : P.act g (fiberMk P.X o ho) = fiberMk P.X x.left (congrArg CommaMorphism.left hx) :=
      hg
    refine ⟨g, ?_, fun g' hg' ↦ huniq g' ?_⟩
    · ext
      have h := congrArg (ExposeV.FEt.fiberPoint k) hg'
      rw [P.fiberPoint_act, fiberPoint_fiberMk] at h
      exact h.trans (fiberPoint_fiberMk _ _ _)
    · change P.act g' (fiberMk P.X o ho) = _
      apply ExposeV.FEt.fiber_ext_point k
      rw [P.fiberPoint_act, fiberPoint_fiberMk]
      exact (congrArg CommaMorphism.left hg').trans (fiberPoint_fiberMk _ _ _).symm

variable [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

/-- XI.2: let `A` be an abelian variety over an algebraically closed field `k`, `G` an ordinary
finite commutative group, `A'` a principal covering of `A` with group `G` (V.2.7, XI.5), not
necessarily connected, and `0'` a `k`-point of `A'` over the origin. Then `A'` carries a unique
group-scheme structure with origin `0'` for which `A' ⟶ A` is a homomorphism and `g : G` acts as
the translation by `0' g`: the principal covering is, in a unique way, an extension of `A` by
`G`. This is the surjectivity of SGA's `Ext(A, G) → H¹(A, G)`, and its injectivity on pointed
objects.

SGA's formulation ("endowed in a unique way with a structure of algebraic group admitting the
marked point as origin, and such that `A' → A` is a homomorphism") omits the compatibility with
the action of `G`, which is needed for the uniqueness when `A'` is not connected. The group law
is commutative (`PointedPrincipalCovering.isCommMonObj`). -/
theorem existsUnique_grpObj_principalCovering :
    ∃! H : GrpObj (coveringOver A P.X), H.one = coveringUnit o ho ∧
      @IsMonHom _ _ _ _ _ H.toMonObj _ (coveringHom A P.X) ∧
      ∀ g : G, lift (toUnit (coveringOver A P.X) ≫ coveringUnit o ho ≫ P.actOver g) (𝟙 _) ≫
        H.mul = P.actOver g :=
  (PointedPrincipalCovering.ofPrincipalObject P o ho).existsUnique_grpObj

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- A principal covering of `A` has a rational point over the origin: its fibre at the origin is
not empty. -/
lemma PrincipalObject.exists_point :
    ∃ o : Spec (.of k) ⟶ P.X.left, o ≫ P.X.hom = unitSection A :=
  ⟨ExposeV.FEt.fiberPoint k P.nonempty.some, ExposeV.FEt.fiberPoint_comp k _⟩

end PrincipalObject

end SGA.SGA1.ExposeXI
