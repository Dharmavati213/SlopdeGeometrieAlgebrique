/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.FiniteTypeLifting
import SGA.SGA3.ExposeXI.HomLifting

/-!
# SGA 3, Exposé XI, 2.1 bis: subgroups of multiplicative type of a smooth group

Let `G` be a group scheme over `S`.

* `SubgroupSections G T`: the subgroup functors of `G_T`, as families of subgroups of the groups `G(Z)`, for all schemes `Z` over `T`.
* `IsMultSubgroup`: a subgroup functor of `G_T` that is represented by a group of multiplicative type and of finite type over `T`.
* `multSubgroupFunctor G`: the functor `M`, which sends `T` to the set of these subgroups.
* `isFormallySmooth_multSubgroupFunctor`: 2.1 bis. If `G` is smooth over `S`, the functor `M` is formally smooth.

In SGA a subgroup is a subscheme, i.e. the inclusion is an immersion. Here it is a monomorphism. For affine `G` this is the same: a monomorphism from a
group of multiplicative type to an affine group is a closed immersion (IX 2.5).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}}

/-- A subgroup functor of `G` over `T`: a subgroup of `G(Z)` for every scheme `Z` over `T`, stable under restriction. -/
@[ext]
structure SubgroupSections (G : Grp (Over S)) (T : Over S) where
  /-- The subgroup of `G(Z)`. -/
  carrier ⦃Z : Over S⦄ (f : Z ⟶ T) : Subgroup (Z ⟶ G.X)
  comp_mem ⦃Z Z' : Over S⦄ (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ G.X) : x ∈ carrier f → h ≫ x ∈ carrier (h ≫ f)

namespace SubgroupSections

variable {G : Grp (Over S)} {T T' T'' : Over S}

/-- The restriction of a subgroup functor along a map `g : T' ⟶ T`. -/
def res (g : T' ⟶ T) (K : SubgroupSections G T) : SubgroupSections G T' where
  carrier _ f := K.carrier (f ≫ g)
  comp_mem _ _ f h x hx := by
    rw [Category.assoc]
    exact K.comp_mem (f ≫ g) h x hx

lemma mem_res (g : T' ⟶ T) (K : SubgroupSections G T) {Z : Over S} (f : Z ⟶ T') (x : Z ⟶ G.X) :
    x ∈ (K.res g).carrier f ↔ x ∈ K.carrier (f ≫ g) := Iff.rfl

lemma ext_mem {K K' : SubgroupSections G T} (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ G.X), x ∈ K.carrier f ↔ x ∈ K'.carrier f) : K = K' :=
  SubgroupSections.ext (funext fun _ ↦ funext fun f ↦ Subgroup.ext (h f))

lemma res_id (K : SubgroupSections G T) : K.res (𝟙 T) = K := ext_mem fun Z f x ↦ by
  rw [mem_res, Category.comp_id]

lemma res_comp (g : T' ⟶ T) (g' : T'' ⟶ T') (K : SubgroupSections G T) : K.res (g' ≫ g) = (K.res g).res g' := ext_mem fun Z f x ↦ by
  rw [mem_res, mem_res, mem_res, Category.assoc]

/-- The subgroup functor defined by a homomorphism to the base change of `G`: the points that come from a point of `H`. -/
noncomputable def image {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) : SubgroupSections G T where
  carrier Z f :=
    { carrier := {x | ∃ y : overLeft f ⟶ H.X, y ≫ h.hom.hom = leftPoints G f x}
      mul_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        refine ⟨y * z, ?_⟩
        have hm := MonObj.mul_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) y z h.hom.hom
        rw [map_mul, ← hy, ← hz]
        exact hm
      one_mem' := ⟨1, by
        have hm := MonObj.one_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) (X := overLeft f) h.hom.hom
        rw [map_one]
        exact hm⟩
      inv_mem' := by
        rintro a ⟨y, hy⟩
        refine ⟨y⁻¹, ?_⟩
        have hm := GrpObj.inv_comp (G := H.X) (H := ((GroupScheme.baseChange T.hom).obj G).X) y h.hom.hom
        rw [map_inv, ← hy]
        exact hm }
  comp_mem Z Z' f k x := by
    rintro ⟨y, hy⟩
    refine ⟨overLeftMap f k ≫ y, ?_⟩
    rw [leftPoints_comp, ← hy]
    exact Category.assoc _ _ _

lemma mem_image {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) :
    x ∈ (image h).carrier f ↔ ∃ y : overLeft f ⟶ H.X, y ≫ h.hom.hom = leftPoints G f x := Iff.rfl

end SubgroupSections

open SubgroupSections

section Multiplicative

variable {G : Grp (Over S)}

/-- XI 2.1 bis: a subgroup of multiplicative type of `G_T`: a subgroup functor that is the image of a monomorphism from a group of multiplicative
type and of finite type over `T`. -/
def IsMultSubgroup {T : Over S} (K : SubgroupSections G T) : Prop :=
  ∃ (H : Grp (Over T.left)) (h : H ⟶ (GroupScheme.baseChange T.hom).obj G), IsMultiplicativeType H ∧ LocallyOfFiniteType H.X.hom ∧
    Mono h.hom.hom ∧ image h = K

/-- The base change of a homomorphism to the base change of `G`. -/
noncomputable def pullHom {T : Over S} {X : Scheme.{u}} (a : X ⟶ T.left) {H : Grp (Over T.left)}
    (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    (GroupScheme.baseChange a).obj H ⟶ (GroupScheme.baseChange (Over.mk (a ≫ T.hom)).hom).obj G :=
  (GroupScheme.baseChange a).map h ≫ (GroupScheme.baseChangeComp T.hom a G).inv

/-- The points of the base change of a homomorphism. -/
lemma comp_pullHom_iff {T : Over S} {X : Scheme.{u}} (a : X ⟶ T.left) {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    {Z : Over S} (f : Z ⟶ Over.mk (a ≫ T.hom)) (x : Z ⟶ G.X) (y : overLeft f ⟶ ((GroupScheme.baseChange a).obj H).X) :
    y ≫ (pullHom a h).hom.hom = leftPoints G f x ↔
      GroupScheme.pointsMulEquiv a H.X (overLeft f) y ≫ h.hom.hom =
        leftPoints G (f ≫ (Over.homMk a rfl : Over.mk (a ≫ T.hom) ⟶ T)) x := by
  let e := GroupScheme.baseChangeComp T.hom a G
  have h1 : y ≫ (pullHom a h).hom.hom = leftPoints G f x ↔
      y ≫ ((GroupScheme.baseChange a).map h).hom.hom = leftPoints G f x ≫ e.hom.hom.hom := by
    have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
    have he' : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
    have hp : (pullHom a h).hom.hom = ((GroupScheme.baseChange a).map h).hom.hom ≫ e.inv.hom.hom := rfl
    rw [hp]
    constructor
    · intro hy
      have h2 := congrArg (· ≫ e.hom.hom.hom) hy
      have h3 : (((GroupScheme.baseChange a).map h).hom.hom ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = ((GroupScheme.baseChange a).map h).hom.hom :=
        (Category.assoc _ _ _).trans ((congrArg (((GroupScheme.baseChange a).map h).hom.hom ≫ ·) he).trans (Category.comp_id _))
      exact ((congrArg (y ≫ ·) h3).symm.trans (Category.assoc _ _ _).symm).trans h2
    · intro hy
      have h2 := congrArg (· ≫ e.inv.hom.hom) hy
      have h3 : (leftPoints G f x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = leftPoints G f x :=
        (Category.assoc _ _ _).trans ((congrArg (leftPoints G f x ≫ ·) he').trans (Category.comp_id _))
      exact (Category.assoc _ _ _).symm.trans (h2.trans h3)
  rw [h1]
  have h2 := GroupScheme.pointsMulEquiv_comp_map a h y
  let r := f ≫ (Over.homMk a rfl : Over.mk (a ≫ T.hom) ⟶ T)
  have h3 : GroupScheme.pointsMulEquiv a ((Over.pullback T.hom).obj G.X) (overLeft f) (leftPoints G f x ≫ e.hom.hom.hom) = leftPoints G r x := by
    refine (GroupScheme.pointsMulEquiv T.hom G.X _).injective (Over.OverMorphism.ext ?_)
    refine (GroupScheme.pointsMulEquiv_baseChangeComp T.hom a G (leftPoints G f x)).trans ?_
    have h4 := congrArg CommaMorphism.left (pointsMulEquiv_leftPoints (H := G) f x)
    have h5 := congrArg CommaMorphism.left (pointsMulEquiv_leftPoints (H := G) r x)
    exact h4.trans h5.symm
  constructor
  · intro hy
    exact h2.symm.trans ((congrArg (GroupScheme.pointsMulEquiv a ((Over.pullback T.hom).obj G.X) (overLeft f)) hy).trans h3)
  · intro hy
    refine (GroupScheme.pointsMulEquiv a ((Over.pullback T.hom).obj G.X) (overLeft f)).injective ?_
    exact h2.trans (hy.trans h3.symm)

/-- The image of a base change is the restriction of the image. -/
lemma image_pullHom {T : Over S} {X : Scheme.{u}} (a : X ⟶ T.left) {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    image (pullHom a h) = (image h).res (Over.homMk a rfl : Over.mk (a ≫ T.hom) ⟶ T) := ext_mem fun Z f x ↦ by
  rw [mem_image, mem_res, mem_image]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, (comp_pullHom_iff a h f x y).mp hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨(GroupScheme.pointsMulEquiv a H.X (overLeft f)).symm y, (comp_pullHom_iff a h f x _).mpr ?_⟩
    rw [MulEquiv.apply_symm_apply]
    exact hy

lemma mono_pullHom {T : Over S} {X : Scheme.{u}} (a : X ⟶ T.left) {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    [Mono h.hom.hom] : Mono (pullHom a h).hom.hom := by
  have h1 : Mono ((GroupScheme.baseChange a).map h).hom.hom := inferInstanceAs (Mono ((Over.pullback a).map h.hom.hom))
  have h2 : Mono (GroupScheme.baseChangeComp T.hom a G).inv.hom.hom :=
    inferInstanceAs (Mono ((Grp.forget _).mapIso (GroupScheme.baseChangeComp T.hom a G)).inv)
  exact inferInstanceAs (Mono (((GroupScheme.baseChange a).map h).hom.hom ≫ (GroupScheme.baseChangeComp T.hom a G).inv.hom.hom))

/-- A homomorphism to the base change of `G`, from its composite with the isomorphism of transitivity. -/
lemma pullHom_eq_of_map {T : Over S} {X : Scheme.{u}} (a : X ⟶ T.left) {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (k : (GroupScheme.baseChange a).obj H ⟶ (GroupScheme.baseChange (Over.mk (a ≫ T.hom)).hom).obj G)
    (hk : (GroupScheme.baseChange a).map h = k ≫ (GroupScheme.baseChangeComp T.hom a G).hom) : pullHom a h = k :=
  (Iso.comp_inv_eq (GroupScheme.baseChangeComp T.hom a G)).mpr hk

/-- Composition with an isomorphism does not change the image. -/
lemma image_comp_iso {T : Over S} {H H' : Grp (Over T.left)} (φ : H' ≅ H) (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    image (φ.hom ≫ h) = image h := ext_mem fun Z f x ↦ by
  rw [mem_image, mem_image]
  have hφφ : φ.inv.hom.hom ≫ φ.hom.hom.hom = 𝟙 _ := congr(($(φ.inv_hom_id)).hom.hom)
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y ≫ φ.hom.hom.hom, (Category.assoc _ _ _).trans hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y ≫ φ.inv.hom.hom, Eq.trans ?_ hy⟩
    change (y ≫ φ.inv.hom.hom) ≫ φ.hom.hom.hom ≫ h.hom.hom = y ≫ h.hom.hom
    rw [Category.assoc, ← Category.assoc φ.inv.hom.hom, hφφ, Category.id_comp]

/-- Subgroups of multiplicative type are stable under restriction. -/
lemma IsMultSubgroup.res {T T' : Over S} {K : SubgroupSections G T} (hK : IsMultSubgroup K) (g : T' ⟶ T) : IsMultSubgroup (K.res g) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  -- reduce to a scheme of the form `Over.mk (a ≫ T.hom)`
  have key (X : Scheme.{u}) (a : X ⟶ T.left) (q : X ⟶ S) (hq : a ≫ T.hom = q) :
      IsMultSubgroup ((image h).res (Over.homMk a hq : Over.mk q ⟶ T)) := by
    subst hq
    refine ⟨(GroupScheme.baseChange a).obj H, pullHom a h, hH.baseChange a, ?_, mono_pullHom a h, image_pullHom a h⟩
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom a))
  exact key T'.left g.left T'.hom (Over.w g)

variable (G) in
/-- XI 2.1 bis: the functor `M`: its points over `T` are the subgroups of multiplicative type (and of finite type) of `G_T`. -/
def multSubgroupFunctor : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := {K : SubgroupSections G T.unop // IsMultSubgroup K}
  map {T T'} f := TypeCat.ofHom fun K : {K : SubgroupSections G T.unop // IsMultSubgroup K} ↦ ⟨K.1.res f.unop, K.2.res f.unop⟩
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun K ↦ ?_
    exact Subtype.ext (SubgroupSections.res_id _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun K ↦ ?_
    exact Subtype.ext (SubgroupSections.res_comp _ _ _)

/-- XI 2.1 bis: if `G` is smooth over `S`, the functor of the subgroups of multiplicative type (and of finite type) of `G` is formally smooth. (SGA:
subgroup schemes of multiplicative type. They are of finite type, since `G` is locally of finite type over `S`.) -/
theorem isFormallySmooth_multSubgroupFunctor [Smooth G.X.hom] : IsFormallySmooth (multSubgroupFunctor G) := by
  intro A _ J hJ t ⟨K₀, hK₀⟩
  obtain ⟨H₀, h₀, hH₀, hft, hm, rfl⟩ := hK₀
  let T : Over S := Over.mk t
  let a : Spec (.of (A ⧸ J)) ⟶ Spec (.of A) := specBase A (A ⧸ J)
  let GA := (GroupScheme.baseChange t).obj G
  have hG : Smooth GA.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom t))
  let e := GroupScheme.baseChangeComp t a G
  let h₁ : H₀ ⟶ (GroupScheme.baseChange a).obj GA := h₀ ≫ e.hom
  have hm₁ : Mono h₁.hom.hom := by
    have h2 : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
    exact inferInstanceAs (Mono (h₀.hom.hom ≫ e.hom.hom.hom))
  obtain ⟨H, h, φ, hH, hHft, hφ, hmono⟩ := exists_lift_subgroup_of_finiteType hJ hH₀ h₁
  refine ⟨⟨image (T := T) h, H, h, hH, hHft, hmono, rfl⟩, Subtype.ext ?_⟩
  refine (image_pullHom (T := T) a h).symm.trans ?_
  -- the base change of `h` is `φ ≫ h₀`
  have hp : pullHom (T := T) a h = φ.hom ≫ h₀ := pullHom_eq_of_map (T := T) a h (φ.hom ≫ h₀) (hφ.trans (Category.assoc _ _ _).symm)
  rw [hp]
  exact image_comp_iso (T := nilOver t J) φ h₀

end Multiplicative

end SGA.SGA3.ExposeXI
