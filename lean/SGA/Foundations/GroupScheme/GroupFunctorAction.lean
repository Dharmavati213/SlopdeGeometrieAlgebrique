/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.GroupTheory.SemidirectProduct
import SGA.Foundations.GroupScheme.GroupFunctor

/-!
# Actions of group functors: stabilizers, base change, semidirect products

Complements to `SGA.Foundations.GroupScheme.GroupFunctor` (SGA 3 I 2.3).

* `PresheafAction.IsFaithful`: faithful actions (I 2.3.6.2).
* `PresheafAction.stabilizer`: the stabilizer of a global section (I 2.3.3.1); it is both the
  normalizer and the centralizer of the subfunctor defined by the section.
* `PresheafAction.over`: the restriction of an action to the slice category `C/X`. Invariants,
  normalizers and centralizers commute with this restriction (I 2.3.3.2).
* `PresheafGroupAction H G`: an action of a group functor `G` on a group functor `H` by group
  automorphisms (I 2.3.5 a)), and the semidirect product `PresheafGroupAction.semidirect`
  (I 2.3.5 b)).
* `PresheafGroupAction.isoOfSection`: a morphism of group functors `f : W ⟶ G` with a section `u`
  identifies `W` with the semidirect product of `ker f` by `G` (I 2.3.7).
-/

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace PresheafAction

variable {G : Cᵒᵖ ⥤ GrpCat.{w}} {E : Cᵒᵖ ⥤ Type w} (a : PresheafAction G E)

/-- An action of a group functor is faithful if a section of `G` which fixes all sections of `E`
after every base change is trivial. -/
def IsFaithful : Prop :=
  ∀ ⦃U : Cᵒᵖ⦄ (g : G.obj U),
    (∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : E.obj V), a.smul V ((G.map f).hom g) x = x) → g = 1

lemma isFaithful_iff : a.IsFaithful ↔ a.centralizer ⊤ = ⊥ := by
  refine ⟨fun h ↦ SubgroupFunctor.ext fun U ↦ ?_, fun h U g hg ↦ ?_⟩
  · rw [SubgroupFunctor.bot_obj, eq_bot_iff]
    exact fun g hg ↦ Subgroup.mem_bot.mpr (h g fun V f x ↦ hg f x trivial)
  · have : g ∈ (a.centralizer ⊤).obj U := fun V f x _ ↦ hg f x
    rw [h] at this
    exact Subgroup.mem_bot.mp this

section Stabilizer

/-- The subfunctor of `E` defined by a global section `x` of `E`. -/
def subfunctorOfSection (x : ∀ U : Cᵒᵖ, E.obj U)
    (hx : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), E.map f (x U) = x V) : Subfunctor E where
  obj U := {x U}
  map f y hy := by
    rw [Set.mem_singleton_iff] at hy
    rw [Set.mem_preimage, hy, hx, Set.mem_singleton_iff]

variable (x : ∀ U : Cᵒᵖ, E.obj U) (hx : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), E.map f (x U) = x V)

/-- The stabilizer of a global section of `E`. -/
def stabilizer : SubgroupFunctor G where
  obj U :=
    { carrier := {g | a.smul U g (x U) = x U}
      mul_mem' {g h} hg hh := by
        change a.smul U (g * h) (x U) = x U
        rw [a.mul_smul, show a.smul U h (x U) = x U from hh, show a.smul U g (x U) = x U from hg]
      one_mem' := a.one_smul U _
      inv_mem' {g} hg := by
        change a.smul U g⁻¹ (x U) = x U
        conv_lhs => rw [← show a.smul U g (x U) = x U from hg]
        rw [a.inv_smul_smul] }
  map_mem {U V} f g hg := by
    have h := congrArg (E.map f) (show a.smul U g (x U) = x U from hg)
    rwa [a.map_smul, hx] at h

lemma mem_stabilizer_obj {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (a.stabilizer x hx).obj U ↔ a.smul U g (x U) = x U := Iff.rfl

/-- The stabilizer of a section is the centralizer of the subfunctor it defines. -/
lemma stabilizer_eq_centralizer :
    a.stabilizer x hx = a.centralizer (subfunctorOfSection x hx) := by
  refine SubgroupFunctor.ext fun U ↦ Subgroup.ext fun g ↦ ⟨fun hg V f y hy ↦ ?_, fun hg ↦ ?_⟩
  · obtain rfl : y = x V := hy
    exact (a.stabilizer x hx).map_mem f hg
  · have := hg (𝟙 U) (x U) rfl
    rwa [G.map_id, GrpCat.hom_id, MonoidHom.id_apply] at this

/-- The stabilizer of a section is the normalizer of the subfunctor it defines. -/
lemma stabilizer_eq_normalizer :
    a.stabilizer x hx = a.normalizer (subfunctorOfSection x hx) := by
  refine SubgroupFunctor.ext fun U ↦ Subgroup.ext fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [stabilizer_eq_centralizer] at hg
    exact a.centralizer_le_normalizer _ U hg
  · have : a.smul U ((G.map (𝟙 U)).hom g) (x U) ∈ (subfunctorOfSection x hx).obj U :=
      (hg (𝟙 U) (x U)).mpr rfl
    rw [G.map_id, GrpCat.hom_id, MonoidHom.id_apply] at this
    exact this

end Stabilizer

section Over

variable (X : C)

/-- The restriction of an action to the slice category `C/X`. -/
def over : PresheafAction ((Over.forget X).op ⋙ G) ((Over.forget X).op ⋙ E) where
  smul U := a.smul ((Over.forget X).op.obj U)
  one_smul _ := a.one_smul _
  mul_smul _ := a.mul_smul _
  map_smul f := a.map_smul ((Over.forget X).op.map f)

variable {X} (U : (Over X)ᵒᵖ)

/-- A map in `C` from an object of `C/X` is a map in `C/X`. -/
private def overHom {V : Cᵒᵖ} (f : op U.unop.left ⟶ V) :
    U ⟶ op (Over.mk (f.unop ≫ U.unop.hom)) :=
  (Over.homMk f.unop : Over.mk (f.unop ≫ U.unop.hom) ⟶ U.unop).op

/-- Invariants commute with base change. -/
lemma mem_invariants_over_obj (x : E.obj (op U.unop.left)) :
    x ∈ (a.over X).invariants.obj U ↔ x ∈ a.invariants.obj (op U.unop.left) :=
  ⟨fun h _ f g ↦ h (overHom U f) g, fun h _ f g ↦ h ((Over.forget X).op.map f) g⟩

/-- Normalizers commute with base change. -/
lemma mem_normalizer_over_obj (F : Subfunctor E) (g : G.obj (op U.unop.left)) :
    g ∈ ((a.over X).normalizer
      { obj := fun V ↦ F.obj (op V.unop.left), map := fun i ↦ F.map i.unop.left.op }).obj U ↔
      g ∈ (a.normalizer F).obj (op U.unop.left) :=
  ⟨fun h _ f x ↦ h (overHom U f) x, fun h _ f x ↦ h ((Over.forget X).op.map f) x⟩

/-- Centralizers commute with base change. -/
lemma mem_centralizer_over_obj (F : Subfunctor E) (g : G.obj (op U.unop.left)) :
    g ∈ ((a.over X).centralizer
      { obj := fun V ↦ F.obj (op V.unop.left), map := fun i ↦ F.map i.unop.left.op }).obj U ↔
      g ∈ (a.centralizer F).obj (op U.unop.left) :=
  ⟨fun h _ f x hx ↦ h (overHom U f) x hx, fun h _ f x hx ↦ h ((Over.forget X).op.map f) x hx⟩

end Over

end PresheafAction

/-- An action of a group functor `G` on a group functor `H` by group automorphisms. -/
structure PresheafGroupAction (H G : Cᵒᵖ ⥤ GrpCat.{w}) where
  /-- The action of `G(U)` on `H(U)`. -/
  toMulAut (U : Cᵒᵖ) : G.obj U →* MulAut (H.obj U)
  map_toMulAut {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (h : H.obj U) :
    (H.map f).hom (toMulAut U g h) = toMulAut V ((G.map f).hom g) ((H.map f).hom h)

namespace PresheafGroupAction

variable {H G W : Cᵒᵖ ⥤ GrpCat.{w}}

/-- The semidirect product of two group functors. -/
def semidirect (a : PresheafGroupAction H G) : Cᵒᵖ ⥤ GrpCat.{w} where
  obj U := GrpCat.of (H.obj U ⋊[a.toMulAut U] G.obj U)
  map f := GrpCat.ofHom (SemidirectProduct.map (H.map f).hom (G.map f).hom fun g ↦
    MonoidHom.ext fun h ↦ a.map_toMulAut f g h)
  map_id U := GrpCat.hom_ext <| MonoidHom.ext fun x ↦
    SemidirectProduct.ext (congr($(H.map_id U).hom (SemidirectProduct.left x)))
      (congr($(G.map_id U).hom (SemidirectProduct.right x)))
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun x ↦
    SemidirectProduct.ext (congr($(H.map_comp f g).hom (SemidirectProduct.left x)))
      (congr($(G.map_comp f g).hom (SemidirectProduct.right x)))

variable (f : W ⟶ G) (u : G ⟶ W) (hu : u ≫ f = 𝟙 G)

/-- For a section `u` of `f : W ⟶ G`, the action of `G` on the kernel of `f` by
`(g, h) ↦ u(g) h u(g)⁻¹`. -/
def ofSection : PresheafGroupAction (SubgroupFunctor.ker f).toPresheaf G where
  toMulAut U := (MulAut.conjNormal (H := (f.app U).hom.ker)).comp (u.app U).hom
  map_toMulAut {U V} i g h := by
    refine Subtype.ext ?_
    have hn : (W.map i).hom ((u.app U).hom g) = (u.app V).hom ((G.map i).hom g) :=
      congr($(u.naturality i).hom g).symm
    change (W.map i).hom ((u.app U).hom g * h.1 * ((u.app U).hom g)⁻¹) =
      (u.app V).hom ((G.map i).hom g) * (W.map i).hom h.1 * ((u.app V).hom ((G.map i).hom g))⁻¹
    rw [map_mul, map_mul, map_inv, hn]

include hu in
lemma app_app_of_section (U : Cᵒᵖ) (g : G.obj U) : (f.app U).hom ((u.app U).hom g) = g :=
  congr(($(hu).app U).hom g)

/-- The homomorphism `(h, g) ↦ h u(g)` from the semidirect product of `ker f` by `G` to `W`. -/
def sectionHom (U : Cᵒᵖ) : (ofSection f u).semidirect.obj U →* W.obj U :=
  SemidirectProduct.lift (f.app U).hom.ker.subtype (u.app U).hom fun _ ↦
    MonoidHom.ext fun _ ↦ rfl

include hu in
lemma sectionHom_bijective (U : Cᵒᵖ) : Function.Bijective (sectionHom f u U) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : x.left.1 * (u.app U).hom x.right = 1 := hx
    have hr : x.right = 1 := by
      have h := congrArg (f.app U).hom hx'
      rwa [map_mul, app_app_of_section f u hu, map_one,
        show (f.app U).hom x.left.1 = 1 from x.left.2, one_mul] at h
    rw [hr, map_one, mul_one] at hx'
    exact SemidirectProduct.ext (Subtype.ext hx') hr
  · intro w
    refine ⟨⟨⟨w * ((u.app U).hom ((f.app U).hom w))⁻¹, ?_⟩, (f.app U).hom w⟩, ?_⟩
    · rw [SubgroupFunctor.mem_ker_obj, map_mul, map_inv, app_app_of_section f u hu, mul_inv_cancel]
    · exact inv_mul_cancel_right _ _

/-- If `f : W ⟶ G` has a section `u`, then `W` is the semidirect product of the kernel of `f` by
`G`, for the action `(g, h) ↦ u(g) h u(g)⁻¹`. -/
noncomputable def isoOfSection : (ofSection f u).semidirect ≅ W :=
  NatIso.ofComponents
    (fun U ↦ (MulEquiv.ofBijective _ (sectionHom_bijective f u hu U)).toGrpIso) fun {U V} i ↦ by
      ext x
      have hn : (W.map i).hom ((u.app U).hom x.right) = (u.app V).hom ((G.map i).hom x.right) :=
        congr($(u.naturality i).hom x.right).symm
      change (W.map i).hom x.left.1 * (u.app V).hom ((G.map i).hom x.right) =
        (W.map i).hom (x.left.1 * (u.app U).hom x.right)
      rw [map_mul, hn]

end PresheafGroupAction

end CategoryTheory
