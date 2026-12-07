/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroupInverseImage
import SGA.SGA1.ExposeXIII.BigStackRestrict

/-!
# SGA 1, Exposé XIII, §1: the sheaf of automorphisms of an object of a stack

Let `p : 𝓕 ⥤ Over X` be a prestack, fibred in groupoids.

* `VertEnd hp x`: the group of the arrows `x ⟶ x` over the identity of the base of `x`. The product of `α` and `β` is `α ≫ β`.
* `VertEnd.pull`: the inverse image by an arrow.
* `autGroup hp x`: the sheaf of groups of the automorphisms of `x`, on the étale site of the base of `x`.
* `IsIndFiniteStack`: the stack is ind-finite.
* `isIndFiniteGroup_autGroup`: if the automorphism group of an object over an étale `X`-scheme is ind-finite, then so is that of any object with an arrow to it.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap IsIndFiniteGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} (hp : p.IsFiberedInGroupoids)

section Lift

variable {x y z : 𝓕} (φ : y ⟶ x) (ψ : z ⟶ x) (f : p.obj z ⟶ p.obj y) (h : f ≫ p.map φ = p.map ψ)

/-- The arrow over `f` whose composite with `φ` is `ψ`. -/
def liftHom : z ⟶ y := (hp.unique_lift φ ψ f h).exists.choose

lemma map_liftHom : p.map (liftHom hp φ ψ f h) = f := (hp.unique_lift φ ψ f h).exists.choose_spec.1

lemma liftHom_comp : liftHom hp φ ψ f h ≫ φ = ψ := (hp.unique_lift φ ψ f h).exists.choose_spec.2

end Lift

section VertEnd

/-- The arrows `x ⟶ x` over the identity of the base of `x`. They are isomorphisms, because `𝓕` is fibred in groupoids. -/
def VertEnd (_hp : p.IsFiberedInGroupoids) (x : 𝓕) : Type u := {α : x ⟶ x // p.map α = 𝟙 _}

namespace VertEnd

variable {hp} {x y z : 𝓕}

@[ext]
lemma ext {α β : VertEnd hp x} (h : α.1 = β.1) : α = β := Subtype.ext h

instance : Mul (VertEnd hp x) := ⟨fun α β ↦ ⟨α.1 ≫ β.1, by rw [p.map_comp, α.2, β.2, Category.comp_id]⟩⟩

instance : One (VertEnd hp x) := ⟨⟨𝟙 x, p.map_id x⟩⟩

lemma mul_val (α β : VertEnd hp x) : (α * β).1 = α.1 ≫ β.1 := rfl

lemma one_val : (1 : VertEnd hp x).1 = 𝟙 x := rfl

lemma exists_pull (m : y ⟶ x) (α : VertEnd hp x) : ∃ β : VertEnd hp y, β.1 ≫ m = m ≫ α.1 := by
  have h : 𝟙 (p.obj y) ≫ p.map m = p.map (m ≫ α.1) := by rw [p.map_comp, α.2, Category.comp_id, Category.id_comp]
  exact ⟨⟨liftHom hp m (m ≫ α.1) (𝟙 _) h, map_liftHom hp _ _ _ h⟩, liftHom_comp hp _ _ _ h⟩

/-- The inverse image of an automorphism. -/
def pullFun (m : y ⟶ x) (α : VertEnd hp x) : VertEnd hp y := (exists_pull m α).choose

lemma pullFun_comp (m : y ⟶ x) (α : VertEnd hp x) : (pullFun m α).1 ≫ m = m ≫ α.1 := (exists_pull m α).choose_spec

/-- Two automorphisms which agree after an arrow are equal. -/
lemma ext_of_comp {m : y ⟶ x} {α β : VertEnd hp y} (h : α.1 ≫ m = β.1 ≫ m) : α = β :=
  ext (hom_ext_of_groupoid hp m (α.2.trans β.2.symm) h)

lemma exists_inv (α : VertEnd hp x) : ∃ β : VertEnd hp x, β.1 ≫ α.1 = 𝟙 x := by
  have h : 𝟙 (p.obj x) ≫ p.map α.1 = p.map (𝟙 x) := by rw [α.2, p.map_id, Category.comp_id]
  exact ⟨⟨liftHom hp α.1 (𝟙 x) (𝟙 _) h, map_liftHom hp _ _ _ h⟩, liftHom_comp hp _ _ _ h⟩

/-- The automorphisms of an object form a group. -/
instance : Group (VertEnd hp x) where
  mul_assoc α β γ := ext (Category.assoc _ _ _)
  one_mul α := ext (Category.id_comp _)
  mul_one α := ext (Category.comp_id _)
  inv α := (exists_inv α).choose
  inv_mul_cancel α := ext (exists_inv α).choose_spec

/-- The inverse image of automorphisms, as a homomorphism. -/
def pull (m : y ⟶ x) : VertEnd hp x →* VertEnd hp y :=
  MonoidHom.mk' (pullFun m) fun α β ↦ ext_of_comp (m := m) (by
    rw [pullFun_comp, mul_val, mul_val, Category.assoc, pullFun_comp, ← Category.assoc, ← Category.assoc, pullFun_comp])

lemma pull_comp (m : y ⟶ x) (α : VertEnd hp x) : (pull m α).1 ≫ m = m ≫ α.1 := pullFun_comp m α

lemma pull_id (α : VertEnd hp x) : pull (𝟙 x) α = α :=
  ext_of_comp (m := 𝟙 x) (by rw [pull_comp, Category.comp_id, Category.id_comp])

lemma pull_pull (m : y ⟶ x) (l : z ⟶ y) (α : VertEnd hp x) : pull l (pull m α) = pull (l ≫ m) α :=
  ext_of_comp (m := l ≫ m) (by
    rw [pull_comp, ← Category.assoc, pull_comp, Category.assoc, pull_comp, Category.assoc])

end VertEnd

end VertEnd

/-- The sheaf of groups of the automorphisms of an object. -/
def autGroup (x : 𝓕) : (p.obj x).left.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (VertEnd hp (res hp x U.unop))
  map a := GrpCat.ofHom (VertEnd.pull (resMap hp x a.unop))
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun α ↦ ?_
    change VertEnd.pull (resMap hp x (𝟙 U.unop)) α = α
    rw [resMap_id, VertEnd.pull_id]
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun α ↦ ?_
    change VertEnd.pull (resMap hp x (b.unop ≫ a.unop)) α = VertEnd.pull (resMap hp x b.unop) (VertEnd.pull (resMap hp x a.unop) α)
    rw [VertEnd.pull_pull, resMap_comp]

lemma autGroup_map {x : 𝓕} {U V : (p.obj x).left.Etale} (a : V ⟶ U) (α : VertEnd hp (res hp x U)) :
    (autGroup hp x).map a.op α = VertEnd.pull (resMap hp x a) α := rfl

lemma exists_vertEnd {x : 𝓕} {U : (p.obj x).left.Etale} (φ : (homPresheafOver hp (𝟙 (p.obj x))).obj (op U)) :
    ∃ α : VertEnd hp (res hp x U), α.1 ≫ resHom hp x U = φ.1 := by
  have h : 𝟙 _ ≫ p.map (resHom hp x U) = p.map φ.1 := by rw [φ.2, Category.comp_id, Category.id_comp]
  exact ⟨⟨liftHom hp (resHom hp x U) φ.1 (𝟙 _) h, map_liftHom hp _ _ _ h⟩, liftHom_comp hp _ _ _ h⟩

/-- An arrow over the map of the restriction, as an automorphism of the restriction. -/
def vertEndOfHom {x : 𝓕} {U : (p.obj x).left.Etale} (φ : (homPresheafOver hp (𝟙 (p.obj x))).obj (op U)) : VertEnd hp (res hp x U) :=
  (exists_vertEnd hp φ).choose

lemma vertEndOfHom_comp {x : 𝓕} {U : (p.obj x).left.Etale} (φ : (homPresheafOver hp (𝟙 (p.obj x))).obj (op U)) :
    (vertEndOfHom hp φ).1 ≫ resHom hp x U = φ.1 := (exists_vertEnd hp φ).choose_spec

/-- An automorphism of the restriction, as an arrow over its map. -/
def homOfVertEnd {x : 𝓕} {U : (p.obj x).left.Etale} (α : VertEnd hp (res hp x U)) : (homPresheafOver hp (𝟙 (p.obj x))).obj (op U) :=
  ⟨α.1 ≫ resHom hp x U, by
    change p.map (α.1 ≫ resHom hp x U) = p.map (resHom hp x U) ≫ 𝟙 (p.obj x)
    rw [p.map_comp, α.2, Category.id_comp, Category.comp_id]⟩

/-- The sheaf of automorphisms is the sheaf of the arrows over the identity. -/
def homPresheafOverIso (x : 𝓕) : homPresheafOver hp (𝟙 (p.obj x)) ≅ autGroup hp x ⋙ forget GrpCat :=
  NatIso.ofComponents (fun U ↦
    { hom := ↾fun φ ↦ vertEndOfHom hp (U := U.unop) φ
      inv := ↾fun α ↦ homOfVertEnd hp (U := U.unop) α
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (vertEndOfHom_comp hp (U := U.unop) φ)
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun α ↦
        VertEnd.ext_of_comp (m := resHom hp x U.unop) (vertEndOfHom_comp hp (U := U.unop) (homOfVertEnd hp α)) })
    fun {U V} a ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
      refine VertEnd.ext_of_comp (hp := hp) (m := resHom hp x V.unop) ?_
      refine (vertEndOfHom_comp hp (U := V.unop) _).trans ?_
      change resMap hp x a.unop ≫ φ.1 = (VertEnd.pull (resMap hp x a.unop) (vertEndOfHom hp (U := U.unop) φ)).1 ≫ resHom hp x V.unop
      rw [← resMap_hom hp x a.unop, ← Category.assoc, VertEnd.pull_comp, Category.assoc, vertEndOfHom_comp]

theorem isSheaf_autGroup (H : IsEtalePrestack p) (x : 𝓕) : Presieve.IsSheaf (p.obj x).left.smallEtaleTopology (autGroup hp x ⋙ forget GrpCat) :=
  Presieve.isSheaf_iso _ (homPresheafOverIso hp x) (isSheaf_homPresheafOver hp _ H)

section InverseImage

variable {x t : 𝓕} (τ : t ⟶ x)

/-- The inverse image of the automorphisms of `x`, for an arrow `t ⟶ x`. -/
def autSectionMap : SectionMap (p.map τ).left (autGroup hp x ⋙ forget GrpCat) (autGroup hp t ⋙ forget GrpCat) where
  app k hk α := VertEnd.pull (resOver hp τ k hk) α
  map_app {W V V'} k hk a k' hk' h α := by
    change VertEnd.pull (resMap hp t a) (VertEnd.pull (resOver hp τ k hk) α) = VertEnd.pull (resOver hp τ k' hk') α
    rw [VertEnd.pull_pull]
    refine congrArg (fun r ↦ VertEnd.pull r (show VertEnd hp (res hp x W) from α)) (hom_ext_res hp ?_ ?_)
    · rw [p.map_comp, Over.comp_left, Category.assoc, resOver_left, reassoc_of% resMap_left hp t a, resOver_left, h]
    · rw [Category.assoc, resOver_hom, reassoc_of% resMap_hom hp t a, resOver_hom]
  app_map {W W' V} k hk a k' hk' h α := by
    change VertEnd.pull (resOver hp τ k hk) (VertEnd.pull (resMap hp x a) α) = VertEnd.pull (resOver hp τ k' hk') α
    rw [VertEnd.pull_pull]
    refine congrArg (fun r ↦ VertEnd.pull r (show VertEnd hp (res hp x W) from α)) (hom_ext_res hp ?_ ?_)
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% resOver_left hp τ k hk, resOver_left, h]
    · rw [Category.assoc, resMap_hom, resOver_hom, resOver_hom]

lemma isGroupMap_autSectionMap : SectionMap.IsGroupMap (G := autGroup hp x) (G' := autGroup hp t) (autSectionMap hp τ) :=
  fun W _ k hk α β ↦ map_mul (VertEnd.pull (resOver hp τ k hk)) (show VertEnd hp (res hp x W) from α) β

/-- If `𝓕` comes from the étale site of `X`, the formation of the automorphism group of an object over an étale `X`-scheme commutes with inverse images. -/
theorem isInverseImage_autSectionMap (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) (hx : Etale (p.obj x).hom) :
    (autSectionMap hp τ).IsInverseImage := by
  have H := isInverseImage_homSectionMap hp τ (𝟙 X) Hf Hg (Iso.refl _) hx hx (etaleOverBaseChange_id (p.obj t))
  refine ⟨fun V α v ↦ ?_, fun W α β V k hk h v ↦ ?_⟩
  · let α' : VertEnd hp (res hp t V) := α
    let ψ : (homPresheafOver hp (p.map τ ≫ (Iso.refl (p.obj x)).hom)).obj (op V) := ⟨α'.1 ≫ resHom hp t V ≫ τ, by
      rw [p.map_comp, α'.2, Category.id_comp, p.map_comp]
      exact congrArg _ (Category.comp_id _).symm⟩
    obtain ⟨V', a, W, k, hk, φ, hv, hφ⟩ := H.exists_local V ψ v
    refine ⟨V', a, W, k, hk, vertEndOfHom hp φ, hv, ?_⟩
    refine VertEnd.ext_of_comp (hp := hp) (m := resHom hp t V' ≫ τ) ?_
    have h₁ : resMap hp t a ≫ α'.1 ≫ resHom hp t V ≫ τ = resOver hp τ k hk ≫ φ.1 := congrArg Subtype.val hφ
    change (VertEnd.pull (resMap hp t a) α').1 ≫ resHom hp t V' ≫ τ =
      (VertEnd.pull (resOver hp τ k hk) (vertEndOfHom hp φ)).1 ≫ resHom hp t V' ≫ τ
    rw [← resOver_hom hp τ k hk]
    conv_rhs => rw [← Category.assoc, VertEnd.pull_comp, Category.assoc, vertEndOfHom_comp, ← h₁]
    rw [resOver_hom, ← resMap_hom hp t a, Category.assoc, ← Category.assoc, VertEnd.pull_comp, Category.assoc]
  · let α' : VertEnd hp (res hp x W) := α
    let β' : VertEnd hp (res hp x W) := β
    have h' : VertEnd.pull (resOver hp τ k hk) α' = VertEnd.pull (resOver hp τ k hk) β' := h
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local W (homOfVertEnd hp α') (homOfVertEnd hp β') V k hk (Subtype.ext (by
      change resOver hp τ k hk ≫ α'.1 ≫ resHom hp x W = resOver hp τ k hk ≫ β'.1 ≫ resHom hp x W
      rw [← Category.assoc, ← Category.assoc, ← VertEnd.pull_comp, ← VertEnd.pull_comp, h'])) v
    refine ⟨W', b, w, hw, VertEnd.ext_of_comp (hp := hp) (m := resMap hp x b ≫ resHom hp x W) ?_⟩
    have h₁ : resMap hp x b ≫ α'.1 ≫ resHom hp x W = resMap hp x b ≫ β'.1 ≫ resHom hp x W := congrArg Subtype.val hb
    change (VertEnd.pull (resMap hp x b) α').1 ≫ resMap hp x b ≫ resHom hp x W = (VertEnd.pull (resMap hp x b) β').1 ≫ resMap hp x b ≫ resHom hp x W
    rw [← Category.assoc, VertEnd.pull_comp, ← Category.assoc, VertEnd.pull_comp, Category.assoc, Category.assoc, h₁]

end InverseImage

/-- **XIII 0**: the stack is ind-finite: finitely many automorphisms of an object over an étale `X`-scheme generate, locally, a finite group. (In SGA, a stack on the
étale site of `X`. Here only the objects over étale `X`-schemes are used.) -/
def IsIndFiniteStack : Prop :=
  ∀ x : 𝓕, Etale (p.obj x).hom → ∀ s : Set (VertEnd hp x), s.Finite →
    EtaleLocally p x fun _ ρ ↦ Finite (Subgroup.closure (VertEnd.pull (hp := hp) ρ '' s))

/-- If the automorphism group of an object over an étale `X`-scheme is ind-finite, then so is that of any object with an arrow to it. -/
theorem isIndFiniteGroup_autGroup (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) {x t : 𝓕} (τ : t ⟶ x)
    (hx : Etale (p.obj x).hom) (h : IsIndFiniteGroup (autGroup hp x)) : IsIndFiniteGroup (autGroup hp t) :=
  h.inverseImage (isInverseImage_autSectionMap hp τ Hf Hg hx) (isGroupMap_autSectionMap hp τ)

end SGA.SGA1.ExposeXIII.BigStack
