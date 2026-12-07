/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.LocallyBijective
import SGA.Foundations.Etale.ChangeOfGroup

/-!
# The quotient of a torsor by a subgroup

Let `φ : F ⟶ G` be an injective map of sheaves of groups on a site and `Q` a `G`-torsor. A sheaf of sets `A`
with a map `π : Q ⟶ A` is the quotient `Q/F` (`Torsor.IsQuotient`) when two sections of `Q` have the same image
exactly if they differ by a section of `F`, and every section of `A` comes locally from `Q`.

* `Torsor.exists_isQuotient`: the quotient exists.
* `Torsor.IsQuotient.fiberTorsor`: the sections of `Q` over a global section `s` of `Q/F` form an `F`-torsor. (So a
  section of `Q/F` is a reduction of the structure group of `Q` from `G` to `F`.)
* `Torsor.IsQuotient.exists_section`: conversely an `F`-torsor `P` with an equivariant map `P ⟶ Q` defines a global
  section of `Q/F`.
* `Torsor.IsQuotient.restrict`: the restriction of a quotient is a quotient.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 3.2][giraud1971]
-/

universe w v' u' v u

open CategoryTheory Opposite

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F G : Cᵒᵖ ⥤ GrpCat.{w}} (φ : F ⟶ G)
  (Q : Torsor J G)

/-- `π : Q ⟶ A` makes the sheaf of sets `A` the quotient of the torsor `Q` by the group `F`. -/
structure IsQuotient (A : Sheaf J (Type w)) (π : Q.obj ⟶ A.obj) : Prop where
  app_eq_iff {U : Cᵒᵖ} (x y : Q.obj.obj U) : π.app U x = π.app U y ↔ ∃ f : F.obj U, φ.app U f • x = y
  exists_local {U : C} (s : A.obj.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ x : Q.obj.obj (op V), π.app (op V) x = A.obj.map f.op s

section Existence

/-- `x` and `y` differ by a section of `F`. -/
def quotientSetoid (U : Cᵒᵖ) : Setoid (Q.obj.obj U) where
  r x y := ∃ f : F.obj U, φ.app U f • x = y
  iseqv :=
    { refl x := ⟨1, by rw [map_one, _root_.one_smul]⟩
      symm := by
        rintro x y ⟨f, rfl⟩
        exact ⟨f⁻¹, by rw [map_inv, inv_smul_smul]⟩
      trans := by
        rintro x y z ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f' * f, by rw [map_mul, SemigroupAction.mul_smul]⟩ }

/-- The presheaf `U ↦ Q(U)/F(U)`. -/
def quotientPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := _root_.Quotient (quotientSetoid φ Q U)
  map f := ↾Quotient.map (Q.obj.map f) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨F.map f g, by rw [map_smul', NatTrans.naturality_apply]⟩)
  map_id U := by
    ext x
    obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep x
    exact congrArg (_root_.Quotient.mk (quotientSetoid φ Q U)) (ConcreteCategory.congr_hom (Q.obj.map_id U) x)
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep x
    exact congrArg (_root_.Quotient.mk (quotientSetoid φ Q _))
      (ConcreteCategory.congr_hom (Q.obj.map_comp f g) x)

/-- The map `Q(U) → Q(U)/F(U)`. -/
def toQuotientPresheaf : Q.obj ⟶ quotientPresheaf φ Q where
  app U := ↾fun x ↦ _root_.Quotient.mk (quotientSetoid φ Q U) x
  naturality _ _ _ := rfl

variable {φ}

/-- The quotient of a torsor by a subgroup exists. -/
theorem exists_isQuotient [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    (hφ : ∀ U, Function.Injective (φ.app U))
    (hF : Presieve.IsSheaf J (F ⋙ CategoryTheory.forget GrpCat)) :
    ∃ (A : Sheaf J (Type w)) (π : Q.obj ⟶ A.obj), IsQuotient φ Q A π := by
  let τ := toSheafify J (quotientPresheaf φ Q)
  refine ⟨(presheafToSheaf J (Type w)).obj (quotientPresheaf φ Q), toQuotientPresheaf φ Q ≫ τ, ?_, ?_⟩
  · intro U x y
    constructor
    · intro h
      have hR := Presheaf.equalizerSieve_mem J τ (X := U) ((toQuotientPresheaf φ Q).app U x)
        ((toQuotientPresheaf φ Q).app U y) h
      have hloc (V : C) (f : V ⟶ U.unop)
          (hf : Presheaf.equalizerSieve (F := quotientPresheaf φ Q) (X := U) ((toQuotientPresheaf φ Q).app U x)
            ((toQuotientPresheaf φ Q).app U y) f) :
          ∃ g : F.obj (op V), φ.app _ g • Q.obj.map f.op x = Q.obj.map f.op y :=
        _root_.Quotient.exact (s := quotientSetoid φ Q (op V)) hf
      choose g hg using hloc
      let a : Presieve.FamilyOfElements (F ⋙ CategoryTheory.forget GrpCat)
        (Presheaf.equalizerSieve (F := quotientPresheaf φ Q) (X := U) ((toQuotientPresheaf φ Q).app U x)
            ((toQuotientPresheaf φ Q).app U y)).arrows := fun V f hf ↦ g V f hf
      have huniq {V : Cᵒᵖ} (z : Q.obj.obj V) (g₁ g₂ : F.obj V) (h₁ : φ.app V g₁ • z = φ.app V g₂ • z) :
          g₁ = g₂ := hφ V (Q.smul_left_injective z h₁)
      have ha : a.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
        have key {Y : C} (b : Z ⟶ Y) (f : Y ⟶ U.unop) (hf) : φ.app _ (F.map b.op (g Y f hf)) •
            Q.obj.map (b ≫ f).op x = Q.obj.map (b ≫ f).op y := by
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hg Y f hf, map_smul',
            NatTrans.naturality_apply]
        refine huniq (Q.obj.map (g₁ ≫ f₁).op x) _ _ ?_
        refine (key g₁ f₁ h₁).trans ?_
        have := key g₂ f₂ h₂
        rw [← w] at this
        exact this.symm
      obtain ⟨t, ht, -⟩ := hF _ hR a ha
      refine ⟨t, (Q.isSheaf _ hR).isSeparatedFor.ext fun V f hf ↦ ?_⟩
      rw [map_smul', ← NatTrans.naturality_apply, ← hg V f hf]
      exact congrArg (φ.app (op V) · • Q.obj.map f.op x) (ht f hf)
    · rintro ⟨f, rfl⟩
      have h : (toQuotientPresheaf φ Q).app U x = (toQuotientPresheaf φ Q).app U (φ.app U f • x) :=
        _root_.Quotient.sound (s := quotientSetoid φ Q U) ⟨f, rfl⟩
      exact congrArg (τ.app U) h
  · intro U s
    refine ⟨_, Presheaf.imageSieve_mem J τ s, fun V f hf ↦ ?_⟩
    obtain ⟨t, ht⟩ := hf
    obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep t
    exact ⟨x, ht⟩

end Existence

namespace IsQuotient

variable {φ Q} {A : Sheaf J (Type w)} {π : Q.obj ⟶ A.obj} (H : IsQuotient φ Q A π)

include H

/-- The restriction of a quotient along a continuous and cocontinuous functor is a quotient. -/
lemma restrict {D : Type u'} [Category.{v'} D] (K : GrothendieckTopology D) (u : D ⥤ C) [u.IsContinuous K J]
    [u.IsCocontinuous K J] :
    IsQuotient (F := u.op ⋙ F) (Functor.whiskerLeft u.op φ) (Q.restrict K u)
      ((u.sheafPushforwardContinuous (Type w) K J).obj A) (Functor.whiskerLeft u.op π) where
  app_eq_iff x y := H.app_eq_iff x y
  exists_local {U} s := by
    obtain ⟨R, hR, h⟩ := H.exists_local s
    exact ⟨R.functorPullback u, u.cover_lift K J hR, fun V f hf ↦ h (u.map f) hf⟩

variable (hφ : ∀ U, Function.Injective (φ.app U))

/-- The sections of `Q` over a global section of `Q/F` form an `F`-torsor. -/
@[simps obj]
def fiberTorsor (s : ∀ U, A.obj.obj U) (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V) :
    Torsor J F where
  obj :=
    { obj U := {x : Q.obj.obj U // π.app U x = s U}
      map f := ↾fun x ↦ ⟨Q.obj.map f x.1, by rw [NatTrans.naturality_apply, x.2, hs]⟩
      map_id U := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        (show Q.obj.map (𝟙 U) x.1 = x.1 from ConcreteCategory.congr_hom (Q.obj.map_id U) x.1)
      map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        (show Q.obj.map (f ≫ g) x.1 = Q.obj.map g (Q.obj.map f x.1) from
          ConcreteCategory.congr_hom (Q.obj.map_comp f g) x.1) }
  isSheaf := by
    intro U R hR a ha
    obtain ⟨t, ht, hu⟩ := Q.isSheaf R hR (fun V f hf ↦ (a f hf).1) (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
      congrArg Subtype.val (ha g₁ g₂ h₁ h₂ w))
    have hs' : π.app _ t = s (op U) := by
      refine (((isSheaf_iff_isSheaf_of_type _ _).1 A.property) R hR).isSeparatedFor.ext fun V f hf ↦ ?_
      rw [← NatTrans.naturality_apply, ht f hf, (a f hf).2, hs]
    exact ⟨⟨t, hs'⟩, fun V f hf ↦ Subtype.ext (ht f hf), fun t' ht' ↦
      Subtype.ext (hu t'.1 fun V f hf ↦ congrArg Subtype.val (ht' f hf))⟩
  smul U g x := ⟨φ.app U g • x.1, ((H.app_eq_iff x.1 _).2 ⟨g, rfl⟩).symm.trans x.2⟩
  one_smul U x := Subtype.ext (by
    change φ.app U 1 • x.1 = x.1
    rw [map_one, _root_.one_smul])
  mul_smul U g h x := Subtype.ext (by
    change φ.app U (g * h) • x.1 = φ.app U g • φ.app U h • x.1
    rw [map_mul, SemigroupAction.mul_smul])
  map_smul f g x := Subtype.ext (by
    change Q.obj.map f (φ.app _ g • x.1) = φ.app _ (F.map f g) • Q.obj.map f x.1
    rw [map_smul', NatTrans.naturality_apply])
  existsUnique_smul U x y := by
    obtain ⟨g, hg⟩ := (H.app_eq_iff x.1 y.1).1 (x.2.trans y.2.symm)
    refine ⟨g, Subtype.ext hg, fun g' hg' ↦ hφ U (Q.smul_left_injective x.1 ?_)⟩
    exact (congrArg Subtype.val hg').trans hg.symm
  locallyNonempty U := by
    obtain ⟨R, hR, h⟩ := H.exists_local (s (op U))
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, hx⟩ := h f hf
    exact ⟨⟨x, hx.trans (hs _)⟩⟩

/-- The inclusion of the `F`-torsor of the sections of `Q` over a section of `Q/F`. -/
def fiberTorsorHomOver (s : ∀ U, A.obj.obj U)
    (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V) :
    HomOver φ (H.fiberTorsor hφ s hs) Q where
  hom := { app U := ↾fun x ↦ x.1, naturality _ _ _ := rfl }
  map_smul _ _ _ := rfl

/-- An `F`-torsor `P` with an equivariant map `P ⟶ Q` defines a global section of `Q/F`. -/
theorem exists_section {P : Torsor J F} (ι : HomOver φ P Q) :
    ∃ s : ∀ U, A.obj.obj U, (∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V) ∧
      ∀ (U : Cᵒᵖ) (p : P.obj.obj U), π.app U (ι.hom.app U p) = s U := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  -- the image of a section of `P` does not depend on the section
  have hindep {U : Cᵒᵖ} (p p' : P.obj.obj U) : π.app U (ι.hom.app U p) = π.app U (ι.hom.app U p') := by
    obtain ⟨g, rfl⟩ := (P.existsUnique_smul' p p').exists
    exact (H.app_eq_iff _ _).2 ⟨g, (ι.map_smul U g p).symm⟩
  have key (U : C) : ∃! z : A.obj.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (p : P.obj.obj (op V)),
      A.obj.map f.op z = π.app _ (ι.hom.app _ p) := by
    let a : Presieve.FamilyOfElements A.obj (P.nonemptySieve U).arrows :=
      fun V f hf ↦ π.app _ (ι.hom.app _ (Classical.choice hf))
    have ha : a.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
      simp only [a]
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
        ← NatTrans.naturality_apply]
      exact hindep _ _
    obtain ⟨z, hz, hu⟩ := hA _ (P.nonemptySieve_mem U) a ha
    refine ⟨z, fun V f p ↦ (hz f ⟨p⟩).trans (hindep _ _), fun z' hz' ↦ hu z' fun V f hf ↦ hz' f _⟩
  choose z hz hu using fun U ↦ (key U)
  refine ⟨fun U ↦ z U.unop, fun U V f ↦ hu _ _ fun W g p ↦ ?_, fun U p ↦ ?_⟩
  · have := hz U.unop (g ≫ f.unop) p
    rw [op_comp, Functor.map_comp_apply] at this
    exact this
  · have := hz U.unop (𝟙 _) p
    rw [← this]
    simp

/-- With the notation of `exists_section`, the sections of `Q` over the section defined by `P` are those of `P`. -/
lemma exists_of_app_eq (hφ : ∀ U, Function.Injective (φ.app U)) {P : Torsor J F} (ι : HomOver φ P Q)
    {s : ∀ U, A.obj.obj U} (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V)
    (hP : ∀ (U : Cᵒᵖ) (p : P.obj.obj U), π.app U (ι.hom.app U p) = s U) {U : Cᵒᵖ} (q : Q.obj.obj U)
    (hq : π.app U q = s U) : ∃! p : P.obj.obj U, ι.hom.app U p = q := by
  let ψ : P ⟶ H.fiberTorsor hφ s hs :=
    { hom :=
        { app U := ↾fun p ↦ ⟨ι.hom.app U p, hP U p⟩
          naturality U V f := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext
            (show ι.hom.app V (P.obj.map f p) = Q.obj.map f (ι.hom.app U p) from
              NatTrans.naturality_apply ι.hom f p) }
      map_smul U g p := Subtype.ext (ι.map_smul U g p) }
  obtain ⟨p, hp, hu⟩ := (Torsor.hom_app_bijective ψ U).existsUnique ⟨q, hq⟩
  exact ⟨p, congrArg Subtype.val hp, fun p' hp' ↦ hu p' (Subtype.ext hp')⟩

end IsQuotient

end CategoryTheory.Torsor
