/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorQuotient

/-!
# SGA 4, Exposé XII, 3.1: the exact sequence of a subgroup

Let `F ⊂ G` be sheaves of groups on a site, not necessarily normal, and `C = G/F`. SGA says that the sequence

`0 → F(X) → G(X) → C(X) → H¹(X, F) → H¹(X, G)`

is exact. We prove it for any torsor `Q` under `G` in place of `G` itself, with `A = Q/F`. A section `s` of `A` gives an
`F`-torsor: the sections of `Q` over `s`. Its class is `∂ s` (`connecting`).

* `exists_lift_iff`: `s` comes from a section of `Q` iff `∂ s` is trivial.
* `connecting_eq_iff`: `∂ s = ∂ s'` iff an automorphism of `Q` carries `s` to `s'`. (For `Q = G` the automorphisms are the
  translations by sections of `G`. This is SGA's remark on the equivalence relation given by `∂`.)
* `map_eq_class_iff`: a class in `H¹(X, F)` becomes the class of `Q` in `H¹(X, G)` iff it is some `∂ s`. For `Q = G` this is exactness
  at `H¹(X, F)`.

Here a section over the site is a family of sections `s U`, compatible with restriction. SGA also passes to the sheaves on `Y`
for `f : X ⟶ Y`; this is not done here.
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA4.ExposeXII

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F G : Cᵒᵖ ⥤ GrpCat.{w}} {φ : F ⟶ G}
  {Q : Torsor J G} {A : Sheaf J (Type w)} {π : Q.obj ⟶ A.obj} (H : Torsor.IsQuotient φ Q A π)
  (hφ : ∀ U, Function.Injective (φ.app U))

/-- XII.3.1: the class `∂ s` in `H¹(F)` of a section `s` of `Q/F`. -/
def connecting (s : ∀ U, A.obj.obj U) (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V) : H1 J F :=
  (H.fiberTorsor hφ s hs).class

/-- XII.3.1, exactness at `C(X)`: a section `s` of `Q/F` comes from a section of `Q` iff the class `∂ s` is trivial. -/
theorem exists_lift_iff (hF : Presieve.IsSheaf J (F ⋙ CategoryTheory.forget GrpCat)) (s : ∀ U, A.obj.obj U)
    (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V) :
    (∃ q : ∀ U, Q.obj.obj U, (∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), Q.obj.map f (q U) = q V) ∧ ∀ U, π.app U (q U) = s U) ↔
      connecting H hφ s hs = H1.trivialClass J F hF := by
  rw [connecting, Torsor.class_eq_trivialClass_iff]
  constructor
  · rintro ⟨q, hq, hqs⟩
    exact ⟨⟨fun U ↦ ⟨q U, hqs U⟩, fun f ↦ Subtype.ext (hq f)⟩⟩
  · rintro ⟨σ⟩
    exact ⟨fun U ↦ (σ.1 U).1, fun _ _ f ↦ congrArg Subtype.val (σ.2 f), fun U ↦ (σ.1 U).2⟩

/-- A torsor with an equivariant map to `Q` over the section `s` is the torsor of `s`. -/
def toFiberTorsor {P : Torsor J F} (ι : Torsor.HomOver φ P Q) (s : ∀ U, A.obj.obj U)
    (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V) (hP : ∀ U p, π.app U (ι.hom.app U p) = s U) :
    P ⟶ H.fiberTorsor hφ s hs where
  hom :=
    { app U := ↾fun p ↦ ⟨ι.hom.app U p, hP U p⟩
      naturality U V f := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (NatTrans.naturality_apply ι.hom f p) }
  map_smul U g p := Subtype.ext (ι.map_smul U g p)

/-- XII.3.1, exactness at `H¹(X, F)`: a class `c` in `H¹(F)` becomes the class of `Q` in `H¹(G)` iff it is `∂ s` for some section `s` of
`Q/F`. -/
theorem map_eq_class_iff (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) (c : H1 J F) :
    H1.map φ hG c = Q.class ↔ ∃ (s : ∀ U, A.obj.obj U) (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V),
      connecting H hφ s hs = c := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  rw [H1.map_class_eq_class_iff]
  constructor
  · rintro ⟨ι⟩
    obtain ⟨s, hs, hP⟩ := H.exists_section ι
    exact ⟨s, hs, (Torsor.class_eq_class_iff _ _).2 ⟨(asIso (toFiberTorsor H hφ ι s hs hP)).symm⟩⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 h
    exact ⟨(H.fiberTorsorHomOver hφ s hs).homComp e.inv⟩

/-- Two equivariant maps from an `F`-torsor `P` to a `G`-torsor `Q` differ by an automorphism of `Q`. -/
theorem exists_hom_of_homOver (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) {P : Torsor J F}
    (ι ι' : Torsor.HomOver φ P Q) : ∃ α : Q ⟶ Q, ∀ U p, α.hom.app U (ι.hom.app U p) = ι'.hom.app U p := by
  have key (ψ : Torsor.HomOver φ P Q) (U : Cᵒᵖ) (p : P.obj.obj U) : (Torsor.homOfHomOver hG ψ).hom.app U (ψ.hom.app U p) =
      (Torsor.toChangeGroup φ hG P).hom.app U p := by
    refine congrArg (Torsor.ofLargeEquiv (Torsor.changeGroupIsTorsorOf φ P hG) U)
      (Subtype.ext (Torsor.presheafHom_ext P fun Y x ↦ ?_))
    change Q.diff (ψ.hom.app _ x) (Q.obj.map Y.hom.op (ψ.hom.app U p)) = φ.app _ (P.diff x (P.obj.map Y.hom.op p))
    rw [Torsor.diff_eq_iff, ← ψ.map_smul, P.diff_smul]
    exact NatTrans.naturality_apply ψ.hom Y.hom.op p
  refine ⟨Torsor.homOfHomOver hG ι ≫ inv (Torsor.homOfHomOver hG ι'), fun U p ↦ ?_⟩
  have h₁ : (Torsor.homOfHomOver hG ι' ≫ inv (Torsor.homOfHomOver hG ι')).hom.app U (ι'.hom.app U p) = ι'.hom.app U p := by
    rw [IsIso.hom_inv_id]
    rfl
  refine Eq.trans ?_ h₁
  exact congrArg ((inv (Torsor.homOfHomOver hG ι')).hom.app U) ((key ι U p).trans (key ι' U p).symm)

/-- XII.3.1, the equivalence relation given by `∂`: two sections of `Q/F` have the same class iff an automorphism of `Q` carries one to
the other. -/
theorem connecting_eq_iff (hG : Presieve.IsSheaf J (G ⋙ CategoryTheory.forget GrpCat)) (s s' : ∀ U, A.obj.obj U)
    (hs : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s U) = s V)
    (hs' : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (s' U) = s' V) :
    connecting H hφ s hs = connecting H hφ s' hs' ↔
      ∃ α : Q ⟶ Q, ∀ U q, π.app U q = s U → π.app U (α.hom.app U q) = s' U := by
  constructor
  · intro h
    obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 h
    -- both torsors give `Q` after extension of the group
    let ι := H.fiberTorsorHomOver hφ s hs
    let ι' := (H.fiberTorsorHomOver hφ s' hs').homComp e.hom
    obtain ⟨α, hα⟩ := exists_hom_of_homOver hG ι ι'
    refine ⟨α, fun U q hq ↦ ?_⟩
    have h₁ : α.hom.app U q = (e.hom.hom.app U ⟨q, hq⟩).1 := hα U ⟨q, hq⟩
    rw [h₁]
    exact (e.hom.hom.app U ⟨q, hq⟩).2
  · rintro ⟨α, hα⟩
    refine (Torsor.class_eq_class_iff _ _).2 ⟨asIso (toFiberTorsor H hφ ((H.fiberTorsorHomOver hφ s hs).compHom α) s' hs' ?_)⟩
    exact fun U p ↦ hα U p.1 p.2

end SGA.SGA4.ExposeXII
