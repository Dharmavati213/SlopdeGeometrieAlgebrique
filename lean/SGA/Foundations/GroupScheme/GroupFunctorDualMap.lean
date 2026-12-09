/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorDual

/-!
# The dual of a homomorphism of group functors

* `dualGroupMap`: the dual `D(u) : D(H) ⟶ D(G)` of a homomorphism `u : G ⟶ H`.
* `IsReflexive.dual`: the dual of a reflexive group functor is reflexive (SGA 3 VIII 1.0.1), by the
  triangle identity `D(β_G) ∘ β_{D(G)} = id` (`tripleDualToDual_bidualHom`). (`β_G : G ⟶ D(D(G))`
  is not a morphism of functors here: `D(G)` lives in a larger universe.)
* `dualGroupMap_bijective`: if `H` is reflexive, `u ↦ D(u)` is a bijection from the homomorphisms
  `G ⟶ H` to the homomorphisms `D(H) ⟶ D(G)` (SGA 3 VIII 1.0.1). Injectivity: `u` and `v` have the
  same image in `D(D(H))`. Surjectivity: `w : D(H) ⟶ D(G)` and `x ∈ G(T)` give the element
  `φ ↦ w(φ)(x)` of `D(D(H))(T)` (`dualPreimageAux`), which comes from a unique element of `H(T)`.

## References

* SGA 3, Exposé VIII, 1.0.1.
-/

universe w₁ w₂ v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{w₁}} (I : Cᵒᵖ ⥤ CommGrpCat.{w₂})

/-- The dual `D(u) : D(H) ⟶ D(G)` of a homomorphism `u : G ⟶ H`, on sections over `S`. -/
def dualGroupMapHom (u : G ⟶ H) (S : Cᵒᵖ) : dualSubgroup H I S →* dualSubgroup G I S where
  toFun φ := ⟨fun T f ↦ (φ.1 T f).comp (u.app T).hom, fun T T' f h x ↦ by
    change (I.map h).hom (φ.1 T f ((u.app T).hom x)) = φ.1 T' (f ≫ h) ((u.app T').hom _)
    rw [dualSubgroup.map_apply]
    exact congrArg (φ.1 T' (f ≫ h)) (NatTrans.naturality_apply u h x).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The dual `D(u) : D(H) ⟶ D(G)` of a homomorphism `u : G ⟶ H` (SGA 3 VIII 1.0). -/
def dualGroupMap (u : G ⟶ H) : dualGroup' H I ⟶ dualGroup' G I where
  app S := GrpCat.ofHom (dualGroupMapHom I u S)
  naturality _ _ _ := rfl

lemma dualGroupMap_apply (u : G ⟶ H) {S T : Cᵒᵖ} (φ : dualSubgroup H I S) (f : S ⟶ T)
    (x : G.obj T) : ((dualGroupMap I u).app S φ).1 T f x = φ.1 T f ((u.app T).hom x) := rfl

variable (H) in
/-- The canonical map `H ⟶ D(D(H))` is compatible with restriction. -/
lemma bidualHom_map {S S' : Cᵒᵖ} (g : S ⟶ S') (y : H.obj S) :
    bidualHom H I S' ((H.map g).hom y) = dualSubgroup.restrict g (bidualHom H I S y) := by
  ext T f φ
  change (show dualSubgroup H I T from φ).1 T (𝟙 T) ((H.map f).hom ((H.map g).hom y)) =
    (show dualSubgroup H I T from φ).1 T (𝟙 T) ((H.map (g ≫ f)).hom y)
  rw [H.map_comp]
  rfl

variable {I}

/-- If `H` is reflexive, `u ↦ D(u)` is injective on homomorphisms `G ⟶ H`. -/
theorem dualGroupMap_injective (hH : IsReflexive H I) :
    Function.Injective (dualGroupMap (G := G) (H := H) I) := by
  intro u v huv
  ext T x
  apply (hH T).1
  ext T' f φ
  change (show dualSubgroup H I T' from φ).1 T' (𝟙 T') ((H.map f).hom ((u.app T).hom x)) =
    (show dualSubgroup H I T' from φ).1 T' (𝟙 T') ((H.map f).hom ((v.app T).hom x))
  have := congrArg (fun w ↦ ((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom x)) huv
  change (show dualSubgroup H I T' from φ).1 T' (𝟙 T') ((u.app T').hom ((G.map f).hom x)) =
    (show dualSubgroup H I T' from φ).1 T' (𝟙 T') ((v.app T').hom ((G.map f).hom x)) at this
  have e₁ : (H.map f).hom ((u.app T).hom x) = (u.app T').hom ((G.map f).hom x) :=
    (NatTrans.naturality_apply u f x).symm
  have e₂ : (H.map f).hom ((v.app T).hom x) = (v.app T').hom ((G.map f).hom x) :=
    (NatTrans.naturality_apply v f x).symm
  rw [e₁, e₂]
  exact this

variable (I) in
/-- For `w : D(H) ⟶ D(G)` and `x ∈ G(T)`, the element `φ ↦ w(φ)(x)` of `D(D(H))(T)`. -/
def dualPreimageAux (w : dualGroup' H I ⟶ dualGroup' G I) {T : Cᵒᵖ} (x : G.obj T) :
    dualSubgroup (dualGroup' H I) I T :=
  ⟨fun T' f ↦
    { toFun := fun φ ↦ ((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom x)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun φ ψ ↦ by rw [map_mul]; rfl },
   fun T' T'' f h φ ↦ by
     change (I.map h).hom (((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom x)) =
       ((w.app T'').hom ((dualGroup' H I).map h φ)).1 T'' (𝟙 T'') ((G.map (f ≫ h)).hom x)
     have e1 := dualSubgroup.map_apply (show dualSubgroup G I T' from (w.app T').hom φ) (𝟙 T') h
       ((G.map f).hom x)
     have e2 : (w.app T'').hom ((dualGroup' H I).map h φ) =
         (dualGroup' G I).map h ((w.app T').hom φ) := NatTrans.naturality_apply w h φ
     rw [e1, e2]
     change _ = (show dualSubgroup G I T' from (w.app T').hom φ).1 T'' (h ≫ 𝟙 T'') _
     rw [Category.id_comp, Category.comp_id, G.map_comp]
     rfl⟩

lemma dualPreimageAux_apply (w : dualGroup' H I ⟶ dualGroup' G I) {T T' : Cᵒᵖ} (x : G.obj T)
    (f : T ⟶ T') (φ : dualSubgroup H I T') :
    (dualPreimageAux I w x).1 T' f φ = ((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom x) := rfl

/-- If `H` is reflexive, `u ↦ D(u)` is surjective on homomorphisms `G ⟶ H`. -/
theorem dualGroupMap_surjective (hH : IsReflexive H I) :
    Function.Surjective (dualGroupMap (G := G) (H := H) I) := by
  intro w
  choose u hu using fun T (x : G.obj T) ↦ (hH T).2 (dualPreimageAux I w x)
  have hmul (T : Cᵒᵖ) (x y : G.obj T) : u T (x * y) = u T x * u T y := by
    apply (hH T).1
    rw [map_mul, hu, hu, hu]
    ext T' f φ
    change ((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom (x * y)) =
      ((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom x) *
        ((w.app T').hom φ).1 T' (𝟙 T') ((G.map f).hom y)
    rw [map_mul, map_mul]
  have hnat (T T' : Cᵒᵖ) (g : T ⟶ T') (x : G.obj T) :
      u T' ((G.map g).hom x) = (H.map g).hom (u T x) := by
    apply (hH T').1
    rw [hu, bidualHom_map, hu]
    ext T'' f φ
    change ((w.app T'').hom φ).1 T'' (𝟙 T'') ((G.map f).hom ((G.map g).hom x)) =
      ((w.app T'').hom φ).1 T'' (𝟙 T'') ((G.map (g ≫ f)).hom x)
    rw [G.map_comp]
    rfl
  let U : G ⟶ H :=
    { app T := GrpCat.ofHom (MonoidHom.mk' (u T) (hmul T))
      naturality T T' g := by
        ext x
        exact hnat T T' g x }
  refine ⟨U, ?_⟩
  ext S φ
  refine dualSubgroup.ext fun T f x ↦ ?_
  change (show dualSubgroup H I S from φ).1 T f (u T x) =
    (show dualSubgroup G I S from (w.app S).hom φ).1 T f x
  have h1 : (show dualSubgroup H I S from φ).1 T f (u T x) =
      (bidualHom H I T (u T x)).1 T (𝟙 T) (dualSubgroup.restrict f φ) := by
    change _ = (show dualSubgroup H I S from φ).1 T (f ≫ 𝟙 T) ((H.map (𝟙 T)).hom (u T x))
    rw [Category.comp_id, H.map_id]
    rfl
  rw [h1, hu, dualPreimageAux_apply, G.map_id]
  have h2 := NatTrans.naturality_apply w f φ
  change (w.app T).hom (dualSubgroup.restrict f φ) = dualSubgroup.restrict f ((w.app S).hom φ)
    at h2
  rw [h2]
  change (show dualSubgroup G I S from (w.app S).hom φ).1 T (f ≫ 𝟙 T) x = _
  rw [Category.comp_id]

/-- **VIII 1.0.1**, the bijection: if `H` is reflexive, `u ↦ D(u)` is a bijection from the
homomorphisms `G ⟶ H` to the homomorphisms `D(H) ⟶ D(G)`. -/
theorem dualGroupMap_bijective (hH : IsReflexive H I) :
    Function.Bijective (dualGroupMap (G := G) (H := H) I) :=
  ⟨dualGroupMap_injective hH, dualGroupMap_surjective hH⟩

section DualReflexive

variable {G : Cᵒᵖ ⥤ GrpCat.{w₁}} (I : Cᵒᵖ ⥤ CommGrpCat.{w₂})

/-- A section of `D(G)` as an element of the subgroup. -/
abbrev ofDualObj {S : Cᵒᵖ} (φ : (dualGroup' G I).obj S) : dualSubgroup G I S := φ

/-- An element of the subgroup as a section of `D(G)`. -/
abbrev toDualObj {S : Cᵒᵖ} (φ : dualSubgroup G I S) : (dualGroup' G I).obj S := φ

lemma restrict_ofDualObj {S S' : Cᵒᵖ} (g : S ⟶ S') (φ : (dualGroup' G I).obj S) :
    ofDualObj I ((dualGroup' G I).map g φ) = dualSubgroup.restrict g (ofDualObj I φ) := rfl

variable (G) in
/-- Precomposition with `G ⟶ D(D(G))`: the map `D(D(D(G))) → D(G)`, on sections over `S`. -/
def tripleDualToDual (S : Cᵒᵖ) :
    dualSubgroup (dualGroup' (dualGroup' G I) I) I S →* dualSubgroup G I S where
  toFun χ := ⟨fun T f ↦
      (χ.1 T f).comp ((MonoidHom.id _).comp (bidualHom G I T)), fun T T' f h x ↦ by
    have e1 := dualSubgroup.map_apply χ f h (toDualObj I (bidualHom G I T x))
    have e2 : (dualGroup' (dualGroup' G I) I).map h (toDualObj I (bidualHom G I T x)) =
        toDualObj I (bidualHom G I T' ((G.map h).hom x)) := by
      rw [bidualHom_map]
      rfl
    exact e1.trans (congrArg (χ.1 T' (f ≫ h)) e2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (G) in
/-- The triangle identity: `D(β_G) ∘ β_{D(G)}` is the identity of `D(G)`. -/
lemma tripleDualToDual_bidualHom (S : Cᵒᵖ) (φ : dualSubgroup G I S) :
    tripleDualToDual G I S (bidualHom (dualGroup' G I) I S (toDualObj I φ)) = φ := by
  refine dualSubgroup.ext fun T f x ↦ ?_
  change (ofDualObj I ((dualGroup' G I).map f (toDualObj I φ))).1 T (𝟙 T)
    ((G.map (𝟙 T)).hom x) = φ.1 T f x
  rw [G.map_id, restrict_ofDualObj, dualSubgroup.restrict_apply, Category.comp_id]
  rfl

/-- **SGA 3 VIII 1.0.1**: the dual of a reflexive group functor is reflexive. -/
theorem IsReflexive.dual (h : IsReflexive G I) : IsReflexive (dualGroup' G I) I := by
  intro S
  refine ⟨fun φ ψ e ↦ ?_, fun χ ↦ ⟨toDualObj I (tripleDualToDual G I S χ), ?_⟩⟩
  · have h1 := tripleDualToDual_bidualHom G I S (ofDualObj I φ)
    have h2 := tripleDualToDual_bidualHom G I S (ofDualObj I ψ)
    change tripleDualToDual G I S (bidualHom (dualGroup' G I) I S φ) = _ at h1
    change tripleDualToDual G I S (bidualHom (dualGroup' G I) I S ψ) = _ at h2
    rw [e] at h1
    exact h1.symm.trans h2
  · refine dualSubgroup.ext fun T f ρ ↦ ?_
    obtain ⟨x, rfl⟩ := (h T).2 ρ
    change (ofDualObj I ((dualGroup' G I).map f
      (toDualObj I (tripleDualToDual G I S χ)))).1 T (𝟙 T) ((G.map (𝟙 T)).hom x) =
        χ.1 T f (toDualObj I (bidualHom G I T x))
    rw [G.map_id, restrict_ofDualObj, dualSubgroup.restrict_apply, Category.comp_id]
    rfl

end DualReflexive

end CategoryTheory
