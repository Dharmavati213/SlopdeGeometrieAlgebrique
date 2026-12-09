/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorDualMap

/-!
# Reflexivity of group functors is local

Let `β_G : G ⟶ D(D(G))` be the canonical map (`bidualHom`).

* `bijective_bidualHom_of_iso`, `bijective_bidualHom_of_objIso`: the bijectivity of `β_G` at `S`
  does not change if `G` or `S` is replaced by an isomorphic one (`bidualHom_naturality`).
* `dualSubgroupOverMapEquiv`, `dualOverMapIso`: for `f : U ⟶ S`, the formation of `D(G)` commutes
  with restriction along `Over.map f : Over U ⥤ Over S` (compare SGA 3 VIII 1.0.3,
  `dualSubgroupOverEquiv`). An object `T` over `f_! T₀` is `f_!` of an object over `T₀`, up to a
  canonical isomorphism (`OverMapLift`).
* `bijective_bidualHom_overMap_iff`: so `β_G` is bijective at `f_! T₀` iff `β` of the restriction of
  `G` to `Over U` is bijective at `T₀`.

This is used for SGA 3 VIII 1.4: a locally diagonalizable group is reflexive.
-/

universe w₁ w₂ v u

open CategoryTheory Opposite

namespace CategoryTheory

section Iso

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{w₁}} (I : Cᵒᵖ ⥤ CommGrpCat.{w₂})

/-- The canonical map to the bidual is natural in the group functor:
`β_H ∘ u = D(D(u)) ∘ β_G`. -/
lemma bidualHom_naturality (u : G ⟶ H) (S : Cᵒᵖ) (x : G.obj S) :
    bidualHom H I S ((u.app S).hom x) =
      dualGroupMapHom I (dualGroupMap I u) S (bidualHom G I S x) := by
  ext T f φ
  change (show dualSubgroup H I T from φ).1 T (𝟙 T) ((H.map f).hom ((u.app S).hom x)) =
    (show dualSubgroup H I T from φ).1 T (𝟙 T) ((u.app T).hom ((G.map f).hom x))
  rw [NatTrans.naturality_apply u f x]

/-- The dual of an isomorphism is bijective on sections. -/
lemma bijective_dualGroupMapHom_of_iso (e : G ≅ H) (S : Cᵒᵖ) :
    Function.Bijective (dualGroupMapHom I e.hom S) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨dualGroupMapHom I e.inv S, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · refine dualSubgroup.ext fun T f y ↦ ?_
    change φ.1 T f ((e.inv.app T ≫ e.hom.app T).hom y) = φ.1 T f y
    rw [Iso.inv_hom_id_app]
    rfl
  · refine dualSubgroup.ext fun T f y ↦ ?_
    change φ.1 T f ((e.hom.app T ≫ e.inv.app T).hom y) = φ.1 T f y
    rw [Iso.hom_inv_id_app]
    rfl

/-- The dual `D(H) ≅ D(G)` of an isomorphism `G ≅ H`. -/
def dualGroupMapIso (e : G ≅ H) : dualGroup' H I ≅ dualGroup' G I where
  hom := dualGroupMap I e.hom
  inv := dualGroupMap I e.inv
  hom_inv_id := by
    ext S φ
    refine dualSubgroup.ext fun T f y ↦ ?_
    change (show dualSubgroup H I S from φ).1 T f ((e.inv.app T ≫ e.hom.app T).hom y) =
      (show dualSubgroup H I S from φ).1 T f y
    rw [Iso.inv_hom_id_app]
    rfl
  inv_hom_id := by
    ext S φ
    refine dualSubgroup.ext fun T f y ↦ ?_
    change (show dualSubgroup G I S from φ).1 T f ((e.hom.app T ≫ e.inv.app T).hom y) =
      (show dualSubgroup G I S from φ).1 T f y
    rw [Iso.hom_inv_id_app]
    rfl

/-- Bijectivity of `β_G` at `S` is invariant under isomorphism of group functors. -/
lemma bijective_bidualHom_of_iso (e : G ≅ H) {S : Cᵒᵖ}
    (h : Function.Bijective (bidualHom G I S)) : Function.Bijective (bidualHom H I S) := by
  have h1 : Function.Bijective (e.hom.app S).hom := (e.app S).groupIsoToMulEquiv.bijective
  have hc : bidualHom H I S ∘ (e.hom.app S).hom =
      dualGroupMapHom I (dualGroupMap I e.hom) S ∘ bidualHom G I S :=
    funext (bidualHom_naturality I e.hom S)
  rw [← Function.Bijective.of_comp_iff _ h1, hc]
  exact (bijective_dualGroupMapHom_of_iso I (dualGroupMapIso I e) S).comp h

variable (G) in
/-- Bijectivity of `β_G` is invariant under isomorphism of the base object. -/
lemma bijective_bidualHom_of_objIso {S S' : Cᵒᵖ} (e : S ≅ S')
    (h : Function.Bijective (bidualHom G I S)) : Function.Bijective (bidualHom G I S') := by
  have h1 : Function.Bijective (G.map e.hom).hom := (G.mapIso e).groupIsoToMulEquiv.bijective
  have h2 : Function.Bijective
      (dualSubgroup.restrict (G := dualGroup' G I) (I := I) e.hom) :=
    ((dualGroup (dualGroup' G I) I).mapIso e).commGroupIsoToMulEquiv.bijective
  have hc : bidualHom G I S' ∘ (G.map e.hom).hom =
      dualSubgroup.restrict e.hom ∘ bidualHom G I S :=
    funext (bidualHom_map G I e.hom)
  rw [← Function.Bijective.of_comp_iff _ h1, hc]
  exact h2.comp h

end Iso

section OverMap

variable {C : Type u} [Category.{v} C] {U S : C} (f : U ⟶ S)

namespace OverMapLift

variable {f} {T₀ : Over U} {T : Over S} (g : T ⟶ (Over.map f).obj T₀)

/-- The object over `U` through which a map `g : T ⟶ f_! T₀` factors: `T` itself, over `U`. -/
abbrev obj : Over U := Over.mk (g.left ≫ T₀.hom)

/-- The map `obj g ⟶ T₀` over `U`. -/
abbrev hom : obj g ⟶ T₀ := Over.homMk g.left

/-- `f_!(obj g) ≅ T` over `S`. -/
def iso : (Over.map f).obj (obj g) ≅ T :=
  Over.isoMk (Iso.refl _) (by simp [← Over.w g])

@[simp] lemma iso_hom_left : (iso g).hom.left = 𝟙 _ := rfl

@[simp] lemma iso_inv_left : (iso g).inv.left = 𝟙 _ := rfl

end OverMapLift

variable (G : (Over S)ᵒᵖ ⥤ GrpCat.{w₁}) (I : (Over S)ᵒᵖ ⥤ CommGrpCat.{w₂})

variable {G I} in
/-- The restriction of `φ ∈ D(G)(f_! T₀)` to the objects over `U`. -/
def dualSubgroupOverMapRestrict (T₀ : (Over U)ᵒᵖ) :
    dualSubgroup G I ((Over.map f).op.obj T₀) →*
      dualSubgroup ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀ where
  toFun ψ := ⟨fun T₁ h ↦ ψ.1 ((Over.map f).op.obj T₁) ((Over.map f).op.map h),
    fun T₁ T₂ h k x ↦ by
      refine (dualSubgroup.map_apply ψ ((Over.map f).op.map h) ((Over.map f).op.map k) x).trans ?_
      change _ = ψ.1 _ ((Over.map f).op.map (h ≫ k)) _
      rw [Functor.map_comp]
      rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma dualSubgroupOverMapRestrict_apply {T₀ : (Over U)ᵒᵖ}
    (ψ : dualSubgroup G I ((Over.map f).op.obj T₀)) {T₁ : (Over U)ᵒᵖ} (h : T₀ ⟶ T₁)
    (x : G.obj ((Over.map f).op.obj T₁)) :
    (dualSubgroupOverMapRestrict f T₀ ψ).1 T₁ h x =
      ψ.1 ((Over.map f).op.obj T₁) ((Over.map f).op.map h) x := rfl

variable {G I} in
private lemma map_map_apply {T₁ T₂ T₃ : (Over S)ᵒᵖ} (p : T₁ ⟶ T₂) (q : T₂ ⟶ T₃)
    (z : I.obj T₁) : (I.map q).hom ((I.map p).hom z) = (I.map (p ≫ q)).hom z := by
  rw [I.map_comp]
  rfl

variable {G I} in
private lemma map_map_apply' {T₁ T₂ T₃ : (Over S)ᵒᵖ} (p : T₁ ⟶ T₂) (q : T₂ ⟶ T₃)
    (z : G.obj T₁) : (G.map q).hom ((G.map p).hom z) = (G.map (p ≫ q)).hom z := by
  rw [G.map_comp]
  rfl

variable {G I} in
/-- The extension of a homomorphism over `U` to all objects over `f_! T₀`. -/
def dualSubgroupOverMapExtend (T₀ : (Over U)ᵒᵖ)
    (φ : dualSubgroup ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀) :
    dualSubgroup G I ((Over.map f).op.obj T₀) :=
  ⟨fun T g ↦ (I.map (OverMapLift.iso g.unop).inv.op).hom.comp
      ((φ.1 (op (OverMapLift.obj g.unop)) (OverMapLift.hom g.unop).op).comp
        (G.map (OverMapLift.iso g.unop).hom.op).hom), fun T T' g h x ↦ by
    let m : OverMapLift.obj (g ≫ h).unop ⟶ OverMapLift.obj g.unop :=
      Over.homMk h.unop.left (by simp)
    have hm : (OverMapLift.hom (g ≫ h).unop).op = (OverMapLift.hom g.unop).op ≫ m.op :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [m]))
    have hφ := dualSubgroup.map_apply φ (OverMapLift.hom g.unop).op m.op
      ((G.map (OverMapLift.iso g.unop).hom.op).hom x)
    have eG : (OverMapLift.iso g.unop).hom.op ≫ ((Over.map f).map m).op =
        h ≫ (OverMapLift.iso (g ≫ h).unop).hom.op :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [m]))
    have eI : (OverMapLift.iso g.unop).inv.op ≫ h =
        ((Over.map f).map m).op ≫ (OverMapLift.iso (g ≫ h).unop).inv.op :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [m]))
    change (I.map h).hom ((I.map (OverMapLift.iso g.unop).inv.op).hom (φ.1 _ _ _)) =
      (I.map (OverMapLift.iso (g ≫ h).unop).inv.op).hom (φ.1 _ _
        ((G.map (OverMapLift.iso (g ≫ h).unop).hom.op).hom ((G.map h).hom x)))
    rw [map_map_apply, eI, ← map_map_apply]
    congr 1
    refine hφ.trans ?_
    rw [← hm]
    congr 1
    change (G.map ((Over.map f).map m).op).hom ((G.map _).hom x) = _
    rw [map_map_apply', map_map_apply', eG]⟩

lemma dualSubgroupOverMapExtend_apply {T₀ : (Over U)ᵒᵖ}
    (φ : dualSubgroup ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀) {T : (Over S)ᵒᵖ}
    (g : (Over.map f).op.obj T₀ ⟶ T) (x : G.obj T) :
    (dualSubgroupOverMapExtend f T₀ φ).1 T g x =
      (I.map (OverMapLift.iso g.unop).inv.op).hom
        (φ.1 (op (OverMapLift.obj g.unop)) (OverMapLift.hom g.unop).op
          ((G.map (OverMapLift.iso g.unop).hom.op).hom x)) := rfl

/-- The homomorphisms `G_T ⟶ I_T` over `f_! T₀` are those over `T₀`: the formation of `D(G)`
commutes with restriction along `Over.map f`. -/
def dualSubgroupOverMapEquiv (T₀ : (Over U)ᵒᵖ) :
    dualSubgroup G I ((Over.map f).op.obj T₀) ≃*
      dualSubgroup ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀ where
  toFun := dualSubgroupOverMapRestrict f T₀
  invFun := dualSubgroupOverMapExtend f T₀
  left_inv ψ := by
    refine dualSubgroup.ext fun T g x ↦ ?_
    rw [dualSubgroupOverMapExtend_apply, dualSubgroupOverMapRestrict_apply]
    have hψ := dualSubgroup.map_apply ψ ((Over.map f).op.map (OverMapLift.hom g.unop).op)
      (OverMapLift.iso g.unop).inv.op ((G.map (OverMapLift.iso g.unop).hom.op).hom x)
    have e1 : (Over.map f).op.map (OverMapLift.hom g.unop).op ≫ (OverMapLift.iso g.unop).inv.op =
        g := Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp))
    rw [hψ, e1, map_map_apply', ← op_comp, Iso.inv_hom_id, op_id, G.map_id]
    rfl
  right_inv φ := by
    refine dualSubgroup.ext fun T₁ h x ↦ ?_
    rw [dualSubgroupOverMapRestrict_apply, dualSubgroupOverMapExtend_apply]
    let g := (Over.map f).op.map h
    let k : T₁.unop ⟶ OverMapLift.obj g.unop := Over.homMk (𝟙 _) (by simp [g, Over.w h.unop])
    have hk : (OverMapLift.hom g.unop).op ≫ k.op = h :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [k, g]))
    have hφ := dualSubgroup.map_apply φ (OverMapLift.hom g.unop).op k.op
      ((G.map (OverMapLift.iso g.unop).hom.op).hom x)
    have eI : (OverMapLift.iso g.unop).inv.op = ((Over.map f).map k).op :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [k, g]))
    have eG : (OverMapLift.iso g.unop).hom.op ≫ ((Over.map f).map k).op = 𝟙 _ :=
      Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [k, g]))
    change (I.map (OverMapLift.iso g.unop).inv.op).hom _ = _
    rw [eI]
    change (((Over.map f).op ⋙ I).map k.op).hom _ = _
    rw [hφ, hk]
    change φ.1 T₁ h ((G.map ((Over.map f).map k).op).hom
      ((G.map (OverMapLift.iso g.unop).hom.op).hom x)) = _
    rw [map_map_apply', eG, G.map_id]
    rfl
  map_mul' := map_mul (dualSubgroupOverMapRestrict f T₀)

/-- The formation of `D(G)` commutes with restriction along `Over.map f`, as functors. -/
def dualOverMapIso :
    (Over.map f).op ⋙ dualGroup' G I ≅ dualGroup' ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) :=
  NatIso.ofComponents (fun T₀ ↦ (dualSubgroupOverMapEquiv f G I T₀).toGrpIso) fun {T₁ T₂} k ↦ by
    ext ψ
    refine dualSubgroup.ext fun T₃ h x ↦ ?_
    change (show dualSubgroup G I ((Over.map f).op.obj T₁) from ψ).1 _
        ((Over.map f).op.map k ≫ (Over.map f).op.map h) x =
      (show dualSubgroup G I ((Over.map f).op.obj T₁) from ψ).1 _ ((Over.map f).op.map (k ≫ h)) x
    rw [Functor.map_comp]

lemma dualOverMapIso_inv_apply {T₀ : (Over U)ᵒᵖ}
    (φ : dualSubgroup ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀) :
    ((dualOverMapIso f G I).inv.app T₀).hom φ = dualSubgroupOverMapExtend f T₀ φ := rfl

/-- `β_G` is bijective at `f_! T₀` iff the map `β` of the restriction of `G` to the objects over `U`
is bijective at `T₀`. -/
theorem bijective_bidualHom_overMap_iff (T₀ : (Over U)ᵒᵖ) :
    Function.Bijective (bidualHom ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀) ↔
      Function.Bijective (bidualHom G I ((Over.map f).op.obj T₀)) := by
  let e₁ := dualSubgroupOverMapEquiv f (dualGroup' G I) I T₀
  let e₂ := dualGroupMapHom ((Over.map f).op ⋙ I) (dualOverMapIso f G I).inv T₀
  have he₂ : Function.Bijective e₂ :=
    bijective_dualGroupMapHom_of_iso _ (dualOverMapIso f G I).symm T₀
  have hc : ⇑(bidualHom ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₀) =
      e₂ ∘ e₁ ∘ bidualHom G I ((Over.map f).op.obj T₀) := by
    funext x
    refine dualSubgroup.ext fun T₁ h φ ↦ ?_
    have h1 := congrArg (fun ψ ↦ ψ.1 T₁ (𝟙 T₁) ((G.map ((Over.map f).op.map h)).hom x))
      ((dualSubgroupOverMapEquiv f G I T₁).apply_symm_apply φ)
    change (show dualSubgroup ((Over.map f).op ⋙ G) ((Over.map f).op ⋙ I) T₁ from φ).1 T₁ (𝟙 T₁)
        ((G.map ((Over.map f).op.map h)).hom x) =
      (dualSubgroupOverMapExtend f T₁ φ).1 ((Over.map f).op.obj T₁) (𝟙 _)
        ((G.map ((Over.map f).op.map h)).hom x)
    refine h1.symm.trans ?_
    change (dualSubgroupOverMapExtend f T₁ φ).1 _ ((Over.map f).op.map (𝟙 T₁)) _ = _
    rw [Functor.map_id]
  rw [hc]
  exact ⟨fun h ↦ (Function.Bijective.of_comp_iff' (he₂.comp e₁.bijective) _).mp h,
    fun h ↦ (he₂.comp e₁.bijective).comp h⟩

end OverMap

end CategoryTheory
