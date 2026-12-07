/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyCovering

/-!
# SGA 1, Exposé XI.2: lifting morphisms of coverings through a covering

Tools for the disconnected principal coverings of an abelian variety (`AbelianVarietyExtension`).

The lifting criterion `exists_lift_of_forall_smul_eq_of_apply` (`SerreLang`) lifts a morphism
`u : T ⟶ S` from a *connected* scheme through an étale covering `Y ⟶ S`. Here the source is an
étale covering `Z ⟶ T` of a connected scheme `T`, not necessarily connected: the morphisms
`f : Z ⟶ Y` over `u` correspond to the maps of fibres `F_t(Z) → F_s(Y)` which are equivariant
along `u_* : π₁(T, t) → π₁(S, s)` (V.6.1 for `Z` and `u^• Y`).

* `fiberPush`, `fiberPush_smul`: a morphism `f : Z ⟶ Y` over `u` induces such an equivariant map;
* `exists_hom_of_fiberMap`: every equivariant map of fibres comes from a morphism over `u`;
* `hom_ext_of_fiberPoint`: a morphism over `u` is determined by the map of fibres;
* `pointedMap_mul_eq`: on an H-space `X` over an algebraically closed field (proper, connected,
  reduced), the multiplication induces `τ ↦ pr₁_* τ · pr₂_* τ` on `π₁(X ×ₖ X)`, by the Künneth
  formula X.1.7. SGA uses it in XI.2 to see that every class of `H¹(A, G)` is primitive.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeXI

section FiberPush

variable {Ω : Type u} [Field Ω] {S T : Scheme.{u}}

@[simp]
lemma fiberMk_fiberPoint {s : Spec (.of Ω) ⟶ S} (X : ExposeV.FEt S)
    (x : (ExposeV.FEt.fiber Ω s).obj X) (h : ExposeV.FEt.fiberPoint Ω x ≫ X.hom = s) :
    fiberMk X (ExposeV.FEt.fiberPoint Ω x) h = x :=
  ExposeV.FEt.fiber_ext_point Ω (fiberPoint_fiberMk _ _ _)

variable (u : T ⟶ S) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S} (h : t ≫ u = s)
  {Z : ExposeV.FEt T} {Y : ExposeV.FEt S}

/-- The morphism `Z ⟶ u^• Y` of étale coverings of `T` defined by a morphism `f : Z ⟶ Y` over
`u : T ⟶ S`. -/
noncomputable def homPullbackOfHom (f : Z.left ⟶ Y.left) (hf : f ≫ Y.hom = Z.hom ≫ u) :
    Z ⟶ (ExposeV.FEt.pullback u).obj Y :=
  MorphismProperty.Over.homMk (pullback.lift (f := (Y.hom : Y.left ⟶ S)) f Z.hom hf)
    (pullback.lift_snd _ _ _)

lemma homPullbackOfHom_left_proj (f : Z.left ⟶ Y.left) (hf : f ≫ Y.hom = Z.hom ≫ u) :
    (homPullbackOfHom u f hf).left ≫ ExposeV.FEt.proj u Y = f :=
  pullback.lift_fst _ _ _

include h in
lemma fiberPoint_comp_comp (f : Z.left ⟶ Y.left) (hf : f ≫ Y.hom = Z.hom ≫ u)
    (z : (ExposeV.FEt.fiber Ω t).obj Z) : (ExposeV.FEt.fiberPoint Ω z ≫ f) ≫ Y.hom = s := by
  rw [Category.assoc, hf, ← Category.assoc, ExposeV.FEt.fiberPoint_comp, h]

/-- The map of fibres `F_t(Z) → F_s(Y)` induced by a morphism `f : Z ⟶ Y` of coverings over
`u : T ⟶ S`, `t ≫ u = s`. -/
noncomputable def fiberPush (f : Z.left ⟶ Y.left) (hf : f ≫ Y.hom = Z.hom ≫ u)
    (z : (ExposeV.FEt.fiber Ω t).obj Z) : (ExposeV.FEt.fiber Ω s).obj Y :=
  fiberMk Y (ExposeV.FEt.fiberPoint Ω z ≫ f) (fiberPoint_comp_comp u h f hf z)

@[simp]
lemma fiberPoint_fiberPush (f : Z.left ⟶ Y.left) (hf : f ≫ Y.hom = Z.hom ≫ u)
    (z : (ExposeV.FEt.fiber Ω t).obj Z) :
    ExposeV.FEt.fiberPoint Ω (fiberPush u h f hf z) = ExposeV.FEt.fiberPoint Ω z ≫ f :=
  fiberPoint_fiberMk _ _ _

/-- The identification `F_t(u^• Y) ≅ F_s(Y)` used by `pointedMap`. -/
noncomputable abbrev pullbackFiberIso' :
    ExposeV.FEt.pullback u ⋙ ExposeV.FEt.fiber Ω t ≅ ExposeV.FEt.fiber Ω s :=
  ExposeV.FEt.pullbackFiberIso Ω u t ≪≫ ExposeV.FEt.fiberCongr Ω h

lemma fiberPoint_pullbackFiberIso'_hom (w : (ExposeV.FEt.fiber Ω t).obj
    ((ExposeV.FEt.pullback u).obj Y)) :
    ExposeV.FEt.fiberPoint Ω ((pullbackFiberIso' u h).hom.app Y w) =
      ExposeV.FEt.fiberPoint Ω w ≫ ExposeV.FEt.proj u Y := by
  change ExposeV.FEt.fiberPoint Ω ((ExposeV.FEt.fiberCongr Ω h).hom.app Y
    ((ExposeV.FEt.pullbackFiberIso Ω u t).hom.app Y w)) = _
  rw [ExposeV.FEt.fiberPoint_fiberCongr, ExposeV.FEt.fiberPoint_pullbackFiberIso]

/-- `u_* σ` acts on `F_s(Y)` as `σ` acts on `F_t(u^• Y)`. -/
lemma pointedMap_smul_pullbackFiberIso'_hom (σ : ExposeV.etaleFundamentalGroup Ω t)
    (w : (ExposeV.FEt.fiber Ω t).obj ((ExposeV.FEt.pullback u).obj Y)) :
    pointedMap Ω u t s h σ • (pullbackFiberIso' u h).hom.app Y w =
      (pullbackFiberIso' u h).hom.app Y (σ • w) := by
  change (pullbackFiberIso' u h).hom.app Y (σ.hom.app _
    ((pullbackFiberIso' u h).inv.app Y ((pullbackFiberIso' u h).hom.app Y w))) = _
  exact congrArg (fun x ↦ (pullbackFiberIso' u h).hom.app Y (σ.hom.app _ x))
    (FintypeCat.hom_inv_id_apply ((pullbackFiberIso' u h).app Y) w)

lemma pullbackFiberIso'_hom_map_homPullbackOfHom (f : Z.left ⟶ Y.left)
    (hf : f ≫ Y.hom = Z.hom ≫ u) (z : (ExposeV.FEt.fiber Ω t).obj Z) :
    (pullbackFiberIso' u h).hom.app Y
      ((ExposeV.FEt.fiber Ω t).map (homPullbackOfHom u f hf) z) = fiberPush u h f hf z := by
  apply ExposeV.FEt.fiber_ext_point Ω
  rw [fiberPoint_pullbackFiberIso'_hom, ExposeV.FEt.fiberPoint_map, Category.assoc,
    homPullbackOfHom_left_proj, fiberPoint_fiberPush]

/-- V.6.1 over a morphism of base schemes: the map of fibres induced by a morphism of coverings
over `u : T ⟶ S` is equivariant along `u_* : π₁(T, t) → π₁(S, s)`. -/
theorem fiberPush_smul (f : Z.left ⟶ Y.left) (hf : f ≫ Y.hom = Z.hom ≫ u)
    (σ : ExposeV.etaleFundamentalGroup Ω t) (z : (ExposeV.FEt.fiber Ω t).obj Z) :
    fiberPush u h f hf (σ • z) = pointedMap Ω u t s h σ • fiberPush u h f hf z := by
  rw [← pullbackFiberIso'_hom_map_homPullbackOfHom, ← pullbackFiberIso'_hom_map_homPullbackOfHom,
    pointedMap_smul_pullbackFiberIso'_hom]
  exact congrArg _ (mulAction_naturality _ σ _ z).symm

variable [IsSepClosed Ω] [ConnectedSpace T]

/-- V.6.1 over a morphism of base schemes, uniqueness: a morphism of coverings `Z ⟶ Y` over
`u : T ⟶ S`, `T` connected, is determined by its values on the geometric points of the fibre of
`Z` at `t`. -/
theorem hom_ext_of_fiberPoint (t : Spec (.of Ω) ⟶ T) {f f' : Z.left ⟶ Y.left}
    (hf : f ≫ Y.hom = Z.hom ≫ u) (hf' : f' ≫ Y.hom = Z.hom ≫ u)
    (hz : ∀ z : (ExposeV.FEt.fiber Ω t).obj Z,
      ExposeV.FEt.fiberPoint Ω z ≫ f = ExposeV.FEt.fiberPoint Ω z ≫ f') : f = f' := by
  have hmap : (ExposeV.FEt.fiber Ω t).map (homPullbackOfHom u f hf) =
      (ExposeV.FEt.fiber Ω t).map (homPullbackOfHom u f' hf') := by
    ext z
    apply ExposeV.FEt.fiber_ext_pullback Ω u
    rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map, Category.assoc, Category.assoc,
      homPullbackOfHom_left_proj, homPullbackOfHom_left_proj, hz]
  have := (ExposeV.FEt.fiber Ω t).map_injective hmap
  rw [← homPullbackOfHom_left_proj u f hf, ← homPullbackOfHom_left_proj u f' hf', this]

/-- V.6.1 over a morphism of base schemes, existence: let `Z` be an étale covering of a connected
scheme `T`, `Y` an étale covering of `S` and `u : T ⟶ S` with `t ≫ u = s`. Every map of fibres
`F_t(Z) → F_s(Y)` which is equivariant along `u_* : π₁(T, t) → π₁(S, s)` is induced by a
morphism `Z ⟶ Y` over `u`. For `Z = T` this is the lifting criterion
`exists_lift_of_forall_smul_eq_of_apply`. -/
theorem exists_hom_of_fiberMap (θ : (ExposeV.FEt.fiber Ω t).obj Z → (ExposeV.FEt.fiber Ω s).obj Y)
    (hθ : ∀ (σ : ExposeV.etaleFundamentalGroup Ω t) z, θ (σ • z) = pointedMap Ω u t s h σ • θ z) :
    ∃ f : Z.left ⟶ Y.left, f ≫ Y.hom = Z.hom ≫ u ∧
      ∀ z, ExposeV.FEt.fiberPoint Ω z ≫ f = ExposeV.FEt.fiberPoint Ω (θ z) := by
  let E := pullbackFiberIso' (Ω := Ω) u h
  have hE (y : (ExposeV.FEt.fiber Ω s).obj Y) : E.hom.app Y (E.inv.app Y y) = y :=
    FintypeCat.inv_hom_id_apply (E.app Y) y
  let ψ : (functorToAction (ExposeV.FEt.fiber Ω t)).obj Z ⟶
      (functorToAction (ExposeV.FEt.fiber Ω t)).obj ((ExposeV.FEt.pullback u).obj Y) :=
    { hom := FintypeCat.homMk fun z ↦ E.inv.app Y (θ z)
      comm := fun σ ↦ by
        ext (z : (ExposeV.FEt.fiber Ω t).obj Z)
        change E.inv.app Y (θ (σ • z)) = σ • E.inv.app Y (θ z)
        apply ((ConcreteCategory.isIso_iff_bijective (E.hom.app Y)).mp inferInstance).1
        rw [hE, ← pointedMap_smul_pullbackFiberIso'_hom, hE, hθ] }
  obtain ⟨g, hg⟩ := (functorToAction (ExposeV.FEt.fiber Ω t)).map_surjective ψ
  have hgz (z : (ExposeV.FEt.fiber Ω t).obj Z) :
      (ExposeV.FEt.fiber Ω t).map g z = E.inv.app Y (θ z) := congrArg (fun k ↦ k.hom z) hg
  refine ⟨g.left ≫ ExposeV.FEt.proj u Y, ?_, fun z ↦ ?_⟩
  · have hY : ExposeV.FEt.proj u Y ≫ Y.hom = ((ExposeV.FEt.pullback u).obj Y).hom ≫ u :=
      pullback.condition
    rw [Category.assoc, hY, ← Category.assoc, MorphismProperty.Over.w g]
  · rw [← Category.assoc, ← ExposeV.FEt.fiberPoint_map, hgz,
      ← fiberPoint_pullbackFiberIso'_hom u h, hE]

end FiberPush

section Kunneth

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- XI.2: on an H-space `X` (proper, connected and reduced over `k`, with unit `e` and
multiplication `m`), the multiplication induces `τ ↦ pr₁_* τ · pr₂_* τ` on `π₁(X ×ₖ X, (e, e))`.
By the Künneth formula X.1.7, `τ` is the product of the images of `pr₁_* τ` and `pr₂_* τ` under
the two axes, on which `m` is the identity. -/
theorem pointedMap_mul_eq {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsProper sX]
    [IsReduced X] [ConnectedSpace X] (e : Spec (.of k) ⟶ X) (he : e ≫ sX = 𝟙 _)
    (m : pullback sX sX ⟶ X)
    (hm₁ : pullback.lift (𝟙 X) (sX ≫ e) (by simp [he]) ≫ m = 𝟙 X)
    (hm₂ : pullback.lift (sX ≫ e) (𝟙 X) (by simp [he]) ≫ m = 𝟙 X)
    (c : Spec (.of k) ⟶ pullback sX sX) (hcf : c ≫ pullback.fst sX sX = e)
    (hcs : c ≫ pullback.snd sX sX = e) (hcm : c ≫ m = e)
    (τ : ExposeV.etaleFundamentalGroup k c) :
    pointedMap k m c e hcm τ = pointedMap k (pullback.fst sX sX) c e hcf τ *
      pointedMap k (pullback.snd sX sX) c e hcs τ := by
  have hc := mul_comm_of_hSpace sX e he m hm₁ hm₂
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  let i₁ : X ⟶ pullback sX sX := pullback.lift (𝟙 X) (sX ≫ e) (by simp [he])
  let i₂ : X ⟶ pullback sX sX := pullback.lift (sX ≫ e) (𝟙 X) (by simp [he])
  have hi₁₁ : i₁ ≫ pullback.fst sX sX = 𝟙 X := pullback.lift_fst _ _ _
  have hi₁₂ : i₁ ≫ pullback.snd sX sX = sX ≫ e := pullback.lift_snd _ _ _
  have hi₂₁ : i₂ ≫ pullback.fst sX sX = sX ≫ e := pullback.lift_fst _ _ _
  have hi₂₂ : i₂ ≫ pullback.snd sX sX = 𝟙 X := pullback.lift_snd _ _ _
  have hee : e ≫ sX ≫ e = e := by rw [← Category.assoc, he, Category.id_comp]
  have h₁ : e ≫ i₁ = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, hi₁₁, Category.comp_id, hcf]
    · rw [Category.assoc, hi₁₂, hee, hcs]
  have h₂ : e ≫ i₂ = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, hi₂₁, hee, hcf]
    · rw [Category.assoc, hi₂₂, Category.comp_id, hcs]
  have hconst (h' : e ≫ sX ≫ e = e) (x : ExposeV.etaleFundamentalGroup k e) :
      pointedMap k (sX ≫ e) e e h' x = 1 :=
    pointedMap_comp_eq_one k sX e e e h' hc x
  -- By X.1.7, an element of `π₁(X ×ₖ X, c)` is determined by its two projections.
  have hinj (τ τ' : ExposeV.etaleFundamentalGroup k c)
      (h₁ : pointedMap k (pullback.fst sX sX) c e hcf τ =
        pointedMap k (pullback.fst sX sX) c e hcf τ')
      (h₂ : pointedMap k (pullback.snd sX sX) c e hcs τ =
        pointedMap k (pullback.snd sX sX) c e hcs τ') : τ = τ' := by
    have hΦ := ExposeX.bijective_map_prod sX sX c (by rw [reassoc_of% hcs, he])
    rw [pointedMap_eq] at h₁ h₂
    apply hΦ.1
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq]
      at h₁ h₂
    simp only [MonoidHom.prod_apply, h₁, h₂]
  set a := pointedMap k (pullback.fst sX sX) c e hcf τ
  set b := pointedMap k (pullback.snd sX sX) c e hcs τ
  have key : τ = pointedMap k i₁ e c h₁ a * pointedMap k i₂ e c h₂ b := by
    apply hinj
    · rw [map_mul,
        pointedMap_pointedMap i₁ _ e c e h₁ hcf (by rw [hi₁₁, Category.comp_id]) hc,
        pointedMap_pointedMap i₂ _ e c e h₂ hcf (by rw [hi₂₁, hee]) hc,
        pointedMap_of_eq k hi₁₁ e e _ (Category.comp_id e),
        pointedMap_of_eq k hi₂₁ e e _ hee, pointedMap_id e _ hc, hconst, mul_one]
    · rw [map_mul,
        pointedMap_pointedMap i₁ _ e c e h₁ hcs (by rw [hi₁₂, hee]) hc,
        pointedMap_pointedMap i₂ _ e c e h₂ hcs (by rw [hi₂₂, Category.comp_id]) hc,
        pointedMap_of_eq k hi₁₂ e e _ hee,
        pointedMap_of_eq k hi₂₂ e e _ (Category.comp_id e), pointedMap_id e _ hc, hconst,
        one_mul]
  conv_lhs => rw [key]
  rw [map_mul,
    pointedMap_pointedMap i₁ m e c e h₁ hcm (by rw [← Category.assoc, h₁, hcm]) hc,
    pointedMap_pointedMap i₂ m e c e h₂ hcm (by rw [← Category.assoc, h₂, hcm]) hc,
    pointedMap_of_eq k hm₁ e e _ (Category.comp_id e),
    pointedMap_of_eq k hm₂ e e _ (Category.comp_id e), pointedMap_id e _ hc,
    pointedMap_id e _ hc]

end Kunneth

end SGA.SGA1.ExposeXI
