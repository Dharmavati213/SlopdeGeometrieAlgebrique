/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import SGA.SGA1.ExposeXI.ContractedProduct
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.ModObj

/-!
# SGA 1, Exposé XI.4: the associated bundle `E^(P)` commutes with base change

Let `G` be a group scheme over `S` that acts on the `S`-schemes `P` and `E`, and let `f : S₁ ⟶ S` be a morphism. The base
changes `G₁`, `P₁`, `E₁` are a group scheme and two `S₁`-schemes on which it acts.

* `contractedEquiv`: the `G₁`-equivariant maps `T × P₁ ⟶ E₁` over an `S₁`-scheme `T` are the `G`-equivariant maps
  `T × P ⟶ E` over `S`.
* `representableBy_contractedPresheaf_pullback`: if `X` is the associated bundle `E^(P)`, then the base change of `X` to
  `S₁` is the associated bundle of `E₁` and `P₁`. No hypothesis on `G`, `P`, `E` is needed.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace SGA.SGA1.ExposeXI

noncomputable section

variable {S S₁ : Scheme.{u}} (f : S₁ ⟶ S)

section Points

variable {X : Over S} {T T' : Over S₁}

/-- A point of the base change of `X`, as a point of `X`. -/
def basePt (x : T ⟶ (Over.pullback f).obj X) : (Over.map f).obj T ⟶ X :=
  ((Over.mapPullbackAdj f).homEquiv T X).symm x

/-- A point of `X`, as a point of the base change. -/
def liftPt (x : (Over.map f).obj T ⟶ X) : T ⟶ (Over.pullback f).obj X :=
  (Over.mapPullbackAdj f).homEquiv T X x

@[simp] lemma basePt_liftPt (x : (Over.map f).obj T ⟶ X) : basePt f (liftPt f x) = x := Equiv.symm_apply_apply _ x

@[simp] lemma liftPt_basePt (x : T ⟶ (Over.pullback f).obj X) : liftPt f (basePt f x) = x := Equiv.apply_symm_apply _ x

lemma basePt_injective : Function.Injective (basePt f : (T ⟶ (Over.pullback f).obj X) → _) := Equiv.injective _

lemma basePt_comp (h : T' ⟶ T) (x : T ⟶ (Over.pullback f).obj X) :
    basePt f (h ≫ x) = (Over.map f).map h ≫ basePt f x :=
  (Over.mapPullbackAdj f).homEquiv_naturality_left_symm h x

lemma basePt_comp_map {Y : Over S} (x : T ⟶ (Over.pullback f).obj X) (u : X ⟶ Y) :
    basePt f (x ≫ (Over.pullback f).map u) = basePt f x ≫ u :=
  (Over.mapPullbackAdj f).homEquiv_naturality_right_symm x u

end Points

section Action

variable (G X : Over S) [GrpObj G] [ModObj G X]

/-- The base change of an action. -/
@[instance_reducible]
def modObjBaseChange : ModObj ((Over.pullback f).obj G) ((Over.pullback f).obj X) :=
  Functor.LaxMonoidal.modObj (Over.pullback f) (M := G) (X := X) inferInstance (by rfl) (by rfl)

/-- The action on points of the base change is the action on points. -/
lemma basePt_smul {T : Over S₁} (g : T ⟶ (Over.pullback f).obj G) (x : T ⟶ (Over.pullback f).obj X) :
    letI := modObjBaseChange f G X
    basePt f (g • x) = basePt f g • basePt f x := by
  have h₁ : basePt f (lift g x ≫ Functor.LaxMonoidal.μ (Over.pullback f) G X) = lift (basePt f g) (basePt f x) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← basePt_comp_map, Category.assoc, Functor.Monoidal.μ_fst, lift_fst, lift_fst]
    · rw [← basePt_comp_map, Category.assoc, Functor.Monoidal.μ_snd, lift_snd, lift_snd]
  have h₂ : basePt f ((lift g x ≫ Functor.LaxMonoidal.μ (Over.pullback f) G X) ≫ (Over.pullback f).map γ[G, X]) =
      basePt f g • basePt f x := by
    rw [basePt_comp_map, h₁]
    rfl
  refine Eq.trans (congrArg (basePt f) ?_) h₂
  rw [Category.assoc]
  rfl

end Action

section Projection

variable (T : Over S₁) (P : Over S)

/-- The map from `T × P₁` (over `S₁`) to `T × P` (over `S`). -/
def projectionMap : (Over.map f).obj (T ⊗ (Over.pullback f).obj P) ⟶ (Over.map f).obj T ⊗ P :=
  lift ((Over.map f).map (fst T _)) (basePt f (snd T _))

/-- The product `T × P₁` over `S₁` is the product `T × P` over `S`. -/
instance isIso_projectionMap : IsIso (projectionMap f T P) := by
  let P₁ := (Over.pullback f).obj P
  have h₁ : IsPullback (snd T P₁).left (fst T P₁).left P₁.hom T.hom := (IsPullback.of_hasPullback T.hom P₁.hom).flip
  have h₂ : IsPullback (pullback.fst P.hom f) P₁.hom P.hom f := IsPullback.of_hasPullback P.hom f
  have h₃ : IsPullback ((snd T P₁).left ≫ pullback.fst P.hom f) (fst T P₁).left P.hom (T.hom ≫ f) := h₁.paste_horiz h₂
  have h₄ : IsPullback (snd ((Over.map f).obj T) P).left (fst ((Over.map f).obj T) P).left P.hom (T.hom ≫ f) :=
    (IsPullback.of_hasPullback (T.hom ≫ f) P.hom).flip
  have hb : (basePt f (snd T P₁)).left = (snd T P₁).left ≫ pullback.fst P.hom f := by
    rw [basePt, Adjunction.homEquiv_counit, Over.comp_left, Over.mapPullbackAdj_counit_app]
    rfl
  have e : (projectionMap f T P).left = (h₃.isoIsPullback _ _ h₄).hom := by
    refine h₄.hom_ext ?_ ?_
    · rw [IsPullback.isoIsPullback_hom_fst, ← Over.comp_left, projectionMap, lift_snd, hb]
    · refine Eq.trans ?_ (IsPullback.isoIsPullback_hom_snd _ _ h₃ h₄).symm
      rw [← Over.comp_left, projectionMap, lift_fst]
      rfl
  have : IsIso ((Over.forget S).map (projectionMap f T P)) := by
    change IsIso (projectionMap f T P).left
    rw [e]
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget S)

lemma map_lift_projectionMap {Z : Over S₁} (t : Z ⟶ T) (p : Z ⟶ (Over.pullback f).obj P) :
    (Over.map f).map (lift t p) ≫ projectionMap f T P = lift ((Over.map f).map t) (basePt f p) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, projectionMap, lift_fst, ← Functor.map_comp, lift_fst, lift_fst]
  · rw [Category.assoc, projectionMap, lift_snd, ← basePt_comp, lift_snd, lift_snd]

lemma projectionMap_naturality {T T' : Over S₁} (h : T' ⟶ T) :
    (Over.map f).map (h ▷ (Over.pullback f).obj P) ≫ projectionMap f T P =
      projectionMap f T' P ≫ ((Over.map f).map h ▷ P) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, projectionMap, lift_fst, ← Functor.map_comp, whiskerRight_fst, Functor.map_comp, Category.assoc,
      whiskerRight_fst, projectionMap, lift_fst_assoc]
  · rw [Category.assoc, projectionMap, lift_snd, ← basePt_comp, whiskerRight_snd, Category.assoc, whiskerRight_snd,
      projectionMap, lift_snd]

variable (E : Over S)

lemma liftPt_projectionMap_inv (φ : T ⊗ (Over.pullback f).obj P ⟶ (Over.pullback f).obj E) :
    liftPt f (projectionMap f T P ≫ inv (projectionMap f T P) ≫ basePt f φ) = φ := by
  rw [IsIso.hom_inv_id_assoc, liftPt_basePt]

lemma inv_projectionMap_basePt (ψ : (Over.map f).obj T ⊗ P ⟶ E) :
    inv (projectionMap f T P) ≫ basePt f (liftPt f (projectionMap f T P ≫ ψ)) = ψ := by
  rw [basePt_liftPt, IsIso.inv_hom_id_assoc]

end Projection

section Associated

variable (G P E : Over S) [GrpObj G] [ModObj G P] [ModObj G E]

attribute [local instance] modObjBaseChange

variable {G P E} in
/-- A map `T × P₁ ⟶ E₁` is equivariant if and only if the map `T × P ⟶ E` is. -/
lemma isEquivariantMap_iff {T : Over S₁} (ψ : (Over.map f).obj T ⊗ P ⟶ E) :
    IsEquivariantMap ((Over.pullback f).obj G) ((Over.pullback f).obj P) ((Over.pullback f).obj E)
      (liftPt f (projectionMap f T P ≫ ψ)) ↔ IsEquivariantMap G P E ψ := by
  -- the value of the map at a point
  have hval {Z : Over S₁} (t : Z ⟶ T) (p : Z ⟶ (Over.pullback f).obj P) :
      basePt f (lift t p ≫ liftPt f (projectionMap f T P ≫ ψ)) = lift ((Over.map f).map t) (basePt f p) ≫ ψ := by
    rw [basePt_comp, basePt_liftPt, ← Category.assoc, map_lift_projectionMap]
  constructor
  · intro h Z t g p
    -- a scheme over `(Over.map f).obj T` is a scheme over `S₁`
    let Z₁ : Over S₁ := Over.mk (t.left ≫ T.hom)
    let θ : (Over.map f).obj Z₁ ≅ Z := Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ Z.hom = (t.left ≫ T.hom) ≫ f
      rw [Category.id_comp, Category.assoc]
      exact (Over.w t).symm)
    let t₁ : Z₁ ⟶ T := Over.homMk t.left rfl
    have ht : (Over.map f).map t₁ = θ.hom ≫ t := Over.OverMorphism.ext (Category.id_comp t.left).symm
    have key := congrArg (basePt f) (h t₁ (liftPt f (θ.hom ≫ g)) (liftPt f (θ.hom ≫ p)))
    rw [hval, basePt_smul, basePt_smul, hval, basePt_liftPt, basePt_liftPt, ht, ← ModObj.comp_smul, ← comp_lift,
      ← comp_lift, Category.assoc, Category.assoc, ← ModObj.comp_smul] at key
    exact (cancel_epi θ.hom).mp key
  · intro h Z t g p
    refine basePt_injective f ?_
    rw [hval, basePt_smul, basePt_smul, hval]
    exact h _ _ _

/-- The `G₁`-equivariant maps `T × P₁ ⟶ E₁` over `S₁` are the `G`-equivariant maps `T × P ⟶ E` over `S`. -/
def contractedEquiv (T : Over S₁) :
    (contractedPresheaf G P E).obj (op ((Over.map f).obj T)) ≃
      (contractedPresheaf ((Over.pullback f).obj G) ((Over.pullback f).obj P) ((Over.pullback f).obj E)).obj (op T) where
  toFun ψ := ⟨liftPt f (projectionMap f T P ≫ (ψ.1 : (Over.map f).obj T ⊗ P ⟶ E)), (isEquivariantMap_iff f _).2 ψ.2⟩
  invFun φ := ⟨inv (projectionMap f T P) ≫ basePt f (φ.1 : T ⊗ (Over.pullback f).obj P ⟶ (Over.pullback f).obj E),
    (isEquivariantMap_iff f _).1 ((liftPt_projectionMap_inv f T P E φ.1).symm ▸ φ.2)⟩
  left_inv ψ := Subtype.ext (inv_projectionMap_basePt f T P E ψ.1)
  right_inv φ := Subtype.ext (liftPt_projectionMap_inv f T P E φ.1)

lemma contractedEquiv_naturality {T T' : Over S₁} (h : T' ⟶ T)
    (ψ : (contractedPresheaf G P E).obj (op ((Over.map f).obj T))) :
    contractedEquiv f G P E T' ((contractedPresheaf G P E).map ((Over.map f).map h).op ψ) =
      (contractedPresheaf ((Over.pullback f).obj G) ((Over.pullback f).obj P) ((Over.pullback f).obj E)).map h.op
        (contractedEquiv f G P E T ψ) := by
  refine Subtype.ext (basePt_injective f ?_)
  let ψ' : (Over.map f).obj T ⊗ P ⟶ E := ψ.1
  change basePt f (liftPt f (projectionMap f T' P ≫ ((Over.map f).map h ▷ P) ≫ ψ')) =
    basePt f ((h ▷ (Over.pullback f).obj P) ≫ liftPt f (projectionMap f T P ≫ ψ'))
  rw [basePt_liftPt, basePt_comp, basePt_liftPt, ← Category.assoc, ← Category.assoc, projectionMap_naturality]

variable {G P E} in
/-- XI.4: the formation of the associated bundle commutes with base change. If the `S`-scheme `X` is the associated bundle
`E^(P)`, then the base change of `X` to `S₁` is the associated bundle of the base changes of `E` and `P`. Here the associated
bundle is described by its points, the equivariant maps `P_T ⟶ E_T`; no hypothesis on `G`, `P`, `E` is needed. -/
def representableBy_contractedPresheaf_pullback {X : Over S} (r : (contractedPresheaf G P E).RepresentableBy X) :
    (contractedPresheaf ((Over.pullback f).obj G) ((Over.pullback f).obj P) ((Over.pullback f).obj E)).RepresentableBy
      ((Over.pullback f).obj X) where
  homEquiv {T} := (((Over.mapPullbackAdj f).homEquiv T X).symm.trans r.homEquiv).trans (contractedEquiv f G P E T)
  homEquiv_comp {T T'} h x := by
    change contractedEquiv f G P E _ (r.homEquiv (basePt f (h ≫ x))) = _
    rw [basePt_comp, r.homEquiv_comp, contractedEquiv_naturality]
    rfl

end Associated

end

end SGA.SGA1.ExposeXI
