/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorUnit
import SGA.SGA1.ExposeXIII.CohomologicalPropernessGroups

/-!
# SGA 1, Exposé XIII, §1: sheaves of groups in dimension `≤ 1`

A sheaf of groups `F` is cohomologically proper in dimension `≤ 1` if it is so in dimension `≤ 0` and the map
`a₁ : g^*(R¹f_* F) → R¹f'_* F'` is surjective (XIII 1.3.1 (ii)). As in dimension `≤ 0`, surjectivity is
stated on stalks.

* `TorsorInverseImageMap`: the data that make a torsor `P'` on `T'` the inverse image of a torsor `P` on `T`.
* `IsCohomologicallyProperLEOneGroup`: the definition.
* `isCohomologicallyProperLEOneGroup_iff_homSheaf`: 1.3.1, (ii) ⇔ (ii bis), in dimension `≤ 1`.
* `isCohomologicallyProperLEOneGroup_of_isIntegralHom`: for an integral morphism, every sheaf of groups is
  cohomologically proper in dimension `≤ 1` (the case of 1.4 used in 1.9). No finiteness is needed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section InverseImage

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a]
  {m : T' ⟶ T} (w : m ≫ e = a ≫ e₁ ≫ h)

/-- The projection `W ×_T T' ⟶ W ×_X X'`. -/
noncomputable def inverseImageProj (W : T.Etale) :
    (Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W)) ⟶
      (Scheme.Etale.pullback h).obj ((Scheme.Etale.map e).obj W) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst W.hom m) (pullback.snd W.hom m ≫ a ≫ e₁) (by
      change pullback.fst W.hom m ≫ W.hom ≫ e = _
      rw [pullback.condition_assoc, w, Category.assoc, Category.assoc]))
    ((pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm)

/-- The map `F(W) → F'(W ×_T T')` for a sheaf of groups `F` on `X` and its inverse image `F'` on `X'`. -/
noncomputable def inverseImageGroupMap (W : T.Etale) :
    (restrictGroup G e).obj (op W) →*
      (restrictGroup (Scheme.etalePullbackGroup h hG) e₁).obj
        (op ((Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W))) :=
  (((Scheme.etalePullbackGroup h hG).map (inverseImageProj w W).op).hom).comp
    (((Scheme.etaleUnitGroup h hG).app (op ((Scheme.Etale.map e).obj W))).hom)

lemma inverseImageProj_naturality {W W' : T.Etale} (φ : W' ⟶ W) :
    (Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map ((Scheme.Etale.pullback m).map φ)) ≫
        inverseImageProj w W =
      inverseImageProj w W' ≫ (Scheme.Etale.pullback h).map ((Scheme.Etale.map e).map φ) := by
  have h₁ : ((Scheme.Etale.pullback m).map φ).left ≫ pullback.fst W.hom m =
      pullback.fst W'.hom m ≫ φ.left := pullback.lift_fst _ _ _
  have h₂ : ((Scheme.Etale.pullback m).map φ).left ≫ pullback.snd W.hom m = pullback.snd W'.hom m :=
    pullback.lift_snd _ _ _
  have h₃ (V : T.Etale) : (inverseImageProj w V).left ≫ pullback.fst (V.hom ≫ e) h =
      pullback.fst V.hom m := pullback.lift_fst _ _ _
  have h₄ (V : T.Etale) : (inverseImageProj w V).left ≫ pullback.snd (V.hom ≫ e) h =
      pullback.snd V.hom m ≫ a ≫ e₁ := pullback.lift_snd _ _ _
  have h₅ : ((Scheme.Etale.pullback h).map ((Scheme.Etale.map e).map φ)).left ≫
      pullback.fst (W.hom ≫ e) h = pullback.fst (W'.hom ≫ e) h ≫ φ.left := pullback.lift_fst _ _ _
  have h₆ : ((Scheme.Etale.pullback h).map ((Scheme.Etale.map e).map φ)).left ≫
      pullback.snd (W.hom ≫ e) h = pullback.snd (W'.hom ≫ e) h := pullback.lift_snd _ _ _
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (f := W.hom ≫ e) (g := h) ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₃ W)).trans (h₁.trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₅).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.left) (h₃ W'))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₄ W)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a ≫ e₁) h₂)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₆).trans (h₄ W'))).symm

lemma map_inverseImageGroupMap {W W' : T.Etale} (φ : W' ⟶ W) (x : (restrictGroup G e).obj (op W)) :
    (restrictGroup (Scheme.etalePullbackGroup h hG) e₁).map
        ((Scheme.Etale.map a).map ((Scheme.Etale.pullback m).map φ)).op (inverseImageGroupMap hG w W x) =
      inverseImageGroupMap hG w W' ((restrictGroup G e).map φ.op x) := by
  let F' := Scheme.etalePullbackGroup h hG
  let η := Scheme.etaleUnitGroup h hG
  have h₁ : η.app (op ((Scheme.Etale.map e).obj W')) (G.map ((Scheme.Etale.map e).map φ).op x) =
      F'.map ((Scheme.Etale.pullback h).map ((Scheme.Etale.map e).map φ)).op
        (η.app (op ((Scheme.Etale.map e).obj W)) x) :=
    congr($(η.naturality ((Scheme.Etale.map e).map φ).op) x)
  change F'.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map
      ((Scheme.Etale.pullback m).map φ))).op (F'.map (inverseImageProj w W).op
        (η.app (op ((Scheme.Etale.map e).obj W)) x)) =
    F'.map (inverseImageProj w W').op (η.app (op ((Scheme.Etale.map e).obj W'))
      (G.map ((Scheme.Etale.map e).map φ).op x))
  rw [h₁]
  have h₂ := congrArg (fun r ↦ F'.map r.op) (inverseImageProj_naturality w φ)
  simp only [op_comp, Functor.map_comp] at h₂
  exact congr($h₂ (η.app (op ((Scheme.Etale.map e).obj W)) x))

/-- Let `P` be an `F`-torsor on `T` and `P'` an `F'`-torsor on `T₁`, with `T` étale over `X` and `T₁` étale over
`X'`. For `T'` étale over `T₁` and `m : T' ⟶ T` over `X' ⟶ X`, the maps `P(W) → P'(W ×_T T')` compatible with
the operations of the groups. As a morphism of torsors is an isomorphism, such maps identify `P'|T'` with
the inverse image of `P`. -/
structure TorsorInverseImageMap (P : Torsor T.smallEtaleTopology (restrictGroup G e))
    (P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)) where
  /-- The maps on sections. -/
  app (W : T.Etale) : P.obj.obj (op W) →
    P'.obj.obj (op ((Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W)))
  naturality {W W' : T.Etale} (φ : W' ⟶ W) (x : P.obj.obj (op W)) :
    P'.obj.map ((Scheme.Etale.map a).map ((Scheme.Etale.pullback m).map φ)).op (app W x) =
      app W' (P.obj.map φ.op x)
  map_smul (W : T.Etale) (g : (restrictGroup G e).obj (op W)) (x : P.obj.obj (op W)) :
    app W (g • x) = inverseImageGroupMap hG w W g • app W x

end InverseImage

section Definition

variable {S X Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))

/-- The map `a₁ : g^*(R¹f_* F) ⟶ R¹f'_* F'` is surjective for every change of base `S' ⟶ S`.

This is stated on stalks. Let `S'` be an `S`-scheme, `Y' = Y ×_S S'`, `X' = X ×_Y Y'`. Let `Y'₁` be étale over
`Y'`, `P'` a torsor on `X'₁ = X' ×_{Y'} Y'₁` under the inverse image of `F`, and `y'` a point of `Y'₁`. Then
there are a scheme `Y₁` étale over `Y`, a torsor `P` under `F₁` on `X₁ = X ×_Y Y₁`, an étale neighbourhood
`Y'₂` of `y'` in `Y'₁` and a morphism `Y'₂ ⟶ Y₁` over `Y`, such that the inverse images of `P` and `P'` on
`X'₂ = X' ×_{Y'} Y'₂` are isomorphic (`TorsorInverseImageMap`). The elements of the stalk of `R¹f'_* F'`
at a geometric point over `y'` are represented by such torsors `P'`, and those of the stalk of
`g^*(R¹f_* F)` by such torsors `P`. -/
def IsSurjectiveBaseChangeR1 : Prop :=
  ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'),
    IsPullback g s' s t → IsPullback h f' f g →
    ∀ ⦃Y'₁ X'₁ : Scheme.{u}⦄ (e₁ : Y'₁ ⟶ Y') [Etale e₁] (e'₁ : X'₁ ⟶ X') [Etale e'₁]
      (f'₁ : X'₁ ⟶ Y'₁), IsPullback e'₁ f'₁ f' e₁ →
    ∀ (P' : Torsor X'₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e'₁))
      (y' : Y'₁),
    ∃ (Y₁ X₁ : Scheme.{u}) (e : Y₁ ⟶ Y) (_ : Etale e) (e' : X₁ ⟶ X) (_ : Etale e') (f₁ : X₁ ⟶ Y₁)
      (_ : IsPullback e' f₁ f e) (P : Torsor X₁.smallEtaleTopology (restrictGroup G e'))
      (Y'₂ X'₂ : Scheme.{u}) (a : Y'₂ ⟶ Y'₁) (_ : Etale a) (b : Y'₂ ⟶ Y₁) (_ : b ≫ e = a ≫ e₁ ≫ g)
      (a' : X'₂ ⟶ X'₁) (_ : Etale a') (f'₂ : X'₂ ⟶ Y'₂) (_ : IsPullback a' f'₂ f'₁ a)
      (b' : X'₂ ⟶ X₁) (_ : b' ≫ f₁ = f'₂ ≫ b) (w : b' ≫ e' = a' ≫ e'₁ ≫ h),
      y' ∈ Set.range a ∧ Nonempty (TorsorInverseImageMap hG w P P')

/-- XIII 1.3 for a sheaf of groups `F`, dimension `≤ 1`, in the form (ii) of XIII 1.3.1: `F` is
cohomologically proper in dimension `≤ 0` (so `a₀` is bijective and `a₁` injective), and `a₁` is surjective. -/
def IsCohomologicallyProperLEOneGroup : Prop :=
  IsCohomologicallyProperLEZeroGroup s f G hG ∧ IsSurjectiveBaseChangeR1 s f hG

variable {s f hG}

lemma IsCohomologicallyProperLEOneGroup.leZero (H : IsCohomologicallyProperLEOneGroup s f hG) :
    IsCohomologicallyProperLEZeroGroup s f G hG :=
  H.1

/-- XIII 1.3.1, (ii) ⇔ (ii bis) in dimension `≤ 1`: the conditions of dimension `≤ 0` can be stated for the
sheaves `Hom(P, Q)`. -/
theorem isCohomologicallyProperLEOneGroup_iff_homSheaf :
    IsCohomologicallyProperLEOneGroup s f hG ↔
      (∀ ⦃Y₁ X₁ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁),
        IsPullback e' f₁ f e → ∀ P Q : Torsor X₁.smallEtaleTopology (restrictGroup G e'),
          IsCohomologicallyProperLEZero (e ≫ s) f₁ (Torsor.homSheaf P Q)) ∧
      IsSurjectiveBaseChangeR1 s f hG := by
  rw [← isCohomologicallyProperLEZeroGroup_iff_homSheaf hG]
  rfl

variable (s f hG) in
/-- For an integral morphism `f`, every sheaf of groups on `X` is cohomologically proper for `f` in dimension
`≤ 1`, relative to any `S`. (This is the case of XIII 1.4 used in 1.9. SGA: for `f` proper and ind-finite
sheaves of groups.) Indeed the torsors on the base changes of `X` are trivial étale locally on the base
changes of `Y` (SGA 4 VIII 5.8), so both sides of `a₁` are trivial. -/
theorem isCohomologicallyProperLEOneGroup_of_isIntegralHom [IsIntegralHom f] :
    IsCohomologicallyProperLEOneGroup s f hG := by
  refine ⟨isCohomologicallyProperLEZeroGroup_of_isIntegralHom s f hG, ?_⟩
  intro S' Y' X' t s' g h f' hY hX Y'₁ X'₁ e₁ _ e'₁ _ f'₁ hsq P' y'
  have : IsIntegralHom f' := MorphismProperty.of_isPullback hX inferInstance
  have : IsIntegralHom f'₁ := MorphismProperty.of_isPullback hsq inferInstance
  -- a section of `P'` over a neighbourhood of `y'`
  obtain ⟨W, c, z, ⟨σ⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
    (isLocallyTrivialAlong_of_isIntegralHom (f := f'₁) P' (Scheme.Etale.top Y'₁)) y'
  have hW : Etale W.hom := W.prop
  let a' : pullback W.hom f'₁ ⟶ X'₁ := pullback.snd W.hom f'₁
  let b' : pullback W.hom f'₁ ⟶ X := a' ≫ e'₁ ≫ h
  have w : b' ≫ 𝟙 X = a' ≫ e'₁ ≫ h := Category.comp_id _
  let P : Torsor X.smallEtaleTopology (restrictGroup G (𝟙 X)) :=
    Torsor.trivial _ _ (isSheaf_restrictGroup hG (𝟙 X))
  -- its restrictions
  let r (V : X.Etale) : (Scheme.Etale.map a').obj ((Scheme.Etale.pullback b').obj V) ⟶
      (Scheme.Etale.pullback f'₁).obj W :=
    MorphismProperty.Over.homMk ((Scheme.Etale.pullback b').obj V).hom rfl
  have hr {V V' : X.Etale} (φ : V' ⟶ V) :
      (Scheme.Etale.map a').map ((Scheme.Etale.pullback b').map φ) ≫ r V = r V' :=
    MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w ((Scheme.Etale.pullback b').map φ))
  let Θ : TorsorInverseImageMap hG w P P' :=
    { app := fun V x ↦ inverseImageGroupMap hG w V (show (restrictGroup G (𝟙 X)).obj (op V) from x) •
        P'.obj.map (r V).op σ
      naturality := fun {V V'} φ x ↦ by
        rw [P'.map_smul', map_inverseImageGroupMap]
        congr 1
        rw [← Functor.map_comp_apply, ← op_comp, hr]
      map_smul := fun V g' x ↦ by
        rw [Torsor.trivial_smul, smul_smul, ← map_mul] }
  have hc : c.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
  refine ⟨Y, X, 𝟙 Y, inferInstance, 𝟙 X, inferInstance, f, IsPullback.of_horiz_isIso ⟨by simp⟩, P, W.left,
    pullback W.hom f'₁, W.hom, hW, W.hom ≫ e₁ ≫ g, Category.comp_id _, a', inferInstance,
    pullback.fst W.hom f'₁, (IsPullback.of_hasPullback W.hom f'₁).flip, b', ?_, w, ⟨z, ?_⟩, ⟨Θ⟩⟩
  · change (pullback.snd W.hom f'₁ ≫ e'₁ ≫ h) ≫ f = _
    rw [Category.assoc, Category.assoc, hX.w, reassoc_of% hsq.w, pullback.condition_assoc]
  · exact congr($hc.symm z).trans hz

end Definition


end SGA.SGA1.ExposeXIII
