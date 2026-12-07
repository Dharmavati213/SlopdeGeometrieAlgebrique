/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneIntegral
import SGA.SGA1.ExposeXIII.ConstantGroupSpread

/-!
# SGA 1, Exposé XIII, 1.4 in dimension `≤ 1`: finite constant groups

* `isSurjectiveBaseChangeR1_of_constantGroup`: the map `a₁` is surjective for a constant sheaf of finite groups and a
  morphism whose finite étale coverings behave well (`FiniteEtaleSpecializes`).
* `isCohomologicallyProperLEOneGroup_of_isProper_of_constantGroup`: XIII 1.4 in dimension `≤ 1`, for a constant sheaf of
  finite groups and a proper morphism. There is no hypothesis on the base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantGroup)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction toPullbackTop hom_pullbackTop_ext Rel)
open AlgebraicGeometry.Scheme.IsInverseImageMap (restrictProj)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Restrict

variable {X X₁ : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {C : Type u} [Group C]

/-- The restriction of a constant group to an étale scheme is constant, with the same value. -/
noncomputable def constantGroupRestrict (γ : ConstantGroup G C) (e : X₁ ⟶ X) [Etale e] :
    ConstantGroup (restrictGroup G e) C where
  γ W := γ.γ ((Scheme.Etale.map e).obj W)
  map_γ a c := γ.map_γ ((Scheme.Etale.map e).map a) c
  exists_local W g w := by
    obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := γ.exists_local ((Scheme.Etale.map e).obj W) g w
    have hW : Etale W.hom := W.prop
    let V' : X₁.Etale := Scheme.Etale.mk (a.left ≫ W.hom)
    let j : (Scheme.Etale.map e).obj V' ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    let b : V' ⟶ W := MorphismProperty.Over.homMk a.left rfl
    have hj : (Scheme.Etale.map e).map b = j ≫ a := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    refine ⟨V', b, c, ⟨v, hv⟩, ?_⟩
    change G.map ((Scheme.Etale.map e).map b).op g = _
    rw [hj, op_comp, Functor.map_comp_apply, hc]
    exact γ.map_γ j c
  eq_one W w c h := γ.eq_one ((Scheme.Etale.map e).obj W) w c h

end Restrict

section Compat

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) {C : Type u} [Group C] (γ : ConstantGroup G C)
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a]
  {m : T' ⟶ T} (w : m ≫ e = a ≫ e₁ ≫ h)

/-- The constant sections of the inverse image of a constant group. -/
lemma inverseImageGroupMap_γ (W : T.Etale) (c : C) :
    inverseImageGroupMap hG w W (γ.γ ((Scheme.Etale.map e).obj W) c) =
      (γ.inverseImage (isInverseImageMap_restrictUnitGroupMap (h := h) hG e₁)).γ
        ((Scheme.Etale.map a).obj ((Scheme.Etale.pullback m).obj W)) c := by
  let F' := Scheme.etalePullbackGroup h hG
  let η := Scheme.etaleUnitGroup h hG
  let U := (Scheme.Etale.map e).obj W
  let t := (Scheme.Etale.isTerminalTop X).from U
  have h₁ : η.app (op U) (G.map t.op (γ.γ (Scheme.Etale.top X) c)) =
      F'.map ((Scheme.Etale.pullback h).map t).op (η.app (op (Scheme.Etale.top X)) (γ.γ (Scheme.Etale.top X) c)) :=
    NatTrans.naturality_apply η t.op _
  rw [γ.map_γ t c] at h₁
  change F'.map (inverseImageProj w W).op (η.app (op U) (γ.γ U c)) = F'.map ((Scheme.Etale.map e₁).map
    (toPullbackTop (e₁ ≫ h) _)).op (F'.map (restrictProj h e₁ (Scheme.Etale.top X)).op (η.app _ (γ.γ _ c)))
  rw [h₁, ← Functor.map_comp_apply, ← op_comp]
  refine Eq.trans ?_ (Functor.map_comp_apply F' _ _ _)
  exact congrArg (fun r : _ ⟶ (Scheme.Etale.pullback h).obj (Scheme.Etale.top X) ↦
    F'.map r.op (η.app _ (γ.γ (Scheme.Etale.top X) c))) (hom_pullbackTop_ext _ _)

end Compat

section Map

variable {X X' X₁ X'₁ M : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) {C : Type u} [Group C] (γ : ConstantGroup G C)
  {e' : X₁ ⟶ X} [Etale e'] {e'₁ : X'₁ ⟶ X'} [Etale e'₁] {m : M ⟶ X'₁} [Etale m] {b : M ⟶ X₁}
  (w : b ≫ e' = m ≫ e'₁ ≫ h) {E : X₁.Etale} {ρ : C → (E ⟶ E)} (hρ : IsTorsorAction E ρ) {E' : X'₁.Etale}
  {ρ' : C → (E' ⟶ E')} {P' : Torsor X'₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e'₁)}
  (ε : ∀ U : X'₁.Etale, (U ⟶ E') ≃ P'.obj.obj (op U))
  (hε : ∀ ⦃U V : X'₁.Etale⦄ (a : V ⟶ U) (x : U ⟶ E'), P'.obj.map a.op (ε U x) = ε V (a ≫ x))
  (hερ : ∀ (U : X'₁.Etale) (x : U ⟶ E') (c : C), ε U (x ≫ ρ' c) =
    (γ.inverseImage (isInverseImageMap_restrictUnitGroupMap (h := h) hG e'₁)).γ U c • ε U x)
  (σ : pullback E.hom b ⟶ E'.left) (hσ : σ ≫ E'.hom = pullback.snd E.hom b ≫ m)
  (hσρ : ∀ c, pullback.map E.hom b E.hom b (ρ c).left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (MorphismProperty.Over.w (ρ c)).symm) (by simp) ≫ σ = σ ≫ (ρ' c).left)

/-- The map from the sections of `E` over `W` to the sections of `E'` over the inverse image of `W`. -/
noncomputable def equivariantMap {W : X₁.Etale} (x : W ⟶ E) :
    (Scheme.Etale.map m).obj ((Scheme.Etale.pullback b).obj W) ⟶ E' :=
  MorphismProperty.Over.homMk (pullback.lift (pullback.fst W.hom b ≫ x.left) (pullback.snd W.hom b) (by
    have hx : x.left ≫ E.hom = W.hom := MorphismProperty.Over.w x
    rw [Category.assoc, hx, pullback.condition]) ≫ σ) (by
    change (_ ≫ σ) ≫ E'.hom = pullback.snd W.hom b ≫ m
    rw [Category.assoc, hσ, pullback.lift_snd_assoc])

lemma map_equivariantMap {W W' : X₁.Etale} (ψ : W' ⟶ W) (x : W ⟶ E) :
    (Scheme.Etale.map m).map ((Scheme.Etale.pullback b).map ψ) ≫ equivariantMap σ hσ x =
      equivariantMap σ hσ (ψ ≫ x) := by
  have h₁ : ((Scheme.Etale.pullback b).map ψ).left ≫ pullback.fst W.hom b = pullback.fst W'.hom b ≫ ψ.left :=
    pullback.lift_fst _ _ _
  have h₂ : ((Scheme.Etale.pullback b).map ψ).left ≫ pullback.snd W.hom b = pullback.snd W'.hom b :=
    pullback.lift_snd _ _ _
  refine MorphismProperty.Over.Hom.ext ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (pullback.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.left) h₁)).trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact h₂.trans (pullback.lift_snd _ _ _).symm

include hσρ in
lemma equivariantMap_comp {W : X₁.Etale} (x : W ⟶ E) (c : C) :
    equivariantMap σ hσ (x ≫ ρ c) = equivariantMap σ hσ x ≫ ρ' c := by
  refine MorphismProperty.Over.Hom.ext ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hσρ c))
  refine Eq.trans (congrArg (· ≫ σ) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _)
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact (Category.assoc _ _ _).symm
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]

include hερ hσρ in
/-- An equivariant map of coverings makes the torsor defined by the second one the inverse image of the torsor defined
by the first one. -/
noncomputable def torsorInverseImageMapOfEquivariant : TorsorInverseImageMap hG w
    (ConstantGroup.torsor (constantGroupRestrict γ e') hρ (isSheaf_restrictGroup hG e')) P' where
  app W x := ε _ (equivariantMap σ hσ (show W ⟶ E from x))
  naturality {W W'} ψ x := (hε _ _).trans (congrArg (ε _) (map_equivariantMap σ hσ ψ x))
  map_smul W g x := by
    let P := ConstantGroup.torsor (constantGroupRestrict γ e') hρ (isSheaf_restrictGroup hG e')
    let U := (Scheme.Etale.map m).obj ((Scheme.Etale.pullback b).obj W)
    let x₁ : W ⟶ E := x
    let y₂ : W ⟶ E := (g • x : P.obj.obj (op W))
    have hrel : Rel (constantGroupRestrict γ e') ρ g x₁ y₂ :=
      ConstantGroup.torsor_rel hρ (isSheaf_restrictGroup hG e') g x₁
    let R : Sieve U :=
      { arrows N' a := P'.obj.map a.op (ε U (equivariantMap σ hσ y₂)) =
          P'.obj.map a.op (inverseImageGroupMap hG w W g • ε U (equivariantMap σ hσ x₁))
        downward_closed := fun {_ _ a} ha b ↦ by
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha] }
    have hR : R ∈ X'₁.smallEtaleTopology U := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨W₁, a, c, ⟨v, hv⟩, hc, hy₂⟩ := hrel ((pullback.fst W.hom b : pullback W.hom b ⟶ W.left) u)
      obtain ⟨V', d, l, ⟨v', hv'⟩, hl⟩ := Scheme.exists_etale_lift_of_left_eq (m := b)
        (𝟙 ((Scheme.Etale.pullback b).obj W)) a u v hv
      rw [Category.comp_id] at hl
      have hd : (Scheme.Etale.map m).map d = (Scheme.Etale.map m).map l ≫
          (Scheme.Etale.map m).map ((Scheme.Etale.pullback b).map a) := by
        rw [← Functor.map_comp, hl]
      have h₁ : P'.obj.map ((Scheme.Etale.map m).map ((Scheme.Etale.pullback b).map a)).op
          (ε U (equivariantMap σ hσ y₂)) =
            (γ.inverseImage (isInverseImageMap_restrictUnitGroupMap (h := h) hG e'₁)).γ
              ((Scheme.Etale.map m).obj ((Scheme.Etale.pullback b).obj W₁)) c • ε _ (equivariantMap σ hσ (a ≫ x₁)) := by
        refine (hε _ _).trans ((congrArg (ε _) (map_equivariantMap σ hσ a y₂)).trans ?_)
        refine (congrArg (fun r ↦ ε _ (equivariantMap σ hσ r)) (hy₂.trans (Category.assoc _ _ _).symm)).trans ?_
        exact (congrArg (ε _) (equivariantMap_comp σ hσ hσρ (a ≫ x₁) c)).trans (hερ _ _ c)
      have h₂ : P'.obj.map ((Scheme.Etale.map m).map ((Scheme.Etale.pullback b).map a)).op
          (ε U (equivariantMap σ hσ x₁)) = ε _ (equivariantMap σ hσ (a ≫ x₁)) :=
        (hε _ _).trans (congrArg (ε _) (map_equivariantMap σ hσ a x₁))
      have h₃ := (map_inverseImageGroupMap hG w a g).trans
        ((congrArg (inverseImageGroupMap hG w W₁) hc).trans (inverseImageGroupMap_γ hG γ w W₁ c))
      have h₄ : P'.obj.map ((Scheme.Etale.map m).map ((Scheme.Etale.pullback b).map a)).op
          (ε U (equivariantMap σ hσ y₂)) = P'.obj.map ((Scheme.Etale.map m).map ((Scheme.Etale.pullback b).map a)).op
            (inverseImageGroupMap hG w W g • ε U (equivariantMap σ hσ x₁)) := by
        refine h₁.trans (Eq.trans ?_ (P'.map_smul' _ _ _).symm)
        rw [h₂]
        exact congrArg (· • ε _ (equivariantMap σ hσ (a ≫ x₁))) h₃.symm
      refine ⟨(Scheme.Etale.map m).obj V', (Scheme.Etale.map m).map d, v', ?_, hv'⟩
      change P'.obj.map ((Scheme.Etale.map m).map d).op _ = P'.obj.map ((Scheme.Etale.map m).map d).op _
      rw [hd, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₄]
    exact (P'.isSheaf R hR).isSeparatedFor.ext fun N' a ha ↦ ha

end Map

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) {C : Type u} [Group C] [Finite C]

/-- XIII 1.4 in dimension `≤ 1`, surjectivity of `a₁`, for a constant sheaf of finite groups. -/
theorem isSurjectiveBaseChangeR1_of_constantGroup [QuasiCompact f] [QuasiSeparated f]
    (hf : FiniteEtaleSpecializes f) (γ : ConstantGroup G C) : IsSurjectiveBaseChangeR1 s f hG := by
  intro S' Y' X' t s' g h f' hY hX Y'₁ X'₁ e₁ _ e'₁ _ f'₁ hsq P' y'
  -- the torsor, as a finite étale covering with an action
  let γ' := γ.inverseImage (isInverseImageMap_restrictUnitGroupMap (h := h) hG e'₁)
  obtain ⟨E', hE', ρ', hρ', ε, hε, hερ⟩ := exists_isTorsorAction γ'
    (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hG) e'₁) P'
  have hsq' : IsPullback (e'₁ ≫ h) f'₁ f (e₁ ≫ g) := hsq.paste_horiz hX
  let y := Y'₁.fromSpecAlgClosure y'
  obtain ⟨k, V, act, hiso, hs, Q, hQ, hQact⟩ := exists_model_of_finiteEtaleSpecializes hf hsq' y
    (etaleToFiniteEtale E') (finiteEtaleAction hρ') (isIso_galoisCoverComparison hρ') hρ'.surjective
  have hk : Etale k.nbhd.hom := k.nbhd.prop
  obtain ⟨N, n, hn, ν, hν, M, m, hm, m₁, hM, b, hb₁, hb₂, σ, ⟨z, hz⟩, hσ, hσact⟩ := exists_equivariant_hom hsq' y
    (etaleToFiniteEtale E') (fun c : C ↦ (finiteEtaleAction hρ' (.op c)).hom) k V (fun c ↦ (act (.op c)).hom) Q hQ
    (fun c ↦ hQact (.op c))
  -- the torsor on the étale neighbourhood
  let e' : pullback k.nbhd.hom f ⟶ X := pullback.snd k.nbhd.hom f
  have hV := isTorsorAction_of_isIso act hs hiso
  have w : b ≫ e' = m ≫ e'₁ ≫ h := hb₂
  refine ⟨k.nbhd.left, pullback k.nbhd.hom f, k.nbhd.hom, hk, e', inferInstance, pullback.fst k.nbhd.hom f,
    (IsPullback.of_hasPullback k.nbhd.hom f).flip, _, N, M, n, hn, ν, hν, m, hm, m₁, hM, b, hb₁, w, ?_,
    ⟨torsorInverseImageMapOfEquivariant hG γ w hV ε hε hερ σ hσ fun c ↦ ?_⟩⟩
  · obtain ⟨p, hp⟩ : ∃ p, y p = y' := ⟨_, Scheme.fromSpecAlgClosure_apply _ _⟩
    refine ⟨z p, ?_⟩
    rw [← Scheme.Hom.comp_apply, hz, hp]
  · have h₁ := hσact c⁻¹
    have h₂ : (finiteEtaleAction hρ' (.op c⁻¹)).hom.left = (ρ' c).left := by
      change (ρ' c⁻¹⁻¹).left = _
      rw [inv_inv]
    rw [h₂] at h₁
    exact h₁

/-- XIII 1.4 in dimension `≤ 1` for a constant sheaf of finite groups and a proper morphism, relative to any `S`. (SGA: for
every sheaf of ind-finite groups.) -/
theorem isCohomologicallyProperLEOneGroup_of_isProper_of_constantGroup (s : Y ⟶ S) (f : X ⟶ Y) [IsProper f]
    (γ : ConstantGroup G C) : IsCohomologicallyProperLEOneGroup s f hG :=
  ⟨isCohomologicallyProperLEZeroGroup_of_isProper s f hG,
    isSurjectiveBaseChangeR1_of_constantGroup hG (finiteEtaleSpecializes_of_isProper f) γ⟩

end SGA.SGA1.ExposeXIII
