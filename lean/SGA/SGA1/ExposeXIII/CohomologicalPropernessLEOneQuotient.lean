/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorInverseImage

/-!
# SGA 1, Exposé XIII, 1.13 2): subgroups, surjectivity of `a₁`

Let `F ⟶ G` be an injective map of sheaves of groups on `X`.

* `isSurjectiveBaseChangeR1_of_injective`: if `a₁` is surjective for `G`, and the quotients `Q/F` of the torsors `Q`
  under `G` are cohomologically proper in dimension `≤ 0`, then `a₁` is surjective for `F`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp IsInverseImageMap
  isInverseImageMap_unit map_map_eq_of_comp_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Square

variable {S S' X₁ Y₁ X₂ Y₂ : Scheme.{u}} {s₁ : Y₁ ⟶ S} {f₁ : X₁ ⟶ Y₁}
  {A : Sheaf X₁.smallEtaleTopology (Type u)}

/-- If `A` is cohomologically proper in dimension `≤ 0`, the base change map is an isomorphism for every scheme `Y₂`
étale over some `Y₁ ×_S S'`. -/
lemma IsCohomologicallyProperLEZero.isIso_of_etale (HA : IsCohomologicallyProperLEZero s₁ f₁ A) {t : S' ⟶ S}
    {b : Y₂ ⟶ Y₁} {σ : Y₂ ⟶ S'} (hσ : b ≫ s₁ = σ ≫ t) [Etale (pullback.lift b σ hσ)] {b' : X₂ ⟶ X₁}
    {f₂ : X₂ ⟶ Y₂} (hsq : IsPullback b' f₂ f₁ b) : IsIso ((etaleBaseChangeMap hsq.w).app A) := by
  let k := pullback.lift b σ hσ
  have hk : k ≫ pullback.fst s₁ t = b := pullback.lift_fst _ _ _
  have h₀ := IsPullback.of_hasPullback f₁ (pullback.fst s₁ t)
  have h₁ := HA t _ _ _ _ (IsPullback.of_hasPullback s₁ t) h₀
  let k' : X₂ ⟶ pullback f₁ (pullback.fst s₁ t) := pullback.lift b' (f₂ ≫ k) (by rw [Category.assoc, hk, hsq.w])
  have hk' : k' ≫ pullback.fst _ _ = b' := pullback.lift_fst _ _ _
  have h₂ : IsPullback k' f₂ (pullback.snd f₁ (pullback.fst s₁ t)) k := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := pullback.fst _ _) (v₁₃ := f₁) ?_
      (pullback.lift_snd _ _ _) h₀
    rw [hk, hk']
    exact hsq
  have w : (k' ≫ pullback.fst _ _) ≫ f₁ = f₂ ≫ k ≫ pullback.fst s₁ t := by rw [hk, hk', hsq.w]
  have h₃ := (isIso_baseChangeMap_comp_etale_iff h₂ h₀.w w A).2 inferInstance
  exact (isIso_baseChangeMap_congr hk' hk w hsq.w A).1 h₃

/-- A map to `Y₁ ×_S S'` is étale if the map to `Y' = Y ×_S S'` is, for `Y₁ ⟶ Y` étale. -/
lemma etale_pullback_lift {S S' Y Y' Y₁ Y₂ : Scheme.{u}} {s : Y ⟶ S} {t : S' ⟶ S} {g : Y' ⟶ Y} {s' : Y' ⟶ S'}
    (hY : IsPullback g s' s t) {e : Y₁ ⟶ Y} [Etale e] {b : Y₂ ⟶ Y₁} {a : Y₂ ⟶ Y'} [Etale a] (hb : b ≫ e = a ≫ g)
    (hσ : b ≫ e ≫ s = (a ≫ s') ≫ t) : Etale (pullback.lift b (a ≫ s') hσ) := by
  let u := pullback.lift (pullback.fst (e ≫ s) t ≫ e) (pullback.snd (e ≫ s) t) (by
    rw [Category.assoc, pullback.condition]) ≫ hY.isoPullback.inv
  have hu₁ : u ≫ g = pullback.fst (e ≫ s) t ≫ e := by
    rw [Category.assoc, hY.isoPullback_inv_fst, pullback.lift_fst]
  have hu₂ : u ≫ s' = pullback.snd (e ≫ s) t := by
    rw [Category.assoc, hY.isoPullback_inv_snd, pullback.lift_snd]
  have hu : IsPullback (pullback.fst (e ≫ s) t) u e g :=
    IsPullback.of_bot (by rw [hu₂]; exact IsPullback.of_hasPullback (e ≫ s) t) hu₁.symm hY
  have : Etale u := MorphismProperty.of_isPullback hu inferInstance
  have hcomp : pullback.lift b (a ≫ s') hσ ≫ u = a := by
    apply hY.hom_ext
    · rw [Category.assoc, hu₁, pullback.lift_fst_assoc, hb]
    · rw [Category.assoc, hu₂, pullback.lift_snd]
  have : Etale (pullback.lift b (a ≫ s') hσ ≫ u) := by rw [hcomp]; infer_instance
  exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ u inferInstance this

end Square

/-- `F|(X₂)` and `(F|X₁)|X₂`, for étale `X₂ ⟶ X₁ ⟶ X`. -/
noncomputable def restrictGroupComp {X X₁ X₂ : Scheme.{u}} (G : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (e : X₁ ⟶ X) [Etale e]
    (c : X₂ ⟶ X₁) [Etale c] : restrictGroup G (c ≫ e) ≅ (Scheme.Etale.map c).op ⋙ restrictGroup G e :=
  NatIso.ofComponents (fun W ↦ G.mapIso
    (show (Scheme.Etale.map e).obj ((Scheme.Etale.map c).obj W.unop) ≅ (Scheme.Etale.map (c ≫ e)).obj W.unop from
      MorphismProperty.Over.isoMk (Iso.refl _) (by
        refine (Category.id_comp _).trans ?_
        exact (Category.assoc _ _ _).symm)).op) fun {U V} φ ↦ by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg G.map (Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_))
    exact (Category.id_comp _).trans (Category.comp_id _).symm

section InverseImage

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) {φ : F ⟶ G}
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a]
  {m : T' ⟶ T} (w : m ≫ e = a ≫ e₁ ≫ h)

lemma etalePullbackGroupHom_inverseImageGroupMap (W : T.Etale) (x : F.obj (op ((Scheme.Etale.map e).obj W))) :
    (etalePullbackGroupHom h hF hG φ).app _ (inverseImageGroupMap hF w W x) =
      inverseImageGroupMap hG w W (φ.app _ x) :=
  (NatTrans.naturality_apply (etalePullbackGroupHom h hF hG φ) (inverseImageProj w W).op
    ((Scheme.etaleUnitGroup h hF).app _ x)).trans
      (congrArg _ (etalePullbackGroupHom_unit h hF hG φ ((Scheme.Etale.map e).obj W) x))

/-- The map `h^* F ⟶ h^* G` on `T₁`. -/
noncomputable abbrev restrictPullbackGroupHom (φ : F ⟶ G) (e₁ : T₁ ⟶ X') [Etale e₁] :
    restrictGroup (Scheme.etalePullbackGroup h hF) e₁ ⟶ restrictGroup (Scheme.etalePullbackGroup h hG) e₁ :=
  Functor.whiskerLeft (Scheme.Etale.map e₁).op (etalePullbackGroupHom h hF hG φ)

variable {hG w}

/-- The inverse image of the quotient `Q/F` of a torsor. -/
lemma TorsorInverseImageMap.isQuotient (hφ : ∀ U, Function.Injective (φ.app U))
    {Q : Torsor T.smallEtaleTopology (restrictGroup G e)}
    {Q' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    (Θ : TorsorInverseImageMap hG w Q Q') {A : Sheaf T.smallEtaleTopology (Type u)} {π : Q.toSheaf ⟶ A}
    (hA : Torsor.IsQuotient (F := restrictGroup F e) (Functor.whiskerLeft (Scheme.Etale.map e).op φ) Q A π.hom) :
    Torsor.IsQuotient (Functor.whiskerLeft (Scheme.Etale.map a).op (restrictPullbackGroupHom hF hG φ e₁))
      (Scheme.etaleRestrictTorsor a Q') ((etalePullback m).obj A) (Θ.isInverseImageMap.lift π).hom := by
  refine Torsor.IsQuotient.inverseImage (α := fun W ↦ inverseImageGroupMap hG w W)
    (β := fun W ↦ inverseImageGroupMap hF w W) (isInverseImageMap_inverseImageGroupMap hF w) (fun U ↦ ?_)
    (isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e₁) a)
    (fun W x ↦ ?_) Θ.isInverseImageMap (fun W g x ↦ Θ.map_smul W g x) hA
  · exact injective_etalePullbackGroupHom h hF hG hφ _
  · exact etalePullbackGroupHom_inverseImageGroupMap hF hG w W x

end InverseImage

section Construction

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)} {φ : F ⟶ G}
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a]
  {m : T' ⟶ T} {w : m ≫ e = a ≫ e₁ ≫ h} {E : T.Etale} {N : T'.Etale}
  (k : N ⟶ (Scheme.Etale.pullback m).obj E)

/-- The map `N ⟶ E` given by `N ⟶ E ×_T T'`. -/
noncomputable abbrev leftProj : N.left ⟶ E.left := k.left ≫ pullback.fst E.hom m

lemma leftProj_comp : leftProj k ≫ E.hom = N.hom ≫ m := by
  have hk : k.left ≫ pullback.snd E.hom m = N.hom := MorphismProperty.Over.w k
  rw [leftProj, Category.assoc, pullback.condition, reassoc_of% hk]

instance etale_etaleOverHom (E : T.Etale) : Etale E.hom := E.prop

omit [Etale e] [Etale e₁] [Etale a] in
include w in
lemma leftProj_comp_comp : leftProj k ≫ E.hom ≫ e = (N.hom ≫ a) ≫ e₁ ≫ h := by
  rw [← Category.assoc, leftProj_comp, Category.assoc, w, Category.assoc]

/-- `W ×_E N`, as a scheme over `T'`, maps to `W ×_T T'`. -/
noncomputable def leftProjProj (W : E.left.Etale) :
    (Scheme.Etale.map N.hom).obj ((Scheme.Etale.pullback (leftProj k)).obj W) ⟶
      (Scheme.Etale.pullback m).obj ((Scheme.Etale.map E.hom).obj W) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst W.hom (leftProj k)) (pullback.snd W.hom (leftProj k) ≫ N.hom) (by
      change pullback.fst W.hom (leftProj k) ≫ W.hom ≫ E.hom = _
      rw [pullback.condition_assoc, leftProj_comp, Category.assoc]))
    (pullback.lift_snd _ _ _)

lemma leftProjProj_left_fst (W : E.left.Etale) : (leftProjProj k W).left ≫
    pullback.fst ((Scheme.Etale.map E.hom).obj W).hom m = pullback.fst W.hom (leftProj k) :=
  pullback.lift_fst _ _ _

lemma leftProjProj_left_snd (W : E.left.Etale) : (leftProjProj k W).left ≫
    pullback.snd ((Scheme.Etale.map E.hom).obj W).hom m = pullback.snd W.hom (leftProj k) ≫ N.hom :=
  pullback.lift_snd _ _ _

lemma leftProjProj_naturality {W W' : E.left.Etale} (ψ : W' ⟶ W) :
    (Scheme.Etale.map N.hom).map ((Scheme.Etale.pullback (leftProj k)).map ψ) ≫ leftProjProj k W =
      leftProjProj k W' ≫ (Scheme.Etale.pullback m).map ((Scheme.Etale.map E.hom).map ψ) := by
  have h₁ : ((Scheme.Etale.pullback m).map ((Scheme.Etale.map E.hom).map ψ)).left ≫
      pullback.fst ((Scheme.Etale.map E.hom).obj W).hom m =
        pullback.fst ((Scheme.Etale.map E.hom).obj W').hom m ≫ ψ.left := pullback.lift_fst _ _ _
  have h₂ : ((Scheme.Etale.pullback m).map ((Scheme.Etale.map E.hom).map ψ)).left ≫
      pullback.snd ((Scheme.Etale.map E.hom).obj W).hom m =
        pullback.snd ((Scheme.Etale.map E.hom).obj W').hom m := pullback.lift_snd _ _ _
  have h₃ : ((Scheme.Etale.pullback (leftProj k)).map ψ).left ≫ pullback.fst W.hom (leftProj k) =
      pullback.fst W'.hom (leftProj k) ≫ ψ.left := pullback.lift_fst _ _ _
  have h₄ : ((Scheme.Etale.pullback (leftProj k)).map ψ).left ≫ pullback.snd W.hom (leftProj k) =
      pullback.snd W'.hom (leftProj k) := pullback.lift_snd _ _ _
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (leftProjProj_left_fst k W)).trans (h₃.trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ.left) (leftProjProj_left_fst k W'))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (leftProjProj_left_snd k W)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ N.hom) h₄)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (leftProjProj_left_snd k W'))).symm

/-- `U` over `T₁` by the composite `U ⟶ N ⟶ T' ⟶ T₁`, in two ways. -/
noncomputable def mapMapHom (a : T' ⟶ T₁) [Etale a] (U : N.left.Etale) :
    (Scheme.Etale.map (N.hom ≫ a)).obj U ⟶ (Scheme.Etale.map a).obj ((Scheme.Etale.map N.hom).obj U) :=
  MorphismProperty.Over.homMk (𝟙 U.left) (by
    refine (Category.id_comp _).trans ?_
    exact Category.assoc _ _ _)

lemma mapMapHom_naturality (a : T' ⟶ T₁) [Etale a] {U V : N.left.Etale} (ψ : V ⟶ U) :
    (Scheme.Etale.map (N.hom ≫ a)).map ψ ≫ mapMapHom a U =
      mapMapHom a V ≫ (Scheme.Etale.map a).map ((Scheme.Etale.map N.hom).map ψ) :=
  MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The sections of the group: the two ways to go from `F(W)` to `(h^* F)(W ×_E N)`. -/
lemma inverseImageGroupMap_leftProj (W : E.left.Etale) (g : F.obj (op ((Scheme.Etale.map (E.hom ≫ e)).obj W))) :
    (restrictGroup (Scheme.etalePullbackGroup h hF) e₁).map (mapMapHom a _).op
      ((restrictGroup (Scheme.etalePullbackGroup h hF) e₁).map ((Scheme.Etale.map a).map (leftProjProj k W)).op
        (inverseImageGroupMap hF w ((Scheme.Etale.map E.hom).obj W)
          ((restrictGroupComp F e E.hom).hom.app (op W) g))) =
      inverseImageGroupMap hF (leftProj_comp_comp (w := w) k) W g := by
  let F' := Scheme.etalePullbackGroup h hF
  let η := Scheme.etaleUnitGroup h hF
  let i : (Scheme.Etale.map e).obj ((Scheme.Etale.map E.hom).obj W) ⟶ (Scheme.Etale.map (E.hom ≫ e)).obj W :=
    MorphismProperty.Over.homMk (𝟙 W.left) (by
      refine (Category.id_comp _).trans ?_
      exact (Category.assoc _ _ _).symm)
  have h₀ : (restrictGroupComp F e E.hom).hom.app (op W) g = F.map i.op g := rfl
  have h₁ : η.app (op ((Scheme.Etale.map e).obj ((Scheme.Etale.map E.hom).obj W))) (F.map i.op g) =
      F'.map ((Scheme.Etale.pullback h).map i).op (η.app (op ((Scheme.Etale.map (E.hom ≫ e)).obj W)) g) :=
    NatTrans.naturality_apply η i.op g
  rw [h₀]
  change F'.map ((Scheme.Etale.map e₁).map (mapMapHom a _)).op
    (F'.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map (leftProjProj k W))).op
      (F'.map (inverseImageProj w _).op (η.app _ (F.map i.op g)))) = F'.map (inverseImageProj _ W).op (η.app _ g)
  rw [h₁, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    ← op_comp]
  refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback h).obj ((Scheme.Etale.map (E.hom ≫ e)).obj W) ↦
    F'.map r.op (η.app _ g)) (MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_))
  · change ((𝟙 _ ≫ (leftProjProj k W).left ≫ (inverseImageProj w _).left) ≫
      ((Scheme.Etale.pullback h).map i).left) ≫ pullback.fst (W.hom ≫ E.hom ≫ e) h = _
    have h₂ : ((Scheme.Etale.pullback h).map i).left ≫ pullback.fst (W.hom ≫ E.hom ≫ e) h =
        pullback.fst ((W.hom ≫ E.hom) ≫ e) h := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have h₃ : (inverseImageProj w ((Scheme.Etale.map E.hom).obj W)).left ≫ pullback.fst ((W.hom ≫ E.hom) ≫ e) h =
        pullback.fst (W.hom ≫ E.hom) m := pullback.lift_fst _ _ _
    have h₄ : (inverseImageProj (leftProj_comp_comp (w := w) k) W).left ≫ pullback.fst (W.hom ≫ E.hom ≫ e) h =
        pullback.fst W.hom (leftProj k) := pullback.lift_fst _ _ _
    refine Eq.trans ?_ h₄.symm
    rw [Category.id_comp, Category.assoc, Category.assoc, h₂, h₃]
    exact leftProjProj_left_fst k W
  · change ((𝟙 _ ≫ (leftProjProj k W).left ≫ (inverseImageProj w _).left) ≫
      ((Scheme.Etale.pullback h).map i).left) ≫ pullback.snd (W.hom ≫ E.hom ≫ e) h = _
    have h₂ : ((Scheme.Etale.pullback h).map i).left ≫ pullback.snd (W.hom ≫ E.hom ≫ e) h =
        pullback.snd ((W.hom ≫ E.hom) ≫ e) h := pullback.lift_snd _ _ _
    have h₃ : (inverseImageProj w ((Scheme.Etale.map E.hom).obj W)).left ≫ pullback.snd ((W.hom ≫ E.hom) ≫ e) h =
        pullback.snd (W.hom ≫ E.hom) m ≫ a ≫ e₁ := pullback.lift_snd _ _ _
    have h₄ : (inverseImageProj (leftProj_comp_comp (w := w) k) W).left ≫ pullback.snd (W.hom ≫ E.hom ≫ e) h =
        pullback.snd W.hom (leftProj k) ≫ (N.hom ≫ a) ≫ e₁ := pullback.lift_snd _ _ _
    have h₅ : (leftProjProj k W).left ≫ pullback.snd (W.hom ≫ E.hom) m = _ := leftProjProj_left_snd k W
    refine Eq.trans ?_ h₄.symm
    rw [Category.id_comp, Category.assoc, Category.assoc, h₂, h₃, reassoc_of% h₅]
    simp only [Category.assoc]

variable (hφ : ∀ U, Function.Injective (φ.app U))
  {Q : Torsor T.smallEtaleTopology (restrictGroup G e)}
  {Q' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
  (Θ : TorsorInverseImageMap hG w Q Q') {A : Sheaf T.smallEtaleTopology (Type u)} {π : Q.toSheaf ⟶ A}
  (hA : Torsor.IsQuotient (F := restrictGroup F e) (Functor.whiskerLeft (Scheme.Etale.map e).op φ) Q A π.hom)
  {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) e₁)}
  (ι' : Torsor.HomOver (restrictPullbackGroupHom hF hG φ e₁) P' Q')

/-- The restriction to `T'` of an equivariant map. -/
noncomputable def restrictHomOver (a : T' ⟶ T₁) [Etale a] :
    Torsor.HomOver (Functor.whiskerLeft (Scheme.Etale.map a).op (restrictPullbackGroupHom hF hG φ e₁))
      (Scheme.etaleRestrictTorsor a P') (Scheme.etaleRestrictTorsor a Q') where
  hom := Functor.whiskerLeft (Scheme.Etale.map a).op ι'.hom
  map_smul _ g x := ι'.map_smul _ g x

include hφ hA in
/-- Let `P'` be a torsor under `h^* F` on `T₁`, `P' ⟶ Q'` an equivariant map to a torsor under `h^* G`, where `Q'` is on
`T'` the inverse image of `Q`. Suppose that the section of the inverse image of `Q/F` defined by `P'` comes over `N`
from a section of `Q/F` over `E`. Then `P'` comes over `N` from a torsor on `E`. -/
theorem exists_torsor_of_section {x' : ∀ U : T'.Etaleᵒᵖ, ((etalePullback m).obj A).obj.obj U}
    (hx' : ∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback m).obj A).obj.map f (x' U) = x' V)
    (hP : ∀ (U : T'.Etaleᵒᵖ) (p : (Scheme.etaleRestrictTorsor a P').obj.obj U),
      (Θ.isInverseImageMap.lift π).hom.app U ((restrictHomOver hF ι' a).hom.app U p) = x' U)
    (x : A.obj.obj (op E))
    (hx : x' (op N) = ((etalePullback m).obj A).obj.map k.op (etaleUnitApp m A E x)) :
    ∃ P : Torsor E.left.smallEtaleTopology (restrictGroup F (E.hom ≫ e)),
      Nonempty (TorsorInverseImageMap hF (leftProj_comp_comp (w := w) k) P P') := by
  have hQ' := Θ.isQuotient hF hφ hA
  -- the section `x` of `A` over the étale schemes over `E`
  let r (W : E.left.Etale) : (Scheme.Etale.map E.hom).obj W ⟶ E := MorphismProperty.Over.homMk W.hom rfl
  let sx (U : E.left.Etaleᵒᵖ) : A.obj.obj (op ((Scheme.Etale.map E.hom).obj U.unop)) := A.obj.map (r U.unop).op x
  have hsx ⦃U V : E.left.Etaleᵒᵖ⦄ (f : U ⟶ V) : A.obj.map ((Scheme.Etale.map E.hom).op.map f) (sx U) = sx V := by
    refine (Functor.map_comp_apply _ _ _ _).symm.trans ?_
    refine congrArg (fun r : _ ⟶ E ↦ A.obj.map r.op x) (MorphismProperty.Over.Hom.ext ?_)
    exact MorphismProperty.Over.w f.unop
  have hA₃ := hA.restrict E.left.smallEtaleTopology (Scheme.Etale.map E.hom)
  let P₃ := hA₃.fiberTorsor (fun U ↦ hφ _) sx hsx
  -- the sections of `Q'` given by the sections of `Q` over `x`
  let U₀ (W : E.left.Etale) : T'.Etale := (Scheme.Etale.map N.hom).obj ((Scheme.Etale.pullback (leftProj k)).obj W)
  let θ (W : E.left.Etale) (q : Q.obj.obj (op ((Scheme.Etale.map E.hom).obj W))) :
      (Scheme.etaleRestrictTorsor a Q').obj.obj (op (U₀ W)) :=
    (Scheme.etaleRestrictTorsor a Q').obj.map (leftProjProj k W).op (Θ.app _ q)
  have hθ (W : E.left.Etale) (q : Q.obj.obj (op ((Scheme.Etale.map E.hom).obj W)))
      (hq : π.hom.app _ q = sx (op W)) :
      (Θ.isInverseImageMap.lift π).hom.app (op (U₀ W)) (θ W q) = x' (op (U₀ W)) := by
    have e₁ : (Θ.isInverseImageMap.lift π).hom.app (op (U₀ W)) (θ W q) =
        ((etalePullback m).obj A).obj.map (leftProjProj k W).op
          (etaleUnitApp m A _ (π.hom.app _ q)) :=
      (NatTrans.naturality_apply (Θ.isInverseImageMap.lift π).hom (leftProjProj k W).op (Θ.app _ q)).trans
        (congrArg _ (Θ.isInverseImageMap.lift_app π _ q))
    let l : U₀ W ⟶ N := MorphismProperty.Over.homMk ((Scheme.Etale.pullback (leftProj k)).obj W).hom rfl
    have e₂ : leftProjProj k W ≫ (Scheme.Etale.pullback m).map (r W) = l ≫ k := by
      have h₁ : ((Scheme.Etale.pullback m).map (r W)).left ≫ pullback.fst E.hom m =
          pullback.fst ((Scheme.Etale.map E.hom).obj W).hom m ≫ W.hom := pullback.lift_fst _ _ _
      have h₂ : ((Scheme.Etale.pullback m).map (r W)).left ≫ pullback.snd E.hom m =
          pullback.snd ((Scheme.Etale.map E.hom).obj W).hom m := pullback.lift_snd _ _ _
      have h₃ : k.left ≫ pullback.snd E.hom m = N.hom := MorphismProperty.Over.w k
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) (leftProjProj_left_fst k W))).trans ?_
        exact (pullback.condition (f := W.hom) (g := leftProj k)).trans (Category.assoc _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
        refine (leftProjProj_left_snd k W).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃)).symm
    rw [e₁, hq, ← hx' l.op, hx, ← Functor.map_comp_apply, ← op_comp, ← e₂, op_comp, Functor.map_comp_apply]
    exact congrArg _ ((isInverseImageMap_unit m A).naturality (r W) x).symm
  -- they come from sections of `P'`
  have hp (W : E.left.Etale) (q : P₃.obj.obj (op W)) : ∃! p : (Scheme.etaleRestrictTorsor a P').obj.obj (op (U₀ W)),
      (restrictHomOver hF ι' a).hom.app _ p = θ W q.1 :=
    hQ'.exists_of_app_eq (fun U ↦ injective_etalePullbackGroupHom h hF hG hφ _) (restrictHomOver hF ι' a) hx' hP
      (θ W q.1) (hθ W q.1 q.2)
  choose p hp hpu using hp
  let κ (W : E.left.Etale) := mapMapHom a ((Scheme.Etale.pullback (leftProj k)).obj W)
  refine ⟨P₃.ofGroupHom (restrictGroupComp F e E.hom).hom, ⟨?_⟩⟩
  refine
    { app := fun W q ↦ P'.obj.map (κ W).op (p W q)
      naturality := fun {W W'} ψ q ↦ ?_
      map_smul := fun W g q ↦ ?_ }
  · let ψ' := (Scheme.Etale.pullback (leftProj k)).map ψ
    have h₁ : (Scheme.etaleRestrictTorsor a P').obj.map ((Scheme.Etale.map N.hom).map ψ').op (p W q) =
        p W' (P₃.obj.map ψ.op q) := by
      refine hpu W' _ _ ?_
      refine (NatTrans.naturality_apply (restrictHomOver hF ι' a).hom ((Scheme.Etale.map N.hom).map ψ').op
        (p W q)).trans ?_
      rw [hp W q]
      change (Scheme.etaleRestrictTorsor a Q').obj.map ((Scheme.Etale.map N.hom).map ψ').op
        ((Scheme.etaleRestrictTorsor a Q').obj.map (leftProjProj k W).op (Θ.app _ q.1)) =
        (Scheme.etaleRestrictTorsor a Q').obj.map (leftProjProj k W').op (Θ.app _ (Q.obj.map _ q.1))
      rw [map_map_eq_of_comp_eq (leftProjProj_naturality k ψ)]
      exact congrArg _ (Θ.naturality ((Scheme.Etale.map E.hom).map ψ) q.1)
    change _ = P'.obj.map (κ W').op (p W' (P₃.obj.map ψ.op q))
    rw [← h₁]
    exact map_map_eq_of_comp_eq (A := P'.obj) (mapMapHom_naturality a ψ') (p W q)
  · let g₁ : ((Scheme.Etale.map E.hom).op ⋙ restrictGroup F e).obj (op W) :=
      (restrictGroupComp F e E.hom).hom.app (op W) g
    let γ : ((Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hF) e₁).obj (op (U₀ W)) :=
      (restrictGroup (Scheme.etalePullbackGroup h hF) e₁).map ((Scheme.Etale.map a).map (leftProjProj k W)).op
        (inverseImageGroupMap hF w _ g₁)
    have h₁ : (show (Scheme.etaleRestrictTorsor a P').obj.obj (op (U₀ W)) from γ • p W q) =
        p W (g₁ • (show P₃.obj.obj (op W) from q) : P₃.obj.obj (op W)) := by
      refine hpu W _ _ ?_
      refine ((restrictHomOver hF ι' a).map_smul (op (U₀ W)) γ (p W q)).trans ?_
      refine (congrArg _ (hp W q)).trans ?_
      have h₂ : (Functor.whiskerLeft (Scheme.Etale.map a).op (restrictPullbackGroupHom hF hG φ e₁)).app
          (op (U₀ W)) γ = (restrictGroup (Scheme.etalePullbackGroup h hG) e₁).map
            ((Scheme.Etale.map a).map (leftProjProj k W)).op (inverseImageGroupMap hG w _ (φ.app _ g₁)) := by
        refine (NatTrans.naturality_apply (restrictPullbackGroupHom hF hG φ e₁) _ _).trans ?_
        exact congrArg _ (etalePullbackGroupHom_inverseImageGroupMap hF hG w _ g₁)
      rw [h₂]
      change _ = (Scheme.etaleRestrictTorsor a Q').obj.map (leftProjProj k W).op (Θ.app _
        ((show (restrictGroup G e).obj (op ((Scheme.Etale.map E.hom).obj W)) from φ.app _ g₁) •
          (show Q.obj.obj (op ((Scheme.Etale.map E.hom).obj W)) from q.1)))
      rw [Θ.map_smul]
      exact (Q'.map_smul' ((Scheme.Etale.map a).map (leftProjProj k W)).op _ _).symm
    change P'.obj.map (κ W).op (p W (g₁ • (show P₃.obj.obj (op W) from q) : P₃.obj.obj (op W))) = _
    rw [← h₁]
    refine (P'.map_smul' (κ W).op γ (p W q)).trans ?_
    exact congrArg (· • P'.obj.map (κ W).op (p W q)) (inverseImageGroupMap_leftProj hF k W g)

end Construction

variable {S X Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) {φ : F ⟶ G}

variable {s f hG} in
set_option maxHeartbeats 1000000 in
/-- XIII 1.13 2), surjectivity of `a₁`: let `φ : F ⟶ G` be an injective map of sheaves of groups. If `a₁` is surjective
for `G`, and if for every étale `Y₁ ⟶ Y` and every torsor `Q` under `G₁` the quotient `Q/F₁` is cohomologically
proper in dimension `≤ 0`, then `a₁` is surjective for `F`. -/
theorem isSurjectiveBaseChangeR1_of_injective (hφ : ∀ U, Function.Injective (φ.app U))
    (HG : IsSurjectiveBaseChangeR1 s f hG)
    (HQ : ∀ ⦃Y₁ X₁ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁),
      IsPullback e' f₁ f e → ∀ (Q : Torsor X₁.smallEtaleTopology (restrictGroup G e'))
        (A : Sheaf X₁.smallEtaleTopology (Type u)) (π : Q.obj ⟶ A.obj),
        Torsor.IsQuotient (F := restrictGroup F e') (Functor.whiskerLeft (Scheme.Etale.map e').op φ) Q A π →
          IsCohomologicallyProperLEZero (e ≫ s) f₁ A) :
    IsSurjectiveBaseChangeR1 s f hF := by
  intro S' Y' X' t s' g h f' hY hX Y'₁ X'₁ e₁ _ e'₁ _ f'₁ hsq P' y'
  let φ' : restrictGroup (Scheme.etalePullbackGroup h hF) e'₁ ⟶
      restrictGroup (Scheme.etalePullbackGroup h hG) e'₁ :=
    Functor.whiskerLeft (Scheme.Etale.map e'₁).op (etalePullbackGroupHom h hF hG φ)
  have hφ' (U) : Function.Injective (φ'.app U) := injective_etalePullbackGroupHom h hF hG hφ _
  have hG' := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hG) e'₁
  -- the torsor `Q'` deduced from `P'` comes from a torsor `Q`, locally on `Y'₁`
  let Q' := P'.changeGroup φ' hG'
  let ι' : Torsor.HomOver φ' P' Q' := P'.toChangeGroup φ' hG'
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, Q, Y'₂, X'₂, a, _, b, hb, a', _, f'₂, hsq₂, b', hb', w, ⟨y₂, hy₂⟩, ⟨Θ⟩⟩ :=
    HG t s' g h f' hY hX e₁ e'₁ f'₁ hsq Q' y'
  -- the quotient `Q/F`
  let φ₁ : restrictGroup F e' ⟶ restrictGroup G e' := Functor.whiskerLeft (Scheme.Etale.map e').op φ
  obtain ⟨A, π, hA⟩ := Q.exists_isQuotient (φ := φ₁) (fun U ↦ hφ _) (isSheaf_restrictGroup hF e')
  let πs : Q.toSheaf ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _) π
  let πs : Q.toSheaf ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _) π
  -- the section of the inverse image of `Q/F` defined by `P'`
  obtain ⟨x', hx', hP⟩ := (Θ.isQuotient hF hφ (π := πs) hA).exists_section (restrictHomOver hF ι' a')
  -- it comes from a section of `Q/F`, locally
  have hσ : b ≫ e ≫ s = ((a ≫ e₁) ≫ s') ≫ t := by rw [reassoc_of% hb, hY.w, Category.assoc, Category.assoc]
  have hb₁ : b ≫ e = (a ≫ e₁) ≫ g := by rw [hb, Category.assoc]
  have := etale_pullback_lift hY hb₁ hσ
  have hsq₃ : IsPullback b' f'₂ f₁ b := by
    refine IsPullback.of_right (h₁₂ := e') (h₂₂ := e) (v₁₃ := f) ?_ hb' hsq₁
    rw [w, hb]
    exact hsq₂.paste_horiz (hsq.paste_horiz hX)
  have hiso : IsIso ((etaleBaseChangeMap hb').app A) :=
    (HQ e e' f₁ hsq₁ Q A π hA).isIso_of_etale hσ hsq₃
  obtain ⟨N, c, V, l, x, ⟨n, hn⟩, hxx⟩ := exists_section_of_isIso_baseChangeMap hb' A (Scheme.Etale.top Y'₂)
    (x' (op ((Scheme.Etale.pullback f'₂).obj (Scheme.Etale.top Y'₂)))) y₂
  rw [hx'] at hxx
  -- conclusion
  let E := (Scheme.Etale.pullback f₁).obj V
  let N' := (Scheme.Etale.pullback f'₂).obj N
  let k : N' ⟶ (Scheme.Etale.pullback b').obj E :=
    (Scheme.Etale.pullback f'₂).map l ≫ (Scheme.Etale.baseChangeComparison hb').app V
  obtain ⟨P, hPP⟩ := exists_torsor_of_section hF k hφ Θ hA ι' hx' hP x hxx
  have hVE : IsPullback E.hom (pullback.fst V.hom f₁) f₁ V.hom := (IsPullback.of_hasPullback V.hom f₁).flip
  have hNN : IsPullback N'.hom (pullback.fst N.hom f'₂) f'₂ N.hom := (IsPullback.of_hasPullback N.hom f'₂).flip
  have hl₁ : l.left ≫ pullback.snd V.hom b = N.hom := MorphismProperty.Over.w l
  have hl₂ : (l.left ≫ pullback.fst V.hom b) ≫ V.hom = N.hom ≫ b := by
    rw [Category.assoc, pullback.condition, reassoc_of% hl₁]
  refine ⟨V.left, E.left, V.hom ≫ e, inferInstance, E.hom ≫ e', inferInstance, pullback.fst V.hom f₁,
    hVE.paste_horiz hsq₁, P, N.left, N'.left, N.hom ≫ a, inferInstance,
    l.left ≫ pullback.fst V.hom b, ?_, N'.hom ≫ a', inferInstance, pullback.fst N.hom f'₂,
    hNN.paste_horiz hsq₂, leftProj k, ?_, leftProj_comp_comp (w := w) k, ?_, hPP⟩
  · rw [← Category.assoc, hl₂, Category.assoc, hb, Category.assoc]
  · have hk₁ : leftProj k ≫ pullback.fst V.hom f₁ = pullback.fst N.hom f'₂ ≫ l.left ≫ pullback.fst V.hom b := by
      have h₁ : ((Scheme.Etale.pullback f'₂).map l).left ≫ pullback.fst ((Scheme.Etale.pullback b).obj V).hom f'₂ =
          pullback.fst N.hom f'₂ ≫ l.left := pullback.lift_fst _ _ _
      have h₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hb' V
      change ((((Scheme.Etale.pullback f'₂).map l).left ≫ Scheme.Etale.baseChangeComparisonHom hb' V.hom) ≫
        pullback.fst E.hom b') ≫ pullback.fst V.hom f₁ = _
      rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁]
    exact hk₁
  · refine ⟨n, ?_⟩
    have h₁ : c.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    rw [Scheme.Hom.comp_apply, ← hy₂]
    exact congrArg a ((congr($h₁.symm n)).trans hn)

end SGA.SGA1.ExposeXIII
