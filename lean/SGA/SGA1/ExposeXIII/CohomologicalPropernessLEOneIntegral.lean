/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageGroup
import SGA.SGA1.ExposeXIII.TorsorInverseImage

/-!
# SGA 1, Exposé XIII, 1.9 in dimension `≤ 1`: integral morphisms

Let `f : X ⟶ Y` be integral, `g : Y ⟶ Z`, and `F` a sheaf of groups on `X`.

* `isSurjectiveBaseChangeR1_pushforward_of_isIntegralHom`: if `a₁` is surjective for `(F, f ≫ g)`, it is for
  `(f_* F, g)`.
* `IsCohomologicallyProperLEOneGroup.pushforward_of_isIntegralHom`: 1.9 in dimension `≤ 1`, one direction: if
  `(F, f ≫ g)` is cohomologically proper in dimension `≤ 1`, then so is `(f_* F, g)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp IsInverseImageMap
  isInverseImageMap_unit map_map_eq_of_comp_eq)
open AlgebraicGeometry.Scheme.IsInverseImageMap (restrictProj)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- Two maps to the inverse image on `X'` of the inverse image on `X` of `U` agree if they agree as maps to `U`. -/
lemma etale_pullback_pullback_hom_ext {X X' Y : Scheme.{u}} {f : X ⟶ Y} {h : X' ⟶ X} {U : Y.Etale} {W : X'.Etale}
    {a b : W ⟶ (Scheme.Etale.pullback h).obj ((Scheme.Etale.pullback f).obj U)}
    (hab : (a.left ≫ pullback.fst ((Scheme.Etale.pullback f).obj U).hom h) ≫ pullback.fst U.hom f =
      (b.left ≫ pullback.fst ((Scheme.Etale.pullback f).obj U).hom h) ≫ pullback.fst U.hom f) : a = b := by
  have ha : a.left ≫ pullback.snd ((Scheme.Etale.pullback f).obj U).hom h = W.hom := MorphismProperty.Over.w a
  have hb : b.left ≫ pullback.snd ((Scheme.Etale.pullback f).obj U).hom h = W.hom := MorphismProperty.Over.w b
  have hc : pullback.fst ((Scheme.Etale.pullback f).obj U).hom h ≫ pullback.snd U.hom f =
      pullback.snd ((Scheme.Etale.pullback f).obj U).hom h ≫ h := pullback.condition
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (pullback.hom_ext hab ?_) (ha.trans hb.symm))
  rw [Category.assoc, Category.assoc, hc, reassoc_of% ha, reassoc_of% hb]

lemma grp_map_map₃ {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ GrpCat.{u}) {U V W T : C} (a : T ⟶ W) (b : W ⟶ V)
    (c : V ⟶ U) (x : F.obj (op U)) : F.map a.op (F.map b.op (F.map c.op x)) = F.map (a ≫ b ≫ c).op x := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Category.assoc]

section Maps

variable {X X' T' : Scheme.{u}} {h : X' ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (q : T' ⟶ X') [Etale q]

/-- The map `F(W) → (h^* F)(W ×_X T')`, for `T'` étale over `X'`. -/
noncomputable def restrictUnitGroupMap (W : X.Etale) : F.obj (op W) →*
    (restrictGroup (Scheme.etalePullbackGroup h hF) q).obj (op ((Scheme.Etale.pullback (q ≫ h)).obj W)) :=
  (((Scheme.etalePullbackGroup h hF).map (restrictProj h q W).op).hom).comp
    (((Scheme.etaleUnitGroup h hF).app (op W)).hom)

lemma isInverseImageMap_restrictUnitGroupMap : IsInverseImageMap (q ≫ h) (F ⋙ forget GrpCat)
    (restrictGroup (Scheme.etalePullbackGroup h hF) q ⋙ forget GrpCat) (fun W g ↦ restrictUnitGroupMap hF q W g) :=
  IsInverseImageMap.restrictEtale q (isInverseImageMap_unit h (PresheafOfGroups.toSheaf F hF))

variable {Y Y₁ : Scheme.{u}} {f : X ⟶ Y} {f₁ : T' ⟶ Y₁} {m : Y₁ ⟶ Y} (w : (q ≫ h) ≫ f = f₁ ≫ m)

/-- The map `(f_* F)(V) → (f₁_* h^* F)(V ×_Y Y₁)`. -/
noncomputable def pushforwardUnitGroupMap (V : Y.Etale) : (pushforwardGroup f F).obj (op V) →*
    (pushforwardGroup f₁ (restrictGroup (Scheme.etalePullbackGroup h hF) q)).obj
      (op ((Scheme.Etale.pullback m).obj V)) :=
  ((restrictGroup (Scheme.etalePullbackGroup h hF) q).map
    ((Scheme.Etale.baseChangeComparison w).app V).op).hom.comp
      (restrictUnitGroupMap hF q ((Scheme.Etale.pullback f).obj V))

lemma isInverseImageMap_pushforwardUnitGroupMap
    (hw : IsIso ((etaleBaseChangeMap w).app (PresheafOfGroups.toSheaf F hF))) :
    IsInverseImageMap m (pushforwardGroup f F ⋙ forget GrpCat)
      (pushforwardGroup f₁ (restrictGroup (Scheme.etalePullbackGroup h hF) q) ⋙ forget GrpCat)
      (fun V g ↦ pushforwardUnitGroupMap hF q w V g) :=
  IsInverseImageMap.pushforward (A := PresheafOfGroups.toSheaf F hF)
    (A' := PresheafOfGroups.toSheaf (restrictGroup (Scheme.etalePullbackGroup h hF) q)
      (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) q))
    (isInverseImageMap_restrictUnitGroupMap hF q) w

end Maps

section Compat

variable {X X' Y Y' X₁ Y₁ X'₁ Y'₁ X'₂ Y'₂ : Scheme.{u}} {f : X ⟶ Y} {h : X' ⟶ X} {k : Y' ⟶ Y}
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {ex : X'₁ ⟶ X'} [Etale ex] {e'₁ : Y'₁ ⟶ Y'} [Etale e'₁] {fx : X'₁ ⟶ Y'₁}
  (wx : (ex ≫ h) ≫ f = fx ≫ e'₁ ≫ k)
  {e' : X₁ ⟶ X} [Etale e'] {eY : Y₁ ⟶ Y} [Etale eY] {φ₁ : X₁ ⟶ Y₁} (hφ₁ : IsPullback e' φ₁ f eY)
  {a' : X'₂ ⟶ X'₁} [Etale a'] {aY : Y'₂ ⟶ Y'₁} [Etale aY] {ψ : X'₂ ⟶ Y'₂} (hψ : IsPullback a' ψ fx aY)
  {b' : X'₂ ⟶ X₁} {bY : Y'₂ ⟶ Y₁} (hb : b' ≫ φ₁ = ψ ≫ bY) (w : b' ≫ e' = a' ≫ ex ≫ h)
  (wY : bY ≫ eY = aY ≫ e'₁ ≫ k)

/-- The map `(V ×_{Y₁} Y'₂) ×_{Y'₁} X'₁ ⟶ (V ×_{Y₁} X₁) ×_{X₁} X'₂`. -/
noncomputable def integralProj (V : Y₁.Etale) :
    (Scheme.Etale.pullback fx).obj ((Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)) ⟶
      (Scheme.Etale.map a').obj ((Scheme.Etale.pullback b').obj ((Scheme.Etale.pullback φ₁).obj V)) :=
  (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).inv ≫
    (Scheme.Etale.map a').map ((Scheme.Etale.baseChangeComparison hb).app V)

lemma integralProj_left_fst_fst (V : Y₁.Etale) :
    ((integralProj hψ hb V).left ≫ pullback.fst ((Scheme.Etale.pullback φ₁).obj V).hom b') ≫
      pullback.fst V.hom φ₁ = pullback.fst ((Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)).hom fx ≫
        pullback.fst V.hom bY := by
  have h₁ := Scheme.etalePullbackMapIso_hom_left_fst hψ ((Scheme.Etale.pullback bY).obj V)
  have h₂ : (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).inv.left ≫
      pullback.fst ((Scheme.Etale.pullback bY).obj V).hom ψ =
        pullback.fst ((Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)).hom fx := by
    have h₃ : (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).inv.left ≫
        (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).hom.left = 𝟙 _ :=
      congrArg (fun m ↦ m.left) (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).inv_hom_id
    exact (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃).trans (Category.id_comp _)))
  have h₄ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hb V
  change (((Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).inv.left ≫
    Scheme.Etale.baseChangeComparisonHom hb V.hom) ≫ pullback.fst ((Scheme.Etale.pullback φ₁).obj V).hom b') ≫
      pullback.fst V.hom φ₁ = _
  rw [Category.assoc, Category.assoc, h₄, reassoc_of% h₂]

lemma integralProj_naturality {V V' : Y₁.Etale} (ρ : V' ⟶ V) :
    (Scheme.Etale.pullback fx).map ((Scheme.Etale.map aY).map ((Scheme.Etale.pullback bY).map ρ)) ≫
        integralProj hψ hb V =
      integralProj hψ hb V' ≫ (Scheme.Etale.map a').map ((Scheme.Etale.pullback b').map
        ((Scheme.Etale.pullback φ₁).map ρ)) := by
  have h₁ := Scheme.etalePullbackMapIso_naturality hψ ((Scheme.Etale.pullback bY).map ρ)
  have h₂ := (Scheme.Etale.baseChangeComparison hb).naturality ρ
  have h₃ : (Scheme.Etale.pullback fx).map ((Scheme.Etale.map aY).map ((Scheme.Etale.pullback bY).map ρ)) ≫
      (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).inv =
        (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V')).inv ≫
          (Scheme.Etale.map a').map ((Scheme.Etale.pullback ψ).map ((Scheme.Etale.pullback bY).map ρ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h₁
  rw [integralProj, integralProj, reassoc_of% h₃, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun r ↦ _ ≫ (Scheme.Etale.map a').map r) h₂

/-- The two ways to go from `(f_* F)(V)` to `(h^* F)((V ×_{Y₁} Y'₂) ×_{Y'₁} X'₁)`. -/
lemma integralProj_inverseImageGroupMap
    (ι : pushforwardGroup fx (restrictGroup (Scheme.etalePullbackGroup h hF) ex) ⟶
      restrictGroup (Scheme.etalePullbackGroup k (isSheaf_pushforwardGroup hF f)) e'₁)
    (hι : ∀ (V : Y.Etale) (g : (pushforwardGroup f F).obj (op V)),
      ι.app _ (pushforwardUnitGroupMap hF ex wx V g) =
        restrictUnitGroupMap (isSheaf_pushforwardGroup hF f) e'₁ V g)
    (V : Y₁.Etale) (g : (pushforwardGroup f F).obj (op ((Scheme.Etale.map eY).obj V))) :
    ι.app (op ((Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)))
        ((restrictGroup (Scheme.etalePullbackGroup h hF) ex).map (integralProj hψ hb V).op
          (inverseImageGroupMap hF w ((Scheme.Etale.pullback φ₁).obj V)
            (F.map (Scheme.etalePullbackMapIso hφ₁ V).hom.op g))) =
      inverseImageGroupMap (isSheaf_pushforwardGroup hF f) wY V g := by
  let U := (Scheme.Etale.map eY).obj V
  let F' := Scheme.etalePullbackGroup h hF
  let K := Scheme.etalePullbackGroup k (isSheaf_pushforwardGroup hF f)
  let η := Scheme.etaleUnitGroup h hF
  let W := (Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)
  let π : W ⟶ (Scheme.Etale.pullback (e'₁ ≫ k)).obj U :=
    MorphismProperty.Over.homMk (pullback.lift (pullback.fst V.hom bY) (pullback.snd V.hom bY ≫ aY) (by
      change pullback.fst V.hom bY ≫ V.hom ≫ eY = _
      rw [pullback.condition_assoc, wY, Category.assoc])) (pullback.lift_snd _ _ _)
  have hπ₁ : π.left ≫ pullback.fst U.hom (e'₁ ≫ k) = pullback.fst V.hom bY := pullback.lift_fst _ _ _
  have hπ₂ : π.left ≫ pullback.snd U.hom (e'₁ ≫ k) = pullback.snd V.hom bY ≫ aY := pullback.lift_snd _ _ _
  -- the right-hand side
  have hR : inverseImageGroupMap (isSheaf_pushforwardGroup hF f) wY V g =
      ι.app (op W) ((pushforwardGroup fx (restrictGroup F' ex)).map π.op (pushforwardUnitGroupMap hF ex wx U g)) := by
    rw [NatTrans.naturality_apply, hι]
    change K.map (inverseImageProj wY V).op _ = K.map ((Scheme.Etale.map e'₁).map π).op
      (K.map (restrictProj k e'₁ U).op _)
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback k).obj U ↦ K.map r.op _)
      (MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_))
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (π.left ≫ ·) (Scheme.IsInverseImageMap.restrictProj_left_fst k e'₁ U)).trans
        hπ₁)).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (π.left ≫ ·)
        (Scheme.IsInverseImageMap.restrictProj_left_snd k e'₁ U))).symm
      rw [reassoc_of% hπ₂]
  rw [hR]
  refine congrArg (ι.app (op W)) ?_
  let j := (Scheme.etalePullbackMapIso hφ₁ V).hom
  change F'.map ((Scheme.Etale.map ex).map (integralProj hψ hb V)).op (F'.map (inverseImageProj w _).op
      (η.app _ (F.map j.op g))) = F'.map ((Scheme.Etale.map ex).map ((Scheme.Etale.pullback fx).map π)).op
    (F'.map ((Scheme.Etale.map ex).map ((Scheme.Etale.baseChangeComparison wx).app U)).op
      (F'.map (restrictProj h ex ((Scheme.Etale.pullback f).obj U)).op (η.app _ g)))
  have h₁ : η.app (op ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback φ₁).obj V))) (F.map j.op g) =
      F'.map ((Scheme.Etale.pullback h).map j).op (η.app (op ((Scheme.Etale.pullback f).obj U)) g) :=
    NatTrans.naturality_apply η j.op g
  rw [h₁, grp_map_map₃ F']
  refine Eq.trans ?_ (grp_map_map₃ F' ((Scheme.Etale.map ex).map ((Scheme.Etale.pullback fx).map π))
    ((Scheme.Etale.map ex).map ((Scheme.Etale.baseChangeComparison wx).app U))
    (restrictProj h ex ((Scheme.Etale.pullback f).obj U))
    (η.app (op ((Scheme.Etale.pullback f).obj U)) g)).symm
  refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback h).obj ((Scheme.Etale.pullback f).obj U) ↦
    F'.map r.op (η.app _ g)) (etale_pullback_pullback_hom_ext ?_)
  have p₁ : ((Scheme.Etale.pullback h).map j).left ≫ pullback.fst ((Scheme.Etale.pullback f).obj U).hom h =
      pullback.fst ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback φ₁).obj V)).hom h ≫ j.left :=
    pullback.lift_fst _ _ _
  have p₂ : (inverseImageProj w ((Scheme.Etale.pullback φ₁).obj V)).left ≫
      pullback.fst ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback φ₁).obj V)).hom h =
        pullback.fst ((Scheme.Etale.pullback φ₁).obj V).hom b' := pullback.lift_fst _ _ _
  have p₃ : j.left ≫ pullback.fst U.hom f = pullback.fst V.hom φ₁ := Scheme.etalePullbackMapIso_hom_left_fst hφ₁ V
  have p₄ := integralProj_left_fst_fst hψ hb V
  have p₅ := Scheme.IsInverseImageMap.restrictProj_left_fst h ex ((Scheme.Etale.pullback f).obj U)
  have p₆ := Scheme.Etale.baseChangeComparisonHom_fst_fst' wx U
  have p₇ : ((Scheme.Etale.pullback fx).map π).left ≫
      pullback.fst ((Scheme.Etale.pullback (e'₁ ≫ k)).obj U).hom fx = pullback.fst W.hom fx ≫ π.left :=
    pullback.lift_fst _ _ _
  trans pullback.fst W.hom fx ≫ pullback.fst V.hom bY
  · rw [← p₄]
    change (((((integralProj hψ hb V).left ≫ (inverseImageProj w _).left) ≫
      ((Scheme.Etale.pullback h).map j).left) ≫ pullback.fst ((Scheme.Etale.pullback f).obj U).hom h) ≫
        pullback.fst U.hom f) = _
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% p₁, p₃, reassoc_of% p₂, Category.assoc]
  · change _ = ((((Scheme.Etale.pullback fx).map π).left ≫ Scheme.Etale.baseChangeComparisonHom wx U.hom ≫
      (restrictProj h ex ((Scheme.Etale.pullback f).obj U)).left) ≫
        pullback.fst ((Scheme.Etale.pullback f).obj U).hom h) ≫ pullback.fst U.hom f
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% p₅, p₆, reassoc_of% p₇, hπ₁]

end Compat

variable {S X Y Z : Scheme.{u}} {sZ : Z ⟶ S} {f : X ⟶ Y} {g : Y ⟶ Z} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

/-- XIII 1.9 in dimension `≤ 1`, surjectivity of `a₁`: let `f : X ⟶ Y` be integral. If `a₁` is surjective for
`(F, f ≫ g)`, then it is surjective for `(f_* F, g)`. -/
theorem isSurjectiveBaseChangeR1_pushforward_of_isIntegralHom [IsIntegralHom f]
    (H : IsSurjectiveBaseChangeR1 sZ (f ≫ g) hF) :
    IsSurjectiveBaseChangeR1 sZ g (isSheaf_pushforwardGroup hF f) := by
  intro S' Z' Y' t s' m k g' hZ hY Z'₁ Y'₁ e₁ _ e'₁ _ g'₁ hsq Q' z'
  have hX' := IsPullback.of_hasPullback f k
  let h : pullback f k ⟶ X := pullback.fst f k
  let f' : pullback f k ⟶ Y' := pullback.snd f k
  have hx := IsPullback.of_hasPullback f' e'₁
  let ex : pullback f' e'₁ ⟶ pullback f k := pullback.fst f' e'₁
  let fx : pullback f' e'₁ ⟶ Y'₁ := pullback.snd f' e'₁
  -- `Q'` is the direct image of a torsor `R'`
  have hsq' : IsPullback (ex ≫ h) fx f (e'₁ ≫ k) := hx.paste_horiz hX'
  have HP := isInverseImageMap_pushforwardUnitGroupMap hF ex hsq'.w
    (Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom hsq' _)
  have HQ := isInverseImageMap_restrictUnitGroupMap (h := k) (isSheaf_pushforwardGroup hF f) e'₁
  have hEx := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) ex
  obtain ⟨ι, hι, hια⟩ := IsInverseImageMap.exists_groupIso (isSheaf_pushforwardGroup hF f)
    (isSheaf_pushforwardGroup hEx fx)
    (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup k (isSheaf_pushforwardGroup hF f)) e'₁) HP HQ
  let Q'' := Q'.ofGroupHom ι
  obtain ⟨U, hU, hQ''⟩ := Scheme.exists_etale_trivialization Q''
  obtain ⟨R', hR', ⟨i⟩⟩ := Torsor.exists_pushforward_iso (Scheme.Etale.pullback fx)
    (Iso.refl (pushforwardGroup fx (restrictGroup (Scheme.etalePullbackGroup h hF) ex))) hEx Q'' hU
    (fun y ↦ (hQ'' y).some) (Scheme.coversTop_etalePullback hU fx)
  -- `R'` comes from a torsor `R`
  obtain ⟨Z₁, X₁, e, _, e', _, f₁, hsq₁, R, Z'₂, X'₂, a, _, b, hb, a', _, f'₂, hsq₂, b', hb', w, hz, ⟨Θ⟩⟩ :=
    H t s' m h (f' ≫ g') hZ (hX'.paste_vert hY) e₁ ex (fx ≫ g'₁) (hx.paste_vert hsq) R' z'
  obtain ⟨φ₁, hφ₁, rfl⟩ := exists_isPullback_factor hsq₁
  obtain ⟨ψ, hψ, rfl⟩ := exists_isPullback_factor hsq₂
  have hφi : IsIntegralHom φ₁ := MorphismProperty.of_isPullback hφ₁ inferInstance
  have hR := isLocallyTrivialAlong_of_isIntegralHom (f := φ₁) R
  let Q : Torsor (pullback g e).smallEtaleTopology (restrictGroup (pushforwardGroup f F) (pullback.fst g e)) :=
    R.pushforward (Scheme.Etale.pullback φ₁) (Scheme.pushforwardRestrictIso hφ₁ F) hR
  have hY₁ := IsPullback.of_hasPullback g e
  have hY₂ := IsPullback.of_hasPullback g'₁ a
  have hbY : (pullback.fst g'₁ a ≫ e'₁ ≫ k) ≫ g = (pullback.snd g'₁ a ≫ b) ≫ e := by
    rw [Category.assoc, Category.assoc, hY.w, Category.assoc, hb, reassoc_of% hsq.w, pullback.condition_assoc]
  let bY : pullback g'₁ a ⟶ pullback g e := pullback.lift _ _ hbY
  have hbY₁ : bY ≫ pullback.fst g e = pullback.fst g'₁ a ≫ e'₁ ≫ k := pullback.lift_fst _ _ _
  have hbY₂ : bY ≫ pullback.snd g e = pullback.snd g'₁ a ≫ b := pullback.lift_snd _ _ _
  have hbφ : b' ≫ φ₁ = ψ ≫ bY := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hbY₁, ← hφ₁.w, reassoc_of% w, hX'.w, ← reassoc_of% hψ.w]
      exact congrArg (a' ≫ ·) (hx.w_assoc k)
    · rw [Category.assoc, Category.assoc, hbY₂, hb', Category.assoc]
  refine ⟨Z₁, pullback g e, e, inferInstance, pullback.fst g e, inferInstance, pullback.snd g e, hY₁, Q,
    Z'₂, pullback g'₁ a, a, inferInstance, b, hb, pullback.fst g'₁ a, inferInstance, pullback.snd g'₁ a, hY₂, bY, hbY₂,
    hbY₁, hz, ⟨?_⟩⟩
  -- the maps
  refine
    { app := fun V r ↦ i.hom.hom.app (op ((Scheme.Etale.map (pullback.fst g'₁ a)).obj
        ((Scheme.Etale.pullback bY).obj V))) (R'.obj.map (integralProj hψ hbφ V).op
          (Θ.app ((Scheme.Etale.pullback φ₁).obj V) r))
      naturality := fun {V V'} ρ r ↦ ?_
      map_smul := fun V g r ↦ ?_ }
  · refine (NatTrans.naturality_apply i.hom.hom ((Scheme.Etale.map (pullback.fst g'₁ a)).map
      ((Scheme.Etale.pullback bY).map ρ)).op _).symm.trans ?_
    refine congrArg _ ?_
    refine (map_map_eq_of_comp_eq (A := R'.obj) (integralProj_naturality hψ hbφ ρ) _).trans ?_
    exact congrArg _ (Θ.naturality ((Scheme.Etale.pullback φ₁).map ρ) r)
  · let W := (Scheme.Etale.map (pullback.fst g'₁ a)).obj ((Scheme.Etale.pullback bY).obj V)
    let g₁ : (restrictGroup F e').obj (op ((Scheme.Etale.pullback φ₁).obj V)) :=
      F.map (Scheme.etalePullbackMapIso hφ₁ V).hom.op g
    let γ : (pushforwardGroup fx (restrictGroup (Scheme.etalePullbackGroup h hF) ex)).obj (op W) :=
      (restrictGroup (Scheme.etalePullbackGroup h hF) ex).map (integralProj hψ hbφ V).op
        (inverseImageGroupMap hF w ((Scheme.Etale.pullback φ₁).obj V) g₁)
    have h₁ : R'.obj.map (integralProj hψ hbφ V).op (Θ.app ((Scheme.Etale.pullback φ₁).obj V)
        (g₁ • (show R.obj.obj (op ((Scheme.Etale.pullback φ₁).obj V)) from r))) =
        R'.smul _ γ (R'.obj.map (integralProj hψ hbφ V).op (Θ.app ((Scheme.Etale.pullback φ₁).obj V) r)) := by
      rw [Θ.map_smul]
      exact R'.map_smul' (integralProj hψ hbφ V).op _ _
    refine (congrArg (i.hom.hom.app (op W)) h₁).trans ?_
    refine (i.hom.map_smul (op W) γ _).trans ?_
    exact congrArg (fun c ↦ Q'.smul (op W) c _) (integralProj_inverseImageGroupMap hF hsq'.w hφ₁ hψ hbφ w hbY₁ ι hια V g)

variable (hF) in
/-- XIII 1.9 for sheaves of groups in dimension `≤ 1`, one direction: for `f` integral, if `(F, f ≫ g)` is
cohomologically proper relative to `S` in dimension `≤ 1`, so is `(f_* F, g)`. (SGA states an equivalence.) -/
theorem IsCohomologicallyProperLEOneGroup.pushforward_of_isIntegralHom [IsIntegralHom f]
    (H : IsCohomologicallyProperLEOneGroup sZ (f ≫ g) hF) :
    IsCohomologicallyProperLEOneGroup sZ g (isSheaf_pushforwardGroup hF f) :=
  ⟨(isCohomologicallyProperLEZeroGroup_pushforward_iff_of_isIntegralHom hF).2 H.1,
    isSurjectiveBaseChangeR1_pushforward_of_isIntegralHom H.2⟩

end SGA.SGA1.ExposeXIII
