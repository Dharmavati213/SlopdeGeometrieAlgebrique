/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorExtensionAlong
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneIntegral

/-!
# SGA 1, Exposé XIII, 1.9 for sheaves of groups in dimension `≤ 1`

* `isCohomologicallyProperLEOneGroup_pushforward_iff_of_isIntegralHom`: for `f` integral, `(f_* F, g)` is cohomologically proper
  in dimension `≤ 1` if and only if `(F, f ≫ g)` is.

One direction is in `SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneIntegral`. For the other one, a torsor `P'` on `X'` is
the same as its direct image on `Y'`, because `f` is integral. The direct image comes from a torsor on `Y` by hypothesis, and
this torsor is the direct image of a torsor on `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etaleUnitApp IsInverseImageMap isInverseImageMap_unit map_map_eq_of_comp_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Inverse

variable {X₁ Y₁ X'₁ Y'₁ X'₂ Y'₂ : Scheme.{u}} {fx : X'₁ ⟶ Y'₁} {φ₁ : X₁ ⟶ Y₁}
  {a' : X'₂ ⟶ X'₁} [Etale a'] {aY : Y'₂ ⟶ Y'₁} [Etale aY] {ψ : X'₂ ⟶ Y'₂} (hψ : IsPullback a' ψ fx aY)
  {b' : X'₂ ⟶ X₁} {bY : Y'₂ ⟶ Y₁} (hb : b' ≫ φ₁ = ψ ≫ bY)

lemma baseChangeComparison_comp_symm (V : Y₁.Etale) :
    (Scheme.Etale.baseChangeComparison hb.symm).app V ≫ (Scheme.Etale.baseChangeComparison hb).app V = 𝟙 _ := by
  refine etale_pullback_pullback_hom_ext ?_
  have h₁ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hb V
  have h₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hb.symm V
  change ((Scheme.Etale.baseChangeComparisonHom hb.symm V.hom ≫ Scheme.Etale.baseChangeComparisonHom hb V.hom) ≫
    pullback.fst ((Scheme.Etale.pullback φ₁).obj V).hom b') ≫ pullback.fst V.hom φ₁ =
      (𝟙 _ ≫ pullback.fst ((Scheme.Etale.pullback φ₁).obj V).hom b') ≫ pullback.fst V.hom φ₁
  rw [Category.assoc, Category.assoc, h₁, h₂, Category.id_comp]

/-- The inverse of `integralProj`. -/
noncomputable def integralInv (V : Y₁.Etale) :
    (Scheme.Etale.map a').obj ((Scheme.Etale.pullback b').obj ((Scheme.Etale.pullback φ₁).obj V)) ⟶
      (Scheme.Etale.pullback fx).obj ((Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)) :=
  (Scheme.Etale.map a').map ((Scheme.Etale.baseChangeComparison hb.symm).app V) ≫
    (Scheme.etalePullbackMapIso hψ ((Scheme.Etale.pullback bY).obj V)).hom

lemma integralInv_proj (V : Y₁.Etale) : integralInv hψ hb V ≫ integralProj hψ hb V = 𝟙 _ := by
  rw [integralInv, integralProj, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
    baseChangeComparison_comp_symm]
  exact (Scheme.Etale.map a').map_id _

lemma integralInv_naturality {V V' : Y₁.Etale} (ρ : V' ⟶ V) :
    (Scheme.Etale.map a').map ((Scheme.Etale.pullback b').map ((Scheme.Etale.pullback φ₁).map ρ)) ≫ integralInv hψ hb V =
      integralInv hψ hb V' ≫
        (Scheme.Etale.pullback fx).map ((Scheme.Etale.map aY).map ((Scheme.Etale.pullback bY).map ρ)) := by
  have h₁ := Scheme.etalePullbackMapIso_naturality hψ ((Scheme.Etale.pullback bY).map ρ)
  have h₂ := (Scheme.Etale.baseChangeComparison hb.symm).naturality ρ
  rw [integralInv, integralInv, Category.assoc, h₁, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun r ↦ (Scheme.Etale.map a').map r ≫ _) h₂

end Inverse

variable {S X Y Z : Scheme.{u}} {sZ : Z ⟶ S} {f : X ⟶ Y} {g : Y ⟶ Z} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

set_option maxHeartbeats 800000 in
-- Many identifications of inverse images of groups.
/-- XIII 1.9 in dimension `≤ 1`, surjectivity of `a₁`: let `f : X ⟶ Y` be integral. If `a₁` is surjective for
`(f_* F, g)`, then it is surjective for `(F, f ≫ g)`. -/
theorem isSurjectiveBaseChangeR1_of_pushforward_of_isIntegralHom [IsIntegralHom f]
    (H : IsSurjectiveBaseChangeR1 sZ g (isSheaf_pushforwardGroup hF f)) :
    IsSurjectiveBaseChangeR1 sZ (f ≫ g) hF := by
  intro S' Z' X' t s' m h fg' hZ hX Z'₁ X'₁ e₁ _ ex _ fx' hsq P' z'
  obtain ⟨f', hX', rfl⟩ := exists_isPullback_factor hX
  obtain ⟨fx, hx, rfl⟩ := exists_isPullback_factor hsq
  let k : pullback g m ⟶ Y := pullback.fst g m
  let g' : pullback g m ⟶ Z' := pullback.snd g m
  let e'₁ : pullback g' e₁ ⟶ pullback g m := pullback.fst g' e₁
  let g'₁ : pullback g' e₁ ⟶ Z'₁ := pullback.snd g' e₁
  have hY : IsPullback k g' g m := IsPullback.of_hasPullback g m
  have hY₁ : IsPullback e'₁ g'₁ g' e₁ := IsPullback.of_hasPullback g' e₁
  have hfx : IsIntegralHom fx := MorphismProperty.of_isPullback (hx.paste_horiz hX') inferInstance
  -- the direct image of `P'` on `Y'₁`
  have hsq' : IsPullback (ex ≫ h) fx f (e'₁ ≫ k) := hx.paste_horiz hX'
  have HP := isInverseImageMap_pushforwardUnitGroupMap hF ex hsq'.w
    (Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom hsq' _)
  have HQ := isInverseImageMap_restrictUnitGroupMap (h := k) (isSheaf_pushforwardGroup hF f) e'₁
  have hEx := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) ex
  obtain ⟨ι, hι, hια⟩ := IsInverseImageMap.exists_groupIso (isSheaf_pushforwardGroup hF f)
    (isSheaf_pushforwardGroup hEx fx)
    (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup k (isSheaf_pushforwardGroup hF f)) e'₁) HP HQ
  have hP' := isLocallyTrivialAlong_of_isIntegralHom (f := fx) P'
  let Q'' := P'.pushforward (Scheme.Etale.pullback fx)
    (Iso.refl (pushforwardGroup fx (restrictGroup (Scheme.etalePullbackGroup h hF) ex))) hP'
  let Q' := Q''.ofGroupHom (inv ι)
  -- it comes from a torsor on `Y₁`
  obtain ⟨Z₁, Y₁, e, _, eY, _, g₁, hsqY, Q, Z'₂, Y'₂, a, _, b, hb, aY, _, g'₂, hsq₂, bY, hbY, wY, hz, ⟨Θ⟩⟩ :=
    H t s' m k g' hZ hY e₁ e'₁ g'₁ hY₁ Q' z'
  -- which is the direct image of a torsor on `X₁`
  let e' : pullback f eY ⟶ X := pullback.fst f eY
  let φ₁ : pullback f eY ⟶ Y₁ := pullback.snd f eY
  have hφ₁ : IsPullback e' φ₁ f eY := IsPullback.of_hasPullback f eY
  obtain ⟨U, hU, hQ⟩ := Scheme.exists_etale_trivialization Q
  have hF₁ : Presieve.IsSheaf (pullback f eY).smallEtaleTopology (restrictGroup F e' ⋙ forget GrpCat) :=
    isSheaf_restrictGroup hF e'
  obtain ⟨R, hR, ⟨i⟩⟩ := Torsor.exists_pushforward_iso (Scheme.Etale.pullback φ₁) (Scheme.pushforwardRestrictIso hφ₁ F)
    hF₁ Q hU (fun y ↦ (hQ y).some) (Scheme.coversTop_etalePullback hU φ₁)
  let a' : pullback fx aY ⟶ X'₁ := pullback.fst fx aY
  let ψ : pullback fx aY ⟶ Y'₂ := pullback.snd fx aY
  have hψ : IsPullback a' ψ fx aY := IsPullback.of_hasPullback fx aY
  have hlift : (a' ≫ ex ≫ h) ≫ f = (ψ ≫ bY) ≫ eY := by
    rw [Category.assoc, Category.assoc, Category.assoc, wY, ← reassoc_of% hψ.w]
    exact congrArg (a' ≫ ·) ((Category.assoc _ _ _).symm.trans hsq'.w)
  let b' : pullback fx aY ⟶ pullback f eY := pullback.lift (a' ≫ ex ≫ h) (ψ ≫ bY) hlift
  have w : b' ≫ e' = a' ≫ ex ≫ h := pullback.lift_fst _ _ _
  have hbφ : b' ≫ φ₁ = ψ ≫ bY := pullback.lift_snd _ _ _
  refine ⟨Z₁, pullback f eY, e, inferInstance, e', inferInstance, φ₁ ≫ g₁, hφ₁.paste_vert hsqY, R, Z'₂, pullback fx aY, a,
    inferInstance, b, hb, a', inferInstance, ψ ≫ g'₂, hψ.paste_vert hsq₂, b', ?_, w, hz, ?_⟩
  · rw [reassoc_of% hbφ, hbY, Category.assoc]
  -- the maps
  let A : (pullback f eY).Etaleᵒᵖ ⥤ Type u := (Scheme.Etale.pullback b').op ⋙ (Scheme.Etale.map a').op ⋙ P'.obj
  have hA : Presieve.IsSheaf (pullback f eY).smallEtaleTopology A :=
    (Scheme.Etale.pullback b').op_comp_isSheaf_of_isSheaf_type _ (Scheme.etaleRestrictTorsor a' P').isSheaf
  let N (W : (pullback f eY).Etale) : X'₁.Etale := (Scheme.Etale.map a').obj ((Scheme.Etale.pullback b').obj W)
  let act (W : (pullback f eY).Etale) (c : (restrictGroup F e').obj (op W)) (x : A.obj (op W)) : A.obj (op W) :=
    (inverseImageGroupMap hF w W c • (show P'.obj.obj (op (N W)) from x) : P'.obj.obj (op (N W)))
  let θ (V : Y₁.Etale) (r : R.obj.obj (op ((Scheme.Etale.pullback φ₁).obj V))) :
      A.obj (op ((Scheme.Etale.pullback φ₁).obj V)) :=
    P'.obj.map (integralInv hψ hbφ V).op (Θ.app V (i.hom.hom.app (op V) r))
  have hθ {V V' : Y₁.Etale} (ρ : V' ⟶ V) (r : R.obj.obj (op ((Scheme.Etale.pullback φ₁).obj V))) :
      A.map ((Scheme.Etale.pullback φ₁).map ρ).op (θ V r) = θ V' (R.obj.map ((Scheme.Etale.pullback φ₁).map ρ).op r) := by
    refine (map_map_eq_of_comp_eq (A := P'.obj) (integralInv_naturality hψ hbφ ρ) _).trans ?_
    refine congrArg (P'.obj.map (integralInv hψ hbφ V').op) ?_
    refine (Θ.naturality ρ (i.hom.hom.app (op V) r)).trans ?_
    exact congrArg (Θ.app V') (NatTrans.naturality_apply i.hom.hom ρ.op r).symm
  have hθs (V : Y₁.Etale) (c : (restrictGroup F e').obj (op ((Scheme.Etale.pullback φ₁).obj V)))
      (r : R.obj.obj (op ((Scheme.Etale.pullback φ₁).obj V))) : θ V (c • r) = act _ c (θ V r) := by
    let j := Scheme.etalePullbackMapIso hφ₁ V
    let c₁ : (pushforwardGroup f F).obj (op ((Scheme.Etale.map eY).obj V)) := F.map j.inv.op c
    have hc₁ : F.map j.hom.op c₁ = c := by
      change F.map j.hom.op (F.map j.inv.op c) = c
      rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
      rfl
    have h₁ : i.hom.hom.app (op V) (c • r) = Q.smul (op V) c₁ (i.hom.hom.app (op V) r) := by
      have h₂ := i.hom.map_smul (op V) c₁ r
      refine Eq.trans ?_ h₂
      refine congrArg (i.hom.hom.app (op V)) ?_
      change R.smul _ c r = R.smul _ (F.map j.hom.op c₁) r
      rw [hc₁]
    let W := (Scheme.Etale.map aY).obj ((Scheme.Etale.pullback bY).obj V)
    let γ : (pushforwardGroup fx (restrictGroup (Scheme.etalePullbackGroup h hF) ex)).obj (op W) :=
      (restrictGroup (Scheme.etalePullbackGroup h hF) ex).map (integralProj hψ hbφ V).op
        (inverseImageGroupMap hF w ((Scheme.Etale.pullback φ₁).obj V) c)
    have hγ : (inv ι).app (op W) (inverseImageGroupMap (isSheaf_pushforwardGroup hF f) wY V c₁) = γ := by
      have h₂ := integralProj_inverseImageGroupMap hF hsq'.w hφ₁ hψ hbφ w wY ι hια V c₁
      rw [← h₂]
      have h₃ : F.map (Scheme.etalePullbackMapIso hφ₁ V).hom.op c₁ = c := hc₁
      rw [h₃]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id ι) (op W)) γ
    have h₄ : Θ.app V (i.hom.hom.app (op V) (c • r)) = P'.smul _ γ (Θ.app V (i.hom.hom.app (op V) r)) := by
      rw [h₁]
      refine (Θ.map_smul V c₁ (i.hom.hom.app (op V) r)).trans ?_
      exact congrArg (fun d ↦ P'.smul _ d (Θ.app V (i.hom.hom.app (op V) r))) hγ
    refine (congrArg (P'.obj.map (integralInv hψ hbφ V).op) h₄).trans ?_
    refine (P'.map_smul' (integralInv hψ hbφ V).op γ _).trans ?_
    refine congrArg (fun d : (restrictGroup (Scheme.etalePullbackGroup h hF) ex).obj (op (N _)) ↦ P'.smul _ d (θ V r)) ?_
    change (restrictGroup (Scheme.etalePullbackGroup h hF) ex).map (integralInv hψ hbφ V).op
      ((restrictGroup (Scheme.etalePullbackGroup h hF) ex).map (integralProj hψ hbφ V).op _) = _
    rw [← Functor.map_comp_apply, ← op_comp, integralInv_proj, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hloc (W : (pullback f eY).Etale) : ∃ S ∈ (pullback f eY).smallEtaleTopology W, ∀ ⦃T : (pullback f eY).Etale⦄
      (v : T ⟶ W), S v → ∃ V : Y₁.Etale, Nonempty (T ⟶ (Scheme.Etale.pullback φ₁).obj V) ∧
        Nonempty (R.obj.obj (op ((Scheme.Etale.pullback φ₁).obj V))) := by
    refine ⟨_, Scheme.coversTop_etalePullback hU φ₁ W, fun T v ⟨y, ⟨q⟩⟩ ↦ ⟨U y, ⟨q⟩, ?_⟩⟩
    obtain ⟨x⟩ := hQ y
    exact ⟨i.inv.hom.app (op (U y)) x⟩
  obtain ⟨Φ, -, hΦ⟩ := Torsor.exists_equivariant_extension_along (Scheme.Etale.pullback φ₁) R hA act (fun W c d x ↦ by
      refine (congrArg (· • (show P'.obj.obj (op (N W)) from x)) (map_mul (inverseImageGroupMap hF w W) c d)).trans ?_
      exact SemigroupAction.mul_smul _ _ _) (fun {W W'} ρ c x ↦ by
      refine (P'.map_smul' _ _ _).trans ?_
      exact congrArg (· • P'.obj.map _ (show P'.obj.obj (op (N W)) from x)) (map_inverseImageGroupMap hF w ρ c)) θ hθ hθs
    (fun {W V₁ V₂} v₁ v₂ ↦ ⟨_, Scheme.Etale.fibreFst V₁ V₂, Scheme.Etale.fibreSnd V₁ V₂, Scheme.Etale.liftFibreProd v₁ v₂,
      Scheme.Etale.liftFibreProd_fst _ _, Scheme.Etale.liftFibreProd_snd _ _⟩) hloc
  exact ⟨{ app := fun W x ↦ Φ.app (op W) x
           naturality := fun {W W'} ρ x ↦ (NatTrans.naturality_apply Φ ρ.op x).symm
           map_smul := fun W c x ↦ hΦ W c x }⟩

variable (hF) in
/-- XIII 1.9 for sheaves of groups in dimension `≤ 1`: for `f` integral, `(f_* F, g)` is cohomologically proper relative to `S`
in dimension `≤ 1` if and only if `(F, f ≫ g)` is. -/
theorem isCohomologicallyProperLEOneGroup_pushforward_iff_of_isIntegralHom [IsIntegralHom f] :
    IsCohomologicallyProperLEOneGroup sZ g (isSheaf_pushforwardGroup hF f) ↔
      IsCohomologicallyProperLEOneGroup sZ (f ≫ g) hF :=
  ⟨fun H ↦ ⟨(isCohomologicallyProperLEZeroGroup_pushforward_iff_of_isIntegralHom hF).1 H.1,
    isSurjectiveBaseChangeR1_of_pushforward_of_isIntegralHom H.2⟩,
    IsCohomologicallyProperLEOneGroup.pushforward_of_isIntegralHom hF⟩

end SGA.SGA1.ExposeXIII
