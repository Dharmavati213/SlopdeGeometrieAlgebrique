/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceExact
import SGA.SGA1.ExposeXIII.SheafFromBaseGeneral

/-!
# Flat morphisms with connected geometric fibres are `0`-acyclic

Let `f : X ⟶ S` be flat and quasi-compact, with connected geometric fibres. Then `G ⟶ f_* f^* G` is an isomorphism for every sheaf of sets `G` on `S`
(`isZeroAcyclic_of_connected_fibres`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantValue etalePullback etalePushforward etaleAgreementLocus etaleUnitApp)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- The inverse image of a sheaf on the base is constant on the geometric fibres. -/
lemma isFibrewiseConstant_etalePullback (G : Sheaf S.smallEtaleTopology (Type u)) : IsFibrewiseConstant f ((etalePullback f).obj G) := by
  intro K _ _ s
  obtain ⟨E, ⟨κ⟩⟩ := exists_constantValue_of_sepClosed ((etalePullback s).obj G) (pullback.snd f s)
  have k₁ := (Scheme.etalePullbackComp (pullback.fst f s) f).app G
  have k₂ := (Scheme.etalePullbackComp (pullback.snd f s) s).app G
  rw [pullback.condition] at k₁
  exact ⟨E, ⟨constantValueOfIso (k₂ ≪≫ k₁.symm) κ⟩⟩

/-- A sheaf on a scheme étale over `S`: two sections which agree on `X ×_S W` agree. -/
lemma etaleUnitApp_injective [Surjective f] (G : Sheaf S.smallEtaleTopology (Type u)) (W : S.Etale) : Function.Injective (etaleUnitApp f G W) := by
  intro x y hxy
  refine Scheme.eq_of_etaleAgreementLocus_eq_univ (F := G) fun w => ?_
  obtain ⟨p, hp⟩ := (inferInstance : Surjective f).surj (W.hom w)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := f) w p hp.symm
  have he (t : G.obj.obj (op W)) : (SectionMap.unitSheaf f G).app (W := W) (V := (Scheme.Etale.pullback f).obj W) (pullback.fst W.hom f) pullback.condition t =
      etaleUnitApp f G W t := SectionMap.ofFamily_app_fst (etaleUnitApp f G) (Scheme.isInverseImageMap_unit f G).naturality W t
  obtain ⟨W', b, w', hw', hb⟩ := (SectionMap.isInverseImage_unitSheaf f G).eq_local W x y ((Scheme.Etale.pullback f).obj W) (pullback.fst W.hom f)
    pullback.condition ((he x).trans (hxy.trans (he y).symm)) z
  exact ⟨W', b, w', hb, hw'.trans hz⟩

/-- A flat quasi-compact morphism with connected geometric fibres is `0`-acyclic (SGA 4 XV 1.3, for `n = 0`). -/
theorem isZeroAcyclic_of_connected_fibres [Flat f] [QuasiCompact f]
    (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s)) : IsZeroAcyclic f := by
  have hsurj := surjective_of_connected_fibres hconn
  intro G
  have hfw : IsFibrewiseConstant f ((etalePullback f).obj G) := isFibrewiseConstant_etalePullback G
  let φ := (Scheme.etaleAdjunction f).unit.app G
  have hinj : Sheaf.IsLocallyInjective φ :=
    Presheaf.isLocallyInjective_of_injective _ _ fun W => etaleUnitApp_injective G W.unop
  have hsur : Sheaf.IsLocallySurjective φ := by
    refine ⟨fun {W} z => ?_⟩
    rw [Scheme.mem_smallEtaleTopology_iff]
    intro w
    obtain ⟨p, hp⟩ := hsurj.surj (W.hom w)
    obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := f) w p hp.symm
    let XW := (Scheme.Etale.pullback f).obj W
    obtain ⟨V', a, W₁, k, hk, x, ⟨v', hv'⟩, hx⟩ := (SectionMap.isInverseImage_unitSheaf f G).exists_local XW z q
    -- the étale scheme `W ×_S W₁`, where both sections live
    let N : S.Etale := Scheme.Etale.mk (pullback.fst W.hom W₁.hom ≫ W.hom)
    let n₁ : N ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom W₁.hom) rfl
    let n₂ : N ⟶ W₁ := MorphismProperty.Over.homMk (pullback.snd W.hom W₁.hom) pullback.condition.symm
    have ha : a.left ≫ XW.hom = V'.hom := MorphismProperty.Over.w a
    have haf : (a.left ≫ pullback.fst W.hom f) ≫ W.hom = V'.hom ≫ f := by
      rw [← ha, Category.assoc, Category.assoc, pullback.condition]
      rfl
    let c : V'.left ⟶ N.left := pullback.lift (a.left ≫ pullback.fst W.hom f) k (by rw [haf, hk])
    have hc₁ : c ≫ n₁.left = a.left ≫ pullback.fst W.hom f := pullback.lift_fst _ _ _
    have hc₂ : c ≫ n₂.left = k := pullback.lift_snd _ _ _
    have hcN : c ≫ N.hom = V'.hom ≫ f := by
      change c ≫ pullback.fst W.hom W₁.hom ≫ W.hom = _
      rw [← Category.assoc]
      exact (congrArg (· ≫ W.hom) hc₁).trans haf
    let XN := (Scheme.Etale.pullback f).obj N
    let t : V' ⟶ XN := Scheme.Etale.toPullback c hcN
    let z₁ : ((etalePullback f).obj G).obj.obj (op XN) := ((etalePullback f).obj G).obj.map ((Scheme.Etale.pullback f).map n₁).op z
    let z₂ : ((etalePullback f).obj G).obj.obj (op XN) := etaleUnitApp f G N (G.obj.map n₂.op x)
    have hz₁ : ((etalePullback f).obj G).obj.map t.op z₁ = ((etalePullback f).obj G).obj.map a.op z := by
      have h1 : t ≫ (Scheme.Etale.pullback f).map n₁ = a := by
        refine Scheme.Etale.toPullback_hom_ext ?_
        have h2 : ((Scheme.Etale.pullback f).map n₁).left ≫ pullback.fst W.hom f = pullback.fst N.hom f ≫ n₁.left :=
          Scheme.Etale.pullback_map_left_fst f n₁
        have h3 : t.left ≫ pullback.fst N.hom f = c := Scheme.Etale.toPullback_left_fst c hcN
        have h4 : (t ≫ (Scheme.Etale.pullback f).map n₁).left = t.left ≫ ((Scheme.Etale.pullback f).map n₁).left := rfl
        rw [h4, Category.assoc, h2, reassoc_of% h3, hc₁]
      rw [← h1, op_comp, Functor.map_comp_apply]
    have hz₂ : ((etalePullback f).obj G).obj.map t.op z₂ = ((etalePullback f).obj G).obj.map a.op z := by
      rw [hx]
      have he : (SectionMap.unitSheaf f G).app (W := N) (V := XN) (pullback.fst N.hom f) pullback.condition (G.obj.map n₂.op x) = z₂ :=
        SectionMap.ofFamily_app_fst (etaleUnitApp f G) (Scheme.isInverseImageMap_unit f G).naturality N _
      rw [← he]
      exact ((SectionMap.unitSheaf f G).map_app _ _ t c hcN (Scheme.Etale.toPullback_left_fst c hcN) _).trans
        ((SectionMap.unitSheaf f G).app_map c hcN n₂ k hk hc₂ x)
    obtain ⟨W', b, w', hw', hb⟩ := eq_local_pushMap_of_fibres hconn hfw N z₁ z₂ V' c hcN (hz₁.trans hz₂.symm) v'
    refine ⟨W', b ≫ n₁, w', ⟨G.obj.map (b ≫ n₂).op x, ?_⟩, ?_⟩
    · have h1 : etaleUnitApp f G W' (G.obj.map (b ≫ n₂).op x) = ((etalePullback f).obj G).obj.map ((Scheme.Etale.pullback f).map b).op z₂ := by
        rw [op_comp, Functor.map_comp_apply]
        exact ((Scheme.isInverseImageMap_unit f G).naturality b (G.obj.map n₂.op x)).symm
      have h2 : ((etalePullback f).obj G).obj.map ((Scheme.Etale.pullback f).map (b ≫ n₁)).op z =
          ((etalePullback f).obj G).obj.map ((Scheme.Etale.pullback f).map b).op z₁ := by
        rw [Functor.map_comp, op_comp, Functor.map_comp_apply]
      exact h1.trans (hb.symm.trans h2.symm)
    · have h1 : (b ≫ n₁).left w' = n₁.left (b.left w') := Scheme.Hom.comp_apply b.left n₁.left w'
      rw [h1, hw']
      have h2 : n₁.left (c v') = (c ≫ n₁.left) v' := (Scheme.Hom.comp_apply _ _ _).symm
      rw [h2, hc₁]
      have h3 : (a.left ≫ pullback.fst W.hom f) v' = pullback.fst W.hom f (a.left v') := Scheme.Hom.comp_apply _ _ _
      exact h3.trans ((congrArg _ hv').trans hq)
  exact (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨hinj, hsur⟩

/-- A flat quasi-compact morphism which is geometrically connected is `0`-acyclic. -/
theorem isZeroAcyclic_of_geometricallyConnected [Flat f] [QuasiCompact f] [GeometricallyConnected f] : IsZeroAcyclic f :=
  isZeroAcyclic_of_connected_fibres fun K _ _ s =>
    GeometricallyConnected.geometrically_connectedSpace s _ _ (IsPullback.of_hasPullback f s)

end SGA.SGA1.ExposeXIII
