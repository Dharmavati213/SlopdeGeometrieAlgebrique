/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.GeneratedGroupEmbedding
import SGA.Foundations.Limits.EtaleNoetherianModel
import SGA.SGA1.ExposeXIII.ConstantGroupProper
import SGA.SGA1.ExposeXIII.TorsorReductionBaseChange

/-!
# SGA 1, Exposé XIII, 1.4 in dimension `≤ 1`: ind-finite sheaves of groups

* `isSurjectiveBaseChangeR1_of_embedding`: for `f` proper, `a₁` is surjective for a sheaf of groups that embeds in `p_* K`,
  with `p` integral and `K` a constant sheaf of finite groups.
* `exists_embedded_approximation`: on a quasi-compact and quasi-separated scheme, a section of an ind-finite sheaf of groups
  `F`, with a relation, comes from such a sheaf of groups `E` with a map `E ⟶ F`.
* `isCohomologicallyProperLEOneGroup_of_isProper`: XIII 1.4 in dimension `≤ 1`, for every proper morphism and every ind-finite
  sheaf of groups, over any base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantGroup IsInverseImageMap IsIndFiniteGroup etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- `E` embeds in the direct image, by an integral morphism, of a constant sheaf of finite groups. -/
def EmbedsInConstant {X : Scheme.{u}} (E : X.Etaleᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (_ : IsIntegralHom p) (K : Z.Etaleᵒᵖ ⥤ GrpCat.{u})
    (_ : Presieve.IsSheaf Z.smallEtaleTopology (K ⋙ forget GrpCat)) (C : Type u) (_ : Group C) (_ : Finite C)
    (φ : E ⟶ pushforwardGroup p K), Nonempty (ConstantGroup K C) ∧ ∀ W, Function.Injective (φ.app W)

/-- XIII 1.4, surjectivity of `a₁`, for a sheaf of groups that embeds in the direct image, by an integral morphism, of a
constant sheaf of finite groups. -/
theorem isSurjectiveBaseChangeR1_of_embedding {S X Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) [IsProper f]
    {E : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hE : Presieve.IsSheaf X.smallEtaleTopology (E ⋙ forget GrpCat))
    (h : EmbedsInConstant E) : IsSurjectiveBaseChangeR1 s f hE := by
  obtain ⟨Z, p, _, K, hK, C, _, _, φ, ⟨γ⟩, hφ⟩ := h
  have h₁ : IsSurjectiveBaseChangeR1 s (p ≫ f) hK :=
    isSurjectiveBaseChangeR1_of_constantGroup _ (finiteEtaleSpecializes_of_isIntegralHom_of_isProper p f) γ
  refine isSurjectiveBaseChangeR1_of_injective hE (φ := φ) hφ (isSurjectiveBaseChangeR1_pushforward_of_isIntegralHom h₁) ?_
  intro Y₁ X₁ e _ e' _ f₁ hsq Q A π _
  have : IsProper f₁ := MorphismProperty.of_isPullback hsq inferInstance
  exact isCohomologicallyProperLEZero_of_isProper' f₁ _ (e ≫ s)

section Pullback

variable {X X₀ : Scheme.{u}} (π : X ⟶ X₀) {E : X₀.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hE : Presieve.IsSheaf X₀.smallEtaleTopology (E ⋙ forget GrpCat))

lemma isInverseImageMap_unitGroup : IsInverseImageMap π (E ⋙ forget GrpCat)
    (Scheme.etalePullbackGroup π hE ⋙ forget GrpCat) fun W g ↦ ((Scheme.etaleUnitGroup π hE).app (op W)).hom g :=
  Scheme.isInverseImageMap_unit π (PresheafOfGroups.toSheaf E hE)

/-- The property of embedding in the direct image of a constant group is stable by inverse image. -/
theorem EmbedsInConstant.etalePullbackGroup (h : EmbedsInConstant E) :
    EmbedsInConstant (Scheme.etalePullbackGroup π hE) := by
  obtain ⟨Z₀, p₀, _, K₀, hK₀, C, _, hC, φ, ⟨γ⟩, hφ⟩ := h
  let Z := pullback p₀ π
  let p : Z ⟶ X := pullback.snd p₀ π
  let h₀ : Z ⟶ Z₀ := pullback.fst p₀ π
  have hp : IsPullback (𝟙 Z ≫ h₀) p p₀ π := by
    rw [Category.id_comp]
    exact IsPullback.of_hasPullback p₀ π
  let K := restrictGroup (Scheme.etalePullbackGroup h₀ hK₀) (𝟙 Z)
  have hK : Presieve.IsSheaf Z.smallEtaleTopology (K ⋙ forget GrpCat) :=
    isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h₀ hK₀) (𝟙 Z)
  have HK := isInverseImageMap_pushforwardUnitGroupMap hK₀ (𝟙 Z) hp.w
    (Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom hp _)
  obtain ⟨ψ, hψ⟩ := IsInverseImageMap.exists_groupHom (B' := pushforwardGroup p K) hE
    (Scheme.isSheaf_etalePullbackGroup π hE) (isSheaf_pushforwardGroup hK p) (isInverseImageMap_unitGroup π hE)
    (fun W ↦ (pushforwardUnitGroupMap hK₀ (𝟙 Z) hp.w W).comp (φ.app (op W)).hom) fun W W' q x ↦ by
      refine (HK.naturality q (φ.app (op W) x)).trans ?_
      exact congrArg _ (NatTrans.naturality_apply φ q.op x).symm
  exact ⟨Z, p, inferInstance, K, hK, C, inferInstance, hC, ψ,
    ⟨γ.inverseImage (isInverseImageMap_restrictUnitGroupMap (h := h₀) hK₀ (𝟙 Z))⟩,
    IsInverseImageMap.groupHom_injective (Scheme.isSheaf_etalePullbackGroup π hE) (isInverseImageMap_unitGroup π hE) HK hφ hψ⟩

end Pullback

/-- A section of an ind-finite sheaf of groups `F` on a quasi-compact and quasi-separated scheme, with a relation, comes from a
sheaf of groups `E ⟶ F` which embeds in the direct image of a constant sheaf of finite groups. -/
theorem exists_embedded_approximation {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
    (hfin : IsIndFiniteGroup F) (U N : X.Etale) (hU : IsAffine U.left) (hN : IsAffine N.left) (a b c : N ⟶ U)
    (σ : F.obj (op U)) (hσ : F.map a.op σ * F.map b.op σ = F.map c.op σ) :
    ∃ (E : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (_ : Presieve.IsSheaf X.smallEtaleTopology (E ⋙ forget GrpCat))
      (φ : E ⟶ F) (t : E.obj (op U)), φ.app (op U) t = σ ∧ E.map a.op t * E.map b.op t = E.map c.op t ∧
        EmbedsInConstant E := by
  obtain ⟨X₀, _, π, _, U₀, N₀, hU₀, a₀, b₀, c₀, u, v, ha, hb, hc⟩ := Scheme.exists_etaleNoetherianModel U N
    inferInstance inferInstance inferInstance inferInstance a b c
  let G₀ := pushforwardGroup π F
  have hG₀ : Presieve.IsSheaf X₀.smallEtaleTopology (G₀ ⋙ forget GrpCat) := isSheaf_pushforwardGroup hF π
  let σ₀ : G₀.obj (op U₀) := F.map u.inv.op σ
  let E₀ := Scheme.generatedGroup σ₀
  have hE₀ : Presieve.IsSheaf X₀.smallEtaleTopology (E₀ ⋙ forget GrpCat) := Scheme.isSheaf_generatedGroup σ₀ hG₀
  have hemb : EmbedsInConstant E₀ := by
    obtain ⟨Z, p, hp, K, hK, C, hC, hCf, φ, hγ, hφ⟩ :=
      Scheme.exists_injective_generatedGroup hG₀ σ₀ (hfin.pushforward hF π) hU₀
    exact ⟨Z, p, hp, K, hK, C, hC, hCf, φ, hγ, hφ⟩
  -- the relation
  have hmap {x : N ⟶ U} {x₀ : N₀ ⟶ U₀} (h : x ≫ u.hom = v.hom ≫ (Scheme.Etale.pullback π).map x₀) :
      G₀.map x₀.op σ₀ = F.map v.inv.op (F.map x.op σ) := by
    have h₁ : (Scheme.Etale.pullback π).map x₀ ≫ u.inv = v.inv ≫ x := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    change F.map ((Scheme.Etale.pullback π).map x₀).op (F.map u.inv.op σ) = _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h₁]
  let g₀ : E₀.obj (op U₀) := Scheme.generator σ₀
  have hrel : E₀.map a₀.op g₀ * E₀.map b₀.op g₀ = E₀.map c₀.op g₀ := by
    apply Scheme.generatedGroupι_app_injective σ₀
    have h₁ {x₀ : N₀ ⟶ U₀} : (Scheme.generatedGroupι σ₀).app (op N₀) (E₀.map x₀.op g₀) = G₀.map x₀.op σ₀ := rfl
    rw [map_mul, h₁, h₁, h₁, hmap ha, hmap hb, hmap hc, ← map_mul, hσ]
  -- the inverse image
  let E := Scheme.etalePullbackGroup π hE₀
  have hE := Scheme.isSheaf_etalePullbackGroup π hE₀
  have HE := isInverseImageMap_unitGroup π hE₀
  let η (W : X₀.Etale) : E₀.obj (op W) →* E.obj (op ((Scheme.Etale.pullback π).obj W)) :=
    ((Scheme.etaleUnitGroup π hE₀).app (op W)).hom
  obtain ⟨φ, hφ⟩ := IsInverseImageMap.exists_groupHom hE₀ hE hF HE
    (fun W ↦ ((Scheme.generatedGroupι σ₀).app (op W)).hom) fun W W' q x ↦ rfl
  have hφg : φ.app _ (η U₀ g₀) = σ₀ := hφ U₀ g₀
  refine ⟨E, hE, φ, E.map u.hom.op (η U₀ g₀), ?_, ?_, hemb.etalePullbackGroup π hE₀⟩
  · rw [NatTrans.naturality_apply φ, hφg]
    change F.map u.hom.op (F.map u.inv.op σ) = σ
    rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id]
    simp
  · have h₁ {x : N ⟶ U} {x₀ : N₀ ⟶ U₀} (h : x ≫ u.hom = v.hom ≫ (Scheme.Etale.pullback π).map x₀) :
        E.map x.op (E.map u.hom.op (η U₀ g₀)) = E.map v.hom.op (η N₀ (E₀.map x₀.op g₀)) := by
      have h₂ : E.map ((Scheme.Etale.pullback π).map x₀).op (η U₀ g₀) = η N₀ (E₀.map x₀.op g₀) := HE.naturality x₀ g₀
      rw [← h₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
    rw [h₁ ha, h₁ hb, h₁ hc, ← map_mul, ← map_mul, hrel]

lemma _root_.AlgebraicGeometry.Scheme.IsIndFiniteGroup.restrict {X X₁ : Scheme.{u}} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (h : IsIndFiniteGroup F) (e : X₁ ⟶ X) [Etale e] : IsIndFiniteGroup (restrictGroup F e) := by
  intro U s hs x
  obtain ⟨V, a, ⟨v, hv⟩, hV⟩ := h ((Scheme.Etale.map e).obj U) s hs x
  have hU : Etale U.hom := U.prop
  let V' : X₁.Etale := Scheme.Etale.mk (a.left ≫ U.hom)
  let j : (Scheme.Etale.map e).obj V' ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) (by
    refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
    exact (Category.assoc _ _ _).symm)
  let b : V' ⟶ U := MorphismProperty.Over.homMk a.left rfl
  have hj : (Scheme.Etale.map e).map b = j ≫ a := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
  refine ⟨V', b, ⟨v, hv⟩, ?_⟩
  have h₁ : (restrictGroup F e).map b.op '' s = (F.map j.op).hom '' (F.map a.op '' s) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun x _ ↦ ?_
    change F.map ((Scheme.Etale.map e).map b).op x = F.map j.op (F.map a.op x)
    rw [hj, op_comp, Functor.map_comp_apply]
  rw [h₁]
  have h₂ : Subgroup.closure ((F.map j.op).hom '' (F.map a.op '' s)) =
      (Subgroup.closure (F.map a.op '' s)).map (F.map j.op).hom := (MonoidHom.map_closure _ _).symm
  rw [h₂]
  exact Finite.of_surjective (fun c : Subgroup.closure (F.map a.op '' s) ↦
    (⟨F.map j.op c.1, Subgroup.mem_map_of_mem _ c.2⟩ : (Subgroup.closure (F.map a.op '' s)).map (F.map j.op).hom))
    fun ⟨_, c, hc, rfl⟩ ↦ ⟨⟨c, hc⟩, rfl⟩

variable {S X Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) [IsProper f] {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsIndFiniteGroup F)

include hfin

/-- XIII 1.4 in dimension `≤ 1`, surjectivity of `a₁`, for an ind-finite sheaf of groups. -/
theorem isSurjectiveBaseChangeR1_of_isProper : IsSurjectiveBaseChangeR1 s f hF := by
  refine isSurjectiveBaseChangeR1_of_forall_exists fun V XV j _ _ j' _ fV hsq U N hU hN a b c σ hσ ↦ ?_
  have hfV : IsProper fV := MorphismProperty.of_isPullback hsq inferInstance
  have hXc : CompactSpace XV := QuasiCompact.compactSpace_of_compactSpace fV
  have hXs : QuasiSeparatedSpace XV := quasiSeparatedSpace_of_quasiSeparated fV
  obtain ⟨E, hE, φ, t, ht, htr, hemb⟩ := exists_embedded_approximation (isSheaf_restrictGroup hF j') (hfin.restrict j')
    U N hU hN a b c σ hσ
  exact ⟨E, hE, φ, t, ht, htr, isSurjectiveBaseChangeR1_of_embedding (j ≫ s) fV hE hemb⟩

/-- XIII 1.4 in dimension `≤ 1` for a proper morphism and an ind-finite sheaf of groups, relative to any `S`. There is no
hypothesis on the base. (SGA also has a statement for ind-finite stacks, which is not formalized. Ind-finite means here that
finitely many sections generate locally a finite group. This is the same as: finitely many elements of a stalk generate a
finite group, `Scheme.isIndFiniteGroup_iff_stalks` in `SGA.Foundations.Etale.IndFiniteGroupStalks`.) -/
theorem isCohomologicallyProperLEOneGroup_of_isProper : IsCohomologicallyProperLEOneGroup s f hF :=
  ⟨isCohomologicallyProperLEZeroGroup_of_isProper s f hF, isSurjectiveBaseChangeR1_of_isProper s f hF hfin⟩

end SGA.SGA1.ExposeXIII
