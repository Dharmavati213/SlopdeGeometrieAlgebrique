/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieBracket
import SGA.Foundations.GroupScheme.LieConstructions

/-!
# SGA 3, Exposé II, 5.3.1: subgroup functors of good group functors

Let `K` be a subgroup functor of a group functor `G` satisfying (E).

* `conditionE_subgroupFunctor`: `K` satisfies (E) (an instance). The lift is explicit, through the
  retractions `I(M × N) → I(M)`, `I(N)` (`mapLin` of `inl`, `inr`).
* `isDualSplit_lieModule_subgroupFunctor`: if `𝓛ie(G)` is good and `K` is saturated (`t z` in
  `Lie(K)` implies `z` in `Lie(K)`), then `𝓛ie(K)` is good; so `K` is a good group functor, and very
  good if `G` is (`VeryGoodGroup.of_injective`).

SGA leaves the proof of 5.3.1 to the reader; these are the two steps of that proof which do not
depend on the subgroup. The centralizer case is in `LieStabilizersSheaf`.
-/

universe s w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] (K : SubgroupFunctor G)

section

variable {T : C} {M N : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
  [Module (O.obj (op T)) N]

omit [ConditionE O (G ⋙ forget GrpCat)] in
lemma mapLin_fst_inl : mapLin O (LinearMap.fst (O.obj (op T)) M N) ≫
    mapLin O (LinearMap.inl (O.obj (op T)) M N) = 𝟙 _ := by
  rw [← mapLin_comp, LinearMap.fst_comp_inl, mapLin_id]

omit [ConditionE O (G ⋙ forget GrpCat)] in
lemma mapLin_snd_inr : mapLin O (LinearMap.snd (O.obj (op T)) M N) ≫
    mapLin O (LinearMap.inr (O.obj (op T)) M N) = 𝟙 _ := by
  rw [← mapLin_comp, LinearMap.snd_comp_inr, mapLin_id]

omit [ConditionE O (G ⋙ forget GrpCat)] in
lemma mapLin_fst_inr : mapLin O (LinearMap.fst (O.obj (op T)) M N) ≫
    mapLin O (LinearMap.inr (O.obj (op T)) M N) = ρ O T M ≫ zero O T N := by
  rw [← mapLin_comp, LinearMap.fst_comp_inr, mapLin_zero]

omit [ConditionE O (G ⋙ forget GrpCat)] in
lemma mapLin_snd_inl : mapLin O (LinearMap.snd (O.obj (op T)) M N) ≫
    mapLin O (LinearMap.inl (O.obj (op T)) M N) = ρ O T N ≫ zero O T M := by
  rw [← mapLin_comp, LinearMap.snd_comp_inl, mapLin_zero]

end

/-- Every subgroup functor of a group functor satisfying (E) satisfies (E) (used in II 5.3.1). The
lift of `(a, b)` is `inl^* a · (ρ^* c)⁻¹ · inr^* b`, with `c` their common image over `T`, so only
the uniqueness half of (E) for `G` is used. -/
instance conditionE_subgroupFunctor : ConditionE O (K.toPresheaf ⋙ forget GrpCat) where
  ext h₁ h₂ := Subtype.ext (ConditionE.ext (O := O) (X := G ⋙ forget GrpCat)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    let a' : K.obj (op (I O T M)) := a
    let b' : K.obj (op (I O T N)) := b
    have hc : gres G (zero O T M) a'.1 = gres G (zero O T N) b'.1 := congrArg Subtype.val h
    let c := gres G (zero O T M) a'.1
    let x : G.obj (op (I O T (M × N))) :=
      gres G (mapLin O (LinearMap.inl (O.obj (op T)) M N)) a'.1 *
        (gres G (ρ O T (M × N)) c)⁻¹ * gres G (mapLin O (LinearMap.inr (O.obj (op T)) M N)) b'.1
    have hx : x ∈ K.obj (op (I O T (M × N))) :=
      mul_mem (mul_mem (K.map_mem _ a'.2) (inv_mem (K.map_mem _ (K.map_mem _ a'.2))))
        (K.map_mem _ b'.2)
    refine ⟨(⟨x, hx⟩ : K.obj (op (I O T (M × N)))), Subtype.ext ?_, Subtype.ext ?_⟩
    · change gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N)) x = a'.1
      have e₁ : gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N))
          (gres G (mapLin O (LinearMap.inl (O.obj (op T)) M N)) a'.1) = a'.1 := by
        rw [← gres_comp, mapLin_fst_inl, gres_id]
      have e₂ : gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N))
          (gres G (ρ O T (M × N)) c) = gres G (ρ O T M) c := by
        rw [← gres_comp, mapLin_ρ]
      have e₃ : gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N))
          (gres G (mapLin O (LinearMap.inr (O.obj (op T)) M N)) b'.1) = gres G (ρ O T M) c := by
        rw [← gres_comp, mapLin_fst_inr, gres_comp, ← hc]
      simp only [x, map_mul, map_inv, e₁, e₂, e₃, inv_mul_cancel_right]
    · change gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N)) x = b'.1
      have e₁ : gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N))
          (gres G (mapLin O (LinearMap.inr (O.obj (op T)) M N)) b'.1) = b'.1 := by
        rw [← gres_comp, mapLin_snd_inr, gres_id]
      have e₂ : gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N))
          (gres G (ρ O T (M × N)) c) = gres G (ρ O T N) c := by
        rw [← gres_comp, mapLin_ρ]
      have e₃ : gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N))
          (gres G (mapLin O (LinearMap.inl (O.obj (op T)) M N)) a'.1) = gres G (ρ O T N) c := by
        rw [← gres_comp, mapLin_snd_inl, gres_comp]
      simp only [x, map_mul, map_inv, e₁, e₂, e₃, mul_inv_cancel, one_mul]

section Subgroup

variable [IsDualSplit O (lieModule O G)]

/-- A subgroup functor `K` of a group functor whose `𝓛ie` is good has a good `𝓛ie` as soon as it
is saturated: if `t z` lies in `Lie(K)(I_T)` for `z ∈ Lie(G)(T)`, then `z ∈ Lie(K)(T)`. -/
theorem isDualSplit_lieModule_subgroupFunctor
    (hK : ∀ {T : C} (z : Lie O G T (O.obj (op T))),
      (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z).val ∈ K.obj _ → z.val ∈ K.obj _) :
    IsDualSplit O (lieModule O K.toPresheaf) := by
  have hinj {T : C} :
      Function.Injective (Lie.mapHom (O := O) (T := T) (M := O.obj (op T)) K.incl) :=
    Lie.mapHom_injective K.incl (fun _ _ _ h ↦ Subtype.ext h)
  refine IsDualSplit.of_lie (fun {T} z hz ↦ hinj ?_) (fun {T} y hy ↦ ?_)
  · rw [map_zero]
    refine Lie.eq_zero_of_smul ?_
    rw [← Lie.mapHom_smul_dualRestrict, hz, map_zero]
  · have hy' : Lie.dualRestrict (zero O T (O.obj (op T))) (Lie.mapHom K.incl y) = 0 := by
      rw [← Lie.mapHom_dualRestrict, hy, map_zero]
    obtain ⟨z, hz⟩ := Lie.exists_smul_eq _ hy'
    have hzK : z.val ∈ K.obj _ := hK z (by rw [hz]; exact y.val.2)
    let z' : Lie O K.toPresheaf T (O.obj (op T)) :=
      Lie.mk (G := K.toPresheaf) ⟨z.val, hzK⟩ (Subtype.ext z.res_zero_val)
    have hz' : Lie.mapHom K.incl z' = z := Lie.ext rfl
    refine ⟨z', hinj ?_⟩
    rw [Lie.mapHom_smul_dualRestrict, hz', hz]

end Subgroup

end SGA.SGA3.ExposeII
