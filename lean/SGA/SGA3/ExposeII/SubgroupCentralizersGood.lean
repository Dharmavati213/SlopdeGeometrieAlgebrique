/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.NormalizerLie


/-!
# SGA 3, Exposé II, 5.2.3 (iii)–(v): centralizers and normalizers of subgroups are good

Let `K` be a subgroup functor of a group functor `G`, `Z = Centr_G(K)` and `N = Norm_G(K)`.

* (iii): if `G` satisfies (E), so do `Z` and `N`. This is `conditionE_subgroupFunctor`
  (`GoodSubgroups`), for every subgroup functor; SGA asks (E) for `K` too, for `N`.
* (iv): `isGoodGroup_subgroupCentralizer`, `veryGoodGroup_subgroupCentralizer`: if `G` is good
  (very good), so is `Z`.
* (v): `isGoodGroup_subgroupNormalizer`, `veryGoodGroup_subgroupNormalizer`: if `G` and `K` are
  good (and `G` very good), `N` is good (very good).

The proofs check the saturation of `isDualSplit_lieModule_subgroupFunctor` with the criteria of
5.2.3 (i), (ii) (`LieCentralizer.mem_centralizer_iff`, `mem_normalizer_iff`), using
`Ad(ρ^* k)(t ρ^* w) = t ρ^*(Ad(k) w)` (`conj_smul_dualRestrict`) and, for `N`, that a subgroup
with good `𝓛ie` is saturated (`val_mem_of_smul`, the converse of
`isDualSplit_lieModule_subgroupFunctor`).
-/

universe s w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)]
  {K : SubgroupFunctor G}

omit [IsDualSplit O (lieModule O G)] in
/-- `t z` vanishes over `T`. -/
lemma dualRestrict_zero_smul {T : C} (y : Lie O G T (O.obj (op T))) :
    Lie.dualRestrict (zero O T (O.obj (op T))) (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) y)
      = 0 := by
  change Lie.restrict (zero O T (O.obj (op T))) _ _ (t O T • _) = 0
  rw [Lie.restrict_smul, res_zero_t, zero_smul]

/-- Conversely to `isDualSplit_lieModule_subgroupFunctor`: if `𝓛ie(K)` is good, `K` is saturated
in `G`: if `t y` lies in `Lie(K)(I_T)` for `y ∈ Lie(G)(T)`, then `y ∈ Lie(K)(T)`. -/
lemma val_mem_of_smul [IsDualSplit O (lieModule O K.toPresheaf)] {T : C}
    (y : Lie O G T (O.obj (op T)))
    (h : (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) y).val ∈ K.obj _) :
    y.val ∈ K.obj _ := by
  have hinj {T : C} :
      Function.Injective (Lie.mapHom (O := O) (T := T) (M := O.obj (op T)) K.incl) :=
    Lie.mapHom_injective K.incl (fun _ _ _ h ↦ Subtype.ext h)
  let y' : Lie O K.toPresheaf (dual O T) (O.obj (op (dual O T))) :=
    Lie.mk (G := K.toPresheaf) ⟨_, h⟩
      (Subtype.ext (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) y).res_zero_val)
  have hy' : Lie.mapHom K.incl y' = t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) y :=
    Lie.ext rfl
  have h0 : Lie.dualRestrict (zero O T (O.obj (op T))) y' = 0 := hinj (by
    rw [Lie.mapHom_dualRestrict, hy', dualRestrict_zero_smul, map_zero])
  obtain ⟨y'', hy''⟩ := Lie.exists_smul_eq y' h0
  have e : Lie.mapHom K.incl y'' = y := by
    rw [← sub_eq_zero]
    refine Lie.eq_zero_of_smul ?_
    rw [map_sub, smul_sub, ← Lie.mapHom_smul_dualRestrict, hy'', hy', sub_self]
  rw [← e]
  exact y''.val.2

omit [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)] in
/-- `Ad(ρ^* k)(t ρ^* w) = t ρ^*(Ad(k) w)`. -/
lemma conj_smul_dualRestrict [ConditionE O (G ⋙ forget GrpCat)] {T : C} (k : G.obj (op T))
    (w : Lie O G T (O.obj (op T))) :
    Lie.conj (gres G (ρ O T (O.obj (op T))) k) (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) w)
      = t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) (Lie.conj k w) := by
  have h₁ := (Lie.Ad O G (dual O T) (O.obj (op (dual O T)))
    (gres G (ρ O T (O.obj (op T))) k)).map_smul (t O T) (Lie.dualRestrict (ρ O T (O.obj (op T))) w)
  refine h₁.trans ?_
  congr 1
  exact (Lie.restrict_conj (ρ O T (O.obj (op T))) _ _ k w).symm

/-- The centralizer of `K` is saturated in `G`. -/
lemma val_mem_centralizer_of_smul {T : C} (z : Lie O G T (O.obj (op T)))
    (h : (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z).val ∈ K.centralizer.obj _) :
    z.val ∈ K.centralizer.obj _ := by
  rw [LieCentralizer.mem_centralizer_iff] at h ⊢
  intro T' f k hk
  have h' := h (dual O T') (dualMap O f) (gres G (ρ O T' (O.obj (op T'))) k) (K.map_mem _ hk)
  rw [dualRestrict_dualMap_smul, conj_smul_dualRestrict] at h'
  rw [← sub_eq_zero]
  refine Lie.eq_zero_of_smul ?_
  rw [map_sub, smul_sub, h', sub_self]

/-- If `𝓛ie(K)` is good, the normalizer of `K` is saturated in `G`. -/
lemma val_mem_normalizer_of_smul [IsDualSplit O (lieModule O K.toPresheaf)] {T : C}
    (z : Lie O G T (O.obj (op T)))
    (h : (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z).val ∈ K.normalizer.obj _) :
    z.val ∈ K.normalizer.obj _ := by
  rw [LieCentralizer.mem_normalizer_iff] at h ⊢
  intro T' f k hk
  have h' := h (dual O T') (dualMap O f) (gres G (ρ O T' (O.obj (op T'))) k) (K.map_mem _ hk)
  rw [dualRestrict_dualMap_smul, conj_smul_dualRestrict, ← smul_sub, ← map_sub] at h'
  exact val_mem_of_smul _ h'

variable (K)

/-- **II 5.2.3 (iv)**: if `G` is good, the centralizer `Centr_G(K)` is good. -/
theorem isGoodGroup_subgroupCentralizer : IsGoodGroup O K.centralizer.toPresheaf :=
  (isGoodGroup_iff O).mpr ⟨inferInstance,
    isDualSplit_lieModule_subgroupFunctor _ fun z h ↦ val_mem_centralizer_of_smul z h⟩

/-- **II 5.2.3 (v)**: if `G` and `K` are good, the normalizer `Norm_G(K)` is good. -/
theorem isGoodGroup_subgroupNormalizer (hK : IsGoodGroup O K.toPresheaf) :
    IsGoodGroup O K.normalizer.toPresheaf :=
  have := hK.isGoodModule.isDualSplit
  (isGoodGroup_iff O).mpr ⟨inferInstance,
    isDualSplit_lieModule_subgroupFunctor _ fun z h ↦ val_mem_normalizer_of_smul z h⟩

omit [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)] in
/-- **II 5.2.3 (iv)**: if `G` is very good, `Centr_G(K)` is very good. -/
theorem veryGoodGroup_subgroupCentralizer [VeryGoodGroup O G] :
    VeryGoodGroup O K.centralizer.toPresheaf :=
  have := (isGoodGroup_subgroupCentralizer (O := O) K).isGoodModule.isDualSplit
  VeryGoodGroup.of_injective (SubgroupFunctor.incl _) fun _ _ _ h ↦ Subtype.ext h

omit [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)] in
/-- **II 5.2.3 (v)**: if `G` is very good and `K` is good, `Norm_G(K)` is very good. -/
theorem veryGoodGroup_subgroupNormalizer [VeryGoodGroup O G] (hK : IsGoodGroup O K.toPresheaf) :
    VeryGoodGroup O K.normalizer.toPresheaf :=
  have := (isGoodGroup_subgroupNormalizer (O := O) K hK).isGoodModule.isDualSplit
  VeryGoodGroup.of_injective (SubgroupFunctor.incl _) fun _ _ _ h ↦ Subtype.ext h

end SGA.SGA3.ExposeII
