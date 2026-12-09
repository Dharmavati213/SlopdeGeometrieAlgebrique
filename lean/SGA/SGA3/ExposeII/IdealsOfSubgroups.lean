/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieCentralizer
import SGA.SGA3.ExposeII.GoodSubgroups

/-!
# SGA 3, Exposé II, 5.3.3: the Lie algebra of an invariant subgroup is an ideal

Let `K` be a subgroup functor of a good group functor `G`.

* An element of `Lie(G)` in the Lie algebra of the centralizer of `K` has bracket zero with
  `Lie(K)`.
* If `Lie(K)` is a good module, an element of `Lie(G)` in the Lie algebra of the normalizer of `K`
  sends `Lie(K)` to itself. So if `K` is invariant, `Lie(K)` is an ideal of `Lie(G)`.

`K` satisfies (E) by `conditionE_subgroupFunctor` (`GoodSubgroups`).
-/

universe s w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)]
  (K : SubgroupFunctor G) {T : C}

omit [SquareZero O] [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)] in
lemma incl_app_injective (U : Cᵒᵖ) : Function.Injective (K.incl.app U) :=
  fun _ _ h ↦ Subtype.ext h

variable {K}

/-- II.5.3.3: if `X` is in the Lie algebra of the centralizer of `K`, then `[X, Y] = 0` for all
`Y` in `Lie(K)`. -/
theorem bracket_eq_zero_of_mem_centralizer {X : Lie O G T (O.obj (op T))}
    (hX : X.val ∈ K.centralizer.obj (op (dual O T))) (Y : Lie O K.toPresheaf T (O.obj (op T))) :
    ⁅X, Lie.mapHom K.incl Y⁆ = 0 := by
  refine Lie.eq_of_gres_τ ?_
  have hY : gres G (pr₂ O T) (Lie.mapHom K.incl Y).val ∈ K.obj (op (double O T)) :=
    K.map_mem (pr₂ O T).op Y.val.2
  have h₁ := Lie.conj_eq X (Lie.mapHom K.incl Y)
  have h₂ : gres G (pr₁ O T) X.val * gres G (pr₂ O T) (Lie.mapHom K.incl Y).val *
      (gres G (pr₁ O T) X.val)⁻¹ = gres G (pr₂ O T) (Lie.mapHom K.incl Y).val :=
    hX (pr₁ O T).op _ hY
  rw [h₂] at h₁
  rw [Lie.val_zero, map_one]
  exact (right_eq_mul.mp h₁)

variable [IsDualSplit O (lieModule O K.toPresheaf)]

/-- II.5.3.3: if `X` is in the Lie algebra of the normalizer of `K`, then `[X, Y]` is in `Lie(K)`
for all `Y` in `Lie(K)`. -/
theorem exists_bracket_of_mem_normalizer {X : Lie O G T (O.obj (op T))}
    (hX : X.val ∈ K.normalizer.obj (op (dual O T))) (Y : Lie O K.toPresheaf T (O.obj (op T))) :
    ∃ Z : Lie O K.toPresheaf T (O.obj (op T)), Lie.mapHom K.incl Z = ⁅X, Lie.mapHom K.incl Y⁆ := by
  have hY : gres G (pr₂ O T) (Lie.mapHom K.incl Y).val ∈ K.obj (op (double O T)) :=
    K.map_mem (pr₂ O T).op Y.val.2
  have h₁ := Lie.conj_eq X (Lie.mapHom K.incl Y)
  have h₂ : gres G (pr₁ O T) X.val * gres G (pr₂ O T) (Lie.mapHom K.incl Y).val *
      (gres G (pr₁ O T) X.val)⁻¹ ∈ K.obj (op (double O T)) := (hX (pr₁ O T).op _).mpr hY
  rw [h₁] at h₂
  have h₃ := ((K.obj (op (double O T))).mul_mem_cancel_right hY).mp h₂
  rw [Lie.gres_τ] at h₃
  set B := ⁅X, Lie.mapHom K.incl Y⁆ with hB
  -- the element `t [X, Y]` of `Lie(K)(I(T))`
  let W : Lie O K.toPresheaf (dual O T) (O.obj (op (dual O T))) := Lie.mk ⟨_, h₃⟩ (Subtype.ext
    (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) B).res_zero_val)
  have hW : Lie.mapHom K.incl W = t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) B := rfl
  have hinj {T' : C} :
      Function.Injective (Lie.mapHom (O := O) (T := T') (M := O.obj (op T')) K.incl) :=
    Lie.mapHom_injective K.incl (incl_app_injective K)
  have hW₀ : mres O (lieModule O K.toPresheaf) (zero O T (O.obj (op T)))
      (toLieModule O K.toPresheaf W) = 0 := by
    refine (toLieModule O K.toPresheaf).symm.injective (hinj ?_)
    have h := mres_smul O (lieModule O G) (zero O T (O.obj (op T))) (t O T)
      (toLieModule O G (Lie.dualRestrict (ρ O T (O.obj (op T))) B))
    rw [res_zero_t, zero_smul] at h
    exact h
  obtain ⟨Z, hZ⟩ := IsDualSplit.exists_eq (O := O) _ hW₀
  refine ⟨(toLieModule O K.toPresheaf).symm Z, (toLieModule O G).injective
    (IsDualSplit.eq_of_smul_eq O (F := lieModule O G) ?_)⟩
  have h := congrArg (fun z ↦ Lie.mapHom K.incl ((toLieModule O K.toPresheaf).symm z)) hZ
  refine Eq.trans ?_ (congrArg (toLieModule O G) (h.trans hW))
  refine Eq.trans ?_ (congrArg (toLieModule O G) (map_smul (Lie.mapHomₗ (O := O) K.incl) (t O T)
    (Lie.dualRestrict (ρ O T (O.obj (op T))) ((toLieModule O K.toPresheaf).symm Z))).symm)
  rfl

/-- II.5.3.3: if `K` is an invariant subgroup of `G`, then `Lie(K)` is an ideal of `Lie(G)`. -/
theorem exists_bracket_of_isNormal (hK : K.IsNormal) (X : Lie O G T (O.obj (op T)))
    (Y : Lie O K.toPresheaf T (O.obj (op T))) :
    ∃ Z : Lie O K.toPresheaf T (O.obj (op T)), Lie.mapHom K.incl Z = ⁅X, Lie.mapHom K.incl Y⁆ :=
  exists_bracket_of_mem_normalizer (by
    rw [K.isNormal_iff_normalizer_eq_top.mp hK]
    exact Subgroup.mem_top _) Y

end SGA.SGA3.ExposeII
