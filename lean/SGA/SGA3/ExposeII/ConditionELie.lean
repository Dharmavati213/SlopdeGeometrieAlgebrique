/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieFunctor
import SGA.Foundations.GroupScheme.TangentFunctor

/-!
# SGA 3, Exposé II, 4.1.1.2 a): condition (E) for a group functor is a condition on its Lie algebras

* `conditionE_iff_lie`: **4.1.1.2 a)**, a group functor `G` satisfies (E) iff
  `Lie(G, M × N) → Lie(G, M) × Lie(G, N)` is bijective for all free modules of finite type `M`, `N`.
  A pair of points over `x ∈ G(T)` is moved into the Lie algebras by `ρ^*(x)⁻¹`, and back.

4.1.1.2 b) (the derived group law is the addition of `Lie(G, M)`) is `Lie.equivTangentAt`, which is
additive; 5.2.1 (iii) is in `ConditionEExactSequences`.
-/

universe s w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  (G : Cᵒᵖ ⥤ GrpCat.{s})

/-- **II 4.1.1.2 a)**: a group functor `G` satisfies condition (E) iff, for all free modules of
finite type `M`, `N`, the map `Lie(G, M × N) → Lie(G, M) × Lie(G, N)` is bijective. Translating a
point over `x ∈ G(T)` by `x⁻¹` makes it a point of the Lie algebra. -/
theorem conditionE_iff_lie : ConditionE O (G ⋙ forget GrpCat) ↔
    ∀ (T : C) (M N : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
      [Module (O.obj (op T)) N] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
      [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N],
      Function.Bijective fun x : Lie O G T (M × N) ↦
        (Lie.map (LinearMap.fst (O.obj (op T)) M N) x,
          Lie.map (LinearMap.snd (O.obj (op T)) M N) x) := by
  constructor
  · intro h T M N _ _ _ _ _ _ _ _
    refine ⟨fun x y hxy ↦ Lie.ext (h.ext ?_ ?_), fun ab ↦ ?_⟩
    · exact congrArg Lie.val (congrArg Prod.fst hxy)
    · exact congrArg Lie.val (congrArg Prod.snd hxy)
    · obtain ⟨a, b⟩ := ab
      have hab : gres G (zero O T M) a.val = gres G (zero O T N) b.val := by
        rw [Lie.res_zero_val, Lie.res_zero_val]
      obtain ⟨c, hc1, hc2⟩ := h.exists_lift (M := M) (N := N) a.val b.val hab
      have hc : gres G (zero O T (M × N)) c = 1 := by
        rw [← zero_mapLin (O := O) (LinearMap.fst (O.obj (op T)) M N), gres_comp]
        rw [show gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N)) c = a.val from hc1]
        exact Lie.res_zero_val a
      exact ⟨Lie.mk c hc, Prod.ext (Lie.ext hc1) (Lie.ext hc2)⟩
  · intro h
    refine ⟨fun {T M N} _ _ _ _ _ _ _ _ {x y} h₁ h₂ ↦ ?_, fun {T M N} _ _ _ _ _ _ _ _ a b hab ↦ ?_⟩
    · -- `x y⁻¹` is in the Lie algebra and has trivial components
      have h₁' : gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N)) x =
          gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N)) y := h₁
      have h₂' : gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N)) x =
          gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N)) y := h₂
      have hw : gres G (zero O T (M × N)) (x * y⁻¹) = 1 := by
        rw [← zero_mapLin (O := O) (LinearMap.fst (O.obj (op T)) M N), gres_comp, map_mul,
          map_inv, h₁', map_mul, map_inv, mul_inv_cancel]
      have e₁ : Lie.map (LinearMap.fst (O.obj (op T)) M N) (Lie.mk (x * y⁻¹) hw) = 0 :=
        Lie.ext (by
          change gres G _ (x * y⁻¹) = 1
          rw [map_mul, map_inv, h₁', mul_inv_cancel])
      have e₂ : Lie.map (LinearMap.snd (O.obj (op T)) M N) (Lie.mk (x * y⁻¹) hw) = 0 :=
        Lie.ext (by
          change gres G _ (x * y⁻¹) = 1
          rw [map_mul, map_inv, h₂', mul_inv_cancel])
      have := (h T M N).1 (a₁ := Lie.mk (x * y⁻¹) hw) (a₂ := 0)
        (Prod.ext (e₁.trans (map_zero _).symm) (e₂.trans (map_zero _).symm))
      have h0 : x * y⁻¹ = 1 := congrArg Lie.val this
      exact mul_inv_eq_one.mp h0
    · -- translate `a` and `b` into the Lie algebras by the inverse of their common restriction
      let a' : G.obj (op (I O T M)) := a
      let b' : G.obj (op (I O T N)) := b
      change ∃ c : G.obj (op (I O T (M × N))), gres G _ c = a' ∧ gres G _ c = b'
      have hab' : gres G (zero O T M) a' = gres G (zero O T N) b' := hab
      clear_value a' b'
      clear hab
      rename_i a b
      clear a b
      set x₀ := gres G (zero O T M) a'
      have ha : gres G (zero O T M) (a' * (gres G (ρ O T M) x₀)⁻¹) = 1 := by
        rw [map_mul, map_inv, ← gres_comp, zero_ρ, gres_id, mul_inv_cancel]
      have hb : gres G (zero O T N) (b' * (gres G (ρ O T N) x₀)⁻¹) = 1 := by
        rw [map_mul, map_inv, ← gres_comp, zero_ρ, gres_id, ← hab', mul_inv_cancel]
      obtain ⟨c, hc⟩ := (h T M N).2 (Lie.mk _ ha, Lie.mk _ hb)
      have hc1 : gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N)) c.val =
          a' * (gres G (ρ O T M) x₀)⁻¹ := congrArg Lie.val (congrArg Prod.fst hc)
      have hc2 : gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N)) c.val =
          b' * (gres G (ρ O T N) x₀)⁻¹ := congrArg Lie.val (congrArg Prod.snd hc)
      refine ⟨c.val * gres G (ρ O T (M × N)) x₀, ?_, ?_⟩
      · have e : gres G (mapLin O (LinearMap.fst (O.obj (op T)) M N))
            (gres G (ρ O T (M × N)) x₀) = gres G (ρ O T M) x₀ :=
          (gres_comp G _ _ x₀).symm.trans (by rw [mapLin_ρ])
        rw [map_mul, hc1, e, inv_mul_cancel_right]
      · have e : gres G (mapLin O (LinearMap.snd (O.obj (op T)) M N))
            (gres G (ρ O T (M × N)) x₀) = gres G (ρ O T N) x₀ :=
          (gres_comp G _ _ x₀).symm.trans (by rw [mapLin_ρ])
        rw [map_mul, hc2, e, inv_mul_cancel_right]

end SGA.SGA3.ExposeII
