/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import SGA.Foundations.GroupScheme.LieFunctor

/-!
# Powers, units, and right invariant sections

* `Lie.val_zsmul`: in `Lie(G)`, the multiple `n x` is the power `x^n` in `G(I(T, M))` (SGA 3 II
  3.9.4).
* `MonoidTangent.isUnit_iff`: for a presheaf of monoids that satisfies (E), an element over `I(T,
  M)` is invertible if and only if its restriction to `T` is (SGA 3 II 3.9.1, 3.9.2).
* `RightInvariantSection O G`: families of maps `τ : G(T) → G(I(T))`, compatible with base change,
  with `τ(g)` over `g`, such that `τ(g x) = τ(g) x`. These are the sections of the tangent bundle
  of `G` that are invariant under right translations.
* `RightInvariantSection.equiv`: if `S` is a final object, they are the same as elements `X` of
  `Lie(G)(S)`; the section of `X` is `g ↦ X g` (SGA 3 II 4.1.2).

## References

* SGA 3, Exposé II, 3.9.1–3.9.4, 4.1.2.
-/

universe s w v u

open Opposite

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

namespace Lie

variable {O} {G : Cᵒᵖ ⥤ GrpCat.{s}} {T : C} {M : Type w} [AddCommGroup M]
  [Module (O.obj (op T)) M]

lemma val_nsmul (n : ℕ) (x : Lie O G T M) : (n • x).val = x.val ^ n := by
  induction n with
  | zero => rw [zero_smul, val_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, val_add, ih, pow_succ]

/-- The multiple `n x` in `Lie(G)` is the power `x^n` in `G(I(T, M))` (SGA 3 II 3.9.4). -/
lemma val_zsmul (n : ℤ) (x : Lie O G T M) : (n • x).val = x.val ^ n := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, val_nsmul]
  | negSucc n => rw [negSucc_zsmul, zpow_negSucc, val_neg, val_nsmul]

end Lie

namespace MonoidTangent

variable {O} (N : Cᵒᵖ ⥤ MonCat.{s}) [ConditionE O (N ⋙ forget MonCat)]

/-- The restriction map of a presheaf of monoids. -/
abbrev nres {T T' : C} (f : T' ⟶ T) : N.obj (op T) →* N.obj (op T') := (N.map f.op).hom

variable {N}

lemma nres_comp {T T' T'' : C} (f' : T'' ⟶ T') (f : T' ⟶ T) (x : N.obj (op T)) :
    nres N (f' ≫ f) x = nres N f' (nres N f x) := by simp [nres]

lemma nres_id {T : C} (x : N.obj (op T)) : nres N (𝟙 T) x = x := by simp [nres]

variable {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]

/-- An element over `I(T, M)` that restricts to `1` on `T` is invertible; the inverse is obtained
from `m ↦ -m` (SGA 3 II 3.9.1). -/
lemma mul_neg_eq_one {x : N.obj (op (I O T M))} (hx : nres N (zero O T M) x = 1) :
    x * nres N (mapLin O (-LinearMap.id)) x = 1 := by
  have hp (f : M × M →ₗ[O.obj (op T)] M) (g : M →ₗ[O.obj (op T)] M × M) :
      nres N (mapLin O f) (nres N (mapLin O g) x) = nres N (mapLin O (f ∘ₗ g)) x := by
    rw [← nres_comp, ← mapLin_comp]
  have h0 : nres N (mapLin O (0 : M →ₗ[O.obj (op T)] M)) x = 1 := by
    rw [mapLin_zero, nres_comp, hx, map_one]
  have hid : nres N (mapLin O (LinearMap.id : M →ₗ[O.obj (op T)] M)) x = x := by
    rw [mapLin_id, nres_id]
  have key : nres N (mapLin O (LinearMap.id.prod LinearMap.id)) x =
      nres N (mapLin O (LinearMap.inl _ M M)) x * nres N (mapLin O (LinearMap.inr _ M M)) x := by
    refine ConditionE.ext (O := O) (X := N ⋙ forget MonCat) ?_ ?_
    · change nres N (mapLin O _) _ = nres N (mapLin O _) _
      rw [map_mul, hp, hp, hp, LinearMap.fst_prod, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
        h0, hid, mul_one]
    · change nres N (mapLin O _) _ = nres N (mapLin O _) _
      rw [map_mul, hp, hp, hp, LinearMap.snd_prod, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
        h0, hid, one_mul]
  have h := congrArg (nres N (mapLin O (LinearMap.id.coprod (-LinearMap.id)))) key
  have e : (LinearMap.id.coprod (-LinearMap.id) : M × M →ₗ[O.obj (op T)] M) ∘ₗ
      LinearMap.id.prod LinearMap.id = 0 := by
    ext m
    simp
  rw [map_mul, hp, hp, hp, e, h0, LinearMap.coprod_inl, LinearMap.coprod_inr, hid] at h
  exact h.symm

lemma isUnit_of_nres_zero_eq_one {x : N.obj (op (I O T M))} (hx : nres N (zero O T M) x = 1) :
    IsUnit x := by
  have h₁ := mul_neg_eq_one hx
  have hy : nres N (zero O T M) (nres N (mapLin O (-LinearMap.id)) x) = 1 := by
    rw [← nres_comp, zero_mapLin, hx]
  have h₂ := mul_neg_eq_one hy
  have h₃ : nres N (mapLin O (-LinearMap.id)) (nres N (mapLin O (-LinearMap.id)) x) = x := by
    rw [← nres_comp, ← mapLin_comp]
    have : (-LinearMap.id : M →ₗ[O.obj (op T)] M) ∘ₗ (-LinearMap.id) = LinearMap.id := by
      ext m
      simp
    rw [this, mapLin_id, nres_id]
  rw [h₃] at h₂
  exact ⟨⟨x, _, h₁, h₂⟩, rfl⟩

/-- An element of a presheaf of monoids over `I(T, M)` is invertible if and only if its
restriction to `T` is (SGA 3 II 3.9.2). -/
theorem isUnit_iff (x : N.obj (op (I O T M))) :
    IsUnit x ↔ IsUnit (nres N (zero O T M) x) := by
  refine ⟨fun h ↦ h.map (nres N (zero O T M)), ?_⟩
  rintro ⟨u, hu⟩
  have hr (y : N.obj (op T)) : nres N (zero O T M) (nres N (ρ O T M) y) = y := by
    rw [← nres_comp, zero_ρ, nres_id]
  have h₁ : IsUnit (x * nres N (ρ O T M) u⁻¹.1) := isUnit_of_nres_zero_eq_one (by
    rw [map_mul, hr, ← hu, Units.mul_inv])
  have h₂ : IsUnit (nres N (ρ O T M) u⁻¹.1) := (Units.isUnit u⁻¹).map _
  obtain ⟨v, hv⟩ := h₂
  rw [← hv] at h₁
  exact (Units.isUnit_mul_units x v).mp h₁

end MonoidTangent

/-- The sections of the tangent bundle of `G` that are invariant under right translations:
families of maps `τ : G(T) → G(I(T))`, compatible with base change, with `τ(g)` over `g`, such
that `τ(g x) = τ(g) x` (SGA 3 II 4.1.2). -/
structure RightInvariantSection (G : Cᵒᵖ ⥤ GrpCat.{s}) where
  /-- The section over `T`. -/
  toFun (T : C) : G.obj (op T) → G.obj (op (dual O T))
  res_zero (T : C) (g : G.obj (op T)) : gres G (zero O T (O.obj (op T))) (toFun T g) = g
  map_toFun {T T' : C} (f : T' ⟶ T) (g : G.obj (op T)) :
    gres G (dualMap O f) (toFun T g) = toFun T' (gres G f g)
  map_mul (T : C) (g x : G.obj (op T)) :
    toFun T (g * x) = toFun T g * gres G (ρ O T (O.obj (op T))) x

namespace RightInvariantSection

variable {O} {G : Cᵒᵖ ⥤ GrpCat.{s}}

@[ext]
lemma ext {τ σ : RightInvariantSection O G} (h : ∀ T g, τ.toFun T g = σ.toFun T g) : τ = σ := by
  cases τ
  cases σ
  congr
  funext T g
  exact h T g

/-- The element `τ(1)` of `Lie(G)(T)`. -/
def toLie (τ : RightInvariantSection O G) (T : C) : Lie O G T (O.obj (op T)) :=
  Lie.mk (τ.toFun T 1) (τ.res_zero T 1)

lemma toFun_eq (τ : RightInvariantSection O G) (T : C) (g : G.obj (op T)) :
    τ.toFun T g = (τ.toLie T).val * gres G (ρ O T (O.obj (op T))) g := by
  have := τ.map_mul T 1 g
  rwa [one_mul] at this

lemma dualRestrict_toLie (τ : RightInvariantSection O G) {T T' : C} (f : T' ⟶ T) :
    Lie.dualRestrict f (τ.toLie T) = τ.toLie T' := Lie.ext (by
  rw [Lie.val_dualRestrict]
  exact (τ.map_toFun f 1).trans (by rw [_root_.map_one]; rfl))

variable {S : C} (hS : Limits.IsTerminal S)

/-- The right invariant section `g ↦ X g` defined by `X ∈ Lie(G)(S)`, for a final object `S`. -/
def ofLie (X : Lie O G S (O.obj (op S))) : RightInvariantSection O G where
  toFun T g := (Lie.dualRestrict (hS.from T) X).val * gres G (ρ O T (O.obj (op T))) g
  res_zero T g := by
    rw [_root_.map_mul, Lie.res_zero_val, one_mul, ← gres_comp, zero_ρ, gres_id]
  map_toFun {T T'} f g := by
    rw [_root_.map_mul, ← gres_comp, dualMap_ρ, gres_comp, Lie.val_dualRestrict,
      Lie.val_dualRestrict, ← gres_comp, ← dualMap_comp, hS.hom_ext (f ≫ hS.from T) (hS.from T')]
  map_mul T g x := by rw [_root_.map_mul, mul_assoc]

/-- For a final object `S`, the elements of `Lie(G)(S)` are the right invariant sections of the
tangent bundle of `G`; the section of `X` is `g ↦ X g` (SGA 3 II 4.1.2). -/
def equiv : Lie O G S (O.obj (op S)) ≃ RightInvariantSection O G where
  toFun := ofLie hS
  invFun τ := τ.toLie S
  left_inv X := Lie.ext (by
    change (Lie.dualRestrict (hS.from S) X).val * gres G (ρ O S (O.obj (op S))) 1 = X.val
    rw [_root_.map_one, mul_one, hS.hom_ext (hS.from S) (𝟙 S), Lie.val_dualRestrict, dualMap_id,
      gres_id])
  right_inv τ := by
    ext T g
    change (Lie.dualRestrict (hS.from T) (τ.toLie S)).val * _ = _
    rw [dualRestrict_toLie, ← toFun_eq]

end RightInvariantSection

end CategoryTheory
