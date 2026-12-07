/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorAction
import SGA.Foundations.GroupScheme.LieConstructions

/-!
# Lie algebras of centralizers and normalizers

Let `K` be a subgroup functor of `G`. We describe the elements of `Lie(G)(T)` that lie in the Lie
algebra of the centralizer or of the normalizer of `K`.

* `LieCentralizer.mem_centralizer_iff`: `X ∈ Lie(Centr_G(K))` if and only if `X` is fixed by the
  adjoint action of `K`, after every base change (SGA 3 II 5.2.3 (ii)).
* `LieCentralizer.mem_normalizer_iff`: `X ∈ Lie(Norm_G(K))` if and only if `X - Ad(k) X ∈ Lie(K)`
  for all points `k` of `K`, after every base change (SGA 3 II 5.2.3 (i)).
* `LinearAction.centralizer`, `LinearAction.mem_centralizer_iff_derive`: for a linear action of
  `G` on `F` and a family `E` of subsets of `F`, `X ∈ Lie(Centr_G(E))` if and only if the
  derivative of `X` is zero on `E`, after every base change (SGA 3 II 5.3.1 (i)).

## References

* SGA 3, Exposé II, 5.2.3, 5.3.1.
-/

set_option linter.unusedSectionVars false

universe s t' w v u

open Opposite

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]

namespace LieCentralizer

variable {T T' : C}

/-- The point of `I(T')` over the identity of `T'` defined by a map `h : T' ⟶ I(T)`. -/
def section' (h : T' ⟶ dual O T) : T' ⟶ dual O T' :=
  toDual O (𝟙 T') (res O h (t O T)) (by rw [← map_mul, t_mul_t, map_zero])

lemma section'_ρ (h : T' ⟶ dual O T) : section' h ≫ ρ O T' (O.obj (op T')) = 𝟙 T' := toDual_ρ ..

lemma section'_dualMap (h : T' ⟶ dual O T) :
    section' h ≫ dualMap O (h ≫ ρ O T (O.obj (op T))) = h := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, dualMap_ρ, ← Category.assoc, section'_ρ, Category.id_comp]
  · rw [res_comp, res_dualMap_t, section', res_toDual_t]

variable {G : Cᵒᵖ ⥤ GrpCat.{s}} (K : SubgroupFunctor G)

/-- The element `h^* X` of `G(T')` is the value along the section `section' h` of the restriction
of `X` to the dual numbers over `T'`. -/
lemma gres_eq (h : T' ⟶ dual O T) (X : Lie O G T (O.obj (op T))) :
    gres G h X.val =
      gres G (section' h) (Lie.dualRestrict (h ≫ ρ O T (O.obj (op T))) X).val := by
  rw [Lie.val_dualRestrict, ← gres_comp, section'_dualMap]

lemma gres_eq' (h : T' ⟶ dual O T) (k : G.obj (op T')) :
    k = gres G (section' h) (gres G (ρ O T' (O.obj (op T'))) k) := by
  rw [← gres_comp, section'_ρ, gres_id]

/-- An element of `Lie(G)` is in the Lie algebra of the centralizer of `K` if and only if it is
fixed by the adjoint action of `K`, after every base change (SGA 3 II 5.2.3 (ii)). SGA assumes
that the group `Lie(G)` is commutative; this is not needed. -/
theorem mem_centralizer_iff (X : Lie O G T (O.obj (op T))) :
    X.val ∈ K.centralizer.obj (op (dual O T)) ↔ ∀ (T' : C) (f : T' ⟶ T), ∀ k ∈ K.obj (op T'),
      Lie.conj k (Lie.dualRestrict f X) = Lie.dualRestrict f X := by
  rw [SubgroupFunctor.mem_centralizer_obj]
  constructor
  · intro h T' f k hk
    refine Lie.ext ?_
    have := h (dualMap O f).op (gres G (ρ O T' (O.obj (op T'))) k) (K.map_mem _ hk)
    rw [Lie.val_conj, Lie.val_dualRestrict]
    exact mul_inv_eq_of_eq_mul this.symm
  · intro h V f k hk
    have h₁ := congrArg Lie.val (h V.unop (f.unop ≫ ρ O T (O.obj (op T))) k hk)
    rw [Lie.val_conj, mul_inv_eq_iff_eq_mul] at h₁
    have h₂ := congrArg (gres G (section' f.unop)) h₁
    rw [_root_.map_mul, _root_.map_mul, ← gres_eq, ← gres_eq'] at h₂
    exact h₂.symm

variable [ConditionE O (G ⋙ forget GrpCat)]

/-- An element `X` of `Lie(G)` is in the Lie algebra of the normalizer of `K` if and only if `X -
Ad(k) X` is in `Lie(K)` for all points `k` of `K`, after every base change (SGA 3 II 5.2.3 (i)).
-/
theorem mem_normalizer_iff (X : Lie O G T (O.obj (op T))) :
    X.val ∈ K.normalizer.obj (op (dual O T)) ↔ ∀ (T' : C) (f : T' ⟶ T), ∀ k ∈ K.obj (op T'),
      (Lie.dualRestrict f X - Lie.conj k (Lie.dualRestrict f X)).val ∈ K.obj (op (dual O T')) := by
  rw [SubgroupFunctor.mem_normalizer_obj]
  constructor
  · intro h T' f k hk
    have h₁ := (h (dualMap O f).op (gres G (ρ O T' (O.obj (op T'))) k)).mpr (K.map_mem _ hk)
    have h₂ := (K.obj (op (dual O T'))).mul_mem h₁
      ((K.obj (op (dual O T'))).inv_mem (K.map_mem (ρ O T' (O.obj (op T'))).op hk))
    rw [Lie.val_sub, Lie.val_conj, Lie.val_dualRestrict, mul_inv_rev, mul_inv_rev, inv_inv]
    simpa only [mul_assoc] using h₂
  · intro h
    -- one direction, for any element with the same property
    have key (Y : Lie O G T (O.obj (op T)))
        (hY : ∀ (T' : C) (f : T' ⟶ T), ∀ k ∈ K.obj (op T'),
          (Lie.dualRestrict f Y - Lie.conj k (Lie.dualRestrict f Y)).val ∈ K.obj (op (dual O T')))
        {V : Cᵒᵖ} (f : op (dual O T) ⟶ V) (x : G.obj V) (hx : x ∈ K.obj V) :
        (G.map f).hom Y.val * x * ((G.map f).hom Y.val)⁻¹ ∈ K.obj V := by
      have h₁ := K.map_mem (section' f.unop).op
        (hY V.unop (f.unop ≫ ρ O T (O.obj (op T))) x hx)
      change gres G (section' f.unop) _ ∈ K.obj V at h₁
      rw [Lie.val_sub, Lie.val_conj, mul_inv_rev, mul_inv_rev, inv_inv, _root_.map_mul,
        _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, ← gres_eq, ← gres_eq'] at h₁
      have h₂ := (K.obj V).mul_mem h₁ hx
      have e : gres G f.unop Y.val * (x * ((gres G f.unop Y.val)⁻¹ * x⁻¹)) * x =
          gres G f.unop Y.val * x * (gres G f.unop Y.val)⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [e] at h₂
      exact h₂
    intro V f x
    refine ⟨fun hx ↦ ?_, key X h f x⟩
    have hneg : ∀ (T' : C) (f : T' ⟶ T), ∀ k ∈ K.obj (op T'),
        (Lie.dualRestrict f (-X) - Lie.conj k (Lie.dualRestrict f (-X))).val ∈
          K.obj (op (dual O T')) := by
      intro T' f k hk
      have h₁ := (K.obj (op (dual O T'))).inv_mem (h T' f k hk)
      rw [← Lie.val_neg] at h₁
      rw [map_neg, map_neg]
      have e (a b : Lie O G T' (O.obj (op T'))) : -a - -b = -(a - b) := by abel
      rwa [e]
    have := key (-X) hneg f _ hx
    rw [Lie.val_neg, _root_.map_inv, inv_inv] at this
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using this

end LieCentralizer

namespace LinearAction

variable {G : Cᵒᵖ ⥤ GrpCat.{s}} {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}
variable (A : LinearAction G F)

omit [SquareZero O] in
/-- The centralizer of a family `E` of subsets of `F` that is stable under restriction: the
elements of `G` that fix `E` after every base change. -/
def centralizer (E : ∀ U, Set (F.obj U)) : SubgroupFunctor G where
  obj U :=
    { carrier := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V), ∀ e ∈ E V, A.act V ((G.map f).hom g) e = e}
      mul_mem' := fun {g h} hg hh V f e he ↦ by
        rw [_root_.map_mul, _root_.map_mul, Module.End.mul_apply, hh f e he, hg f e he]
      one_mem' := fun V f e _ ↦ by rw [_root_.map_one, _root_.map_one, Module.End.one_apply]
      inv_mem' := fun {g} hg V f e he ↦ by
        rw [_root_.map_inv]
        conv_lhs => rw [← hg f e he]
        rw [← Module.End.mul_apply, ← _root_.map_mul, inv_mul_cancel, _root_.map_one,
          Module.End.one_apply] }
  map_mem {U V} f g hg W f' e he := by
    have := hg (f ≫ f') e he
    rwa [G.map_comp] at this

variable [IsDualSplit O F] [ConditionE O (G ⋙ forget GrpCat)] {T : C}

/-- For a linear action of `G` on a good module `F`, an element of `Lie(G)` is in the Lie algebra
of the centralizer of `E` if and only if its derivative is zero on `E`, after every base change
(SGA 3 II 5.3.1 (i)). -/
theorem mem_centralizer_iff_derive (E : ∀ U, Set (F.obj U))
    (hE : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), ∀ e ∈ E U, F.map f e ∈ E V)
    (X : Lie O G T (O.obj (op T))) :
    X.val ∈ (A.centralizer E).obj (op (dual O T)) ↔ ∀ (T' : C) (f : T' ⟶ T),
      ∀ e ∈ E (op T'), A.derive (Lie.dualRestrict f X) e = 0 := by
  constructor
  · intro h T' f e he
    refine IsDualSplit.eq_zero (O := O) ?_
    have h₁ := h (dualMap O f).op (mres O F (ρ O T' (O.obj (op T'))) e) (hE _ e he)
    have h₂ := A.act_val_eq (Lie.dualRestrict f X) e
    have h₃ := h₂.symm.trans h₁
    exact add_eq_left.mp h₃
  · intro h V f e he
    -- use the restriction of `X` along `f ≫ ρ`, at the section of `V` in its dual numbers
    have h₂ := A.act_toDual (Lie.dualRestrict (f.unop ≫ ρ O T (O.obj (op T))) X) (𝟙 V.unop)
      (res O f.unop (t O T)) (by rw [← _root_.map_mul, t_mul_t, map_zero]) e
    have h₃ : A.deriveFun (Lie.dualRestrict (f.unop ≫ ρ O T (O.obj (op T))) X) e = 0 :=
      h V.unop (f.unop ≫ ρ O T (O.obj (op T))) e he
    have h₅ : mres O F (𝟙 V.unop) (0 : F.obj (op V.unop)) = 0 := map_zero _
    rw [h₃, h₅, smul_zero, add_zero, mres_id] at h₂
    have h₄ := LieCentralizer.gres_eq f.unop X
    exact (congrArg (fun g ↦ A.act V g e) h₄).trans h₂

end LinearAction

end CategoryTheory
