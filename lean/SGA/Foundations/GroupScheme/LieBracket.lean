/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import SGA.Foundations.GroupScheme.LieFunctor

/-!
# The bracket on the Lie algebra of a group functor

We keep the setting of `SGA.Foundations.GroupScheme.LieFunctor`.

* `IsDualSplit O F`, for an `O`-module `F`: every element of `F(I(T))` that vanishes on `T` is `t z`
  for a unique `z ∈ F(T)`. So `F(I(T)) = F(T) ⊕ t F(T)` (`IsDualSplit.existsUnique_add`). Together
  with condition (E) this is SGA's notion of a good `O`-module (SGA 3 II 4.4, 4.4.1, 4.5.1).
* `LinearAction.derive`: a linear action of `G` on such an `F` gives a linear map
  `Lie(G)(T) → End(F(T))`. It is defined by `x · f = f + t x(f)` (4.7.1).
* `Lie.bracket`: the bracket on `Lie(G)(T)`, when `Lie(G)` is such a module: it is the derivative of
  the adjoint action (4.7.2).
* `Lie.commutator_eq`: in `G(I(I(T)))`, the commutator of `x` (with coordinate `t`) and `y` (with
  coordinate `t'`) is `[x, y]` (with coordinate `t t'`) (4.7.3).
* `Lie.bracket_add_bracket_swap`: `[x, y] + [y, x] = 0` (4.7.3 (ii)).
* `LinearAction.derive_bracket`: the derivative of a linear action is a representation (4.8.2).
* `Lie.jacobi`: the Jacobi identity (4.8.1).
* `VeryGoodGroup O G`: moreover `[x, x] = 0` (4.10). Then `Lie O G T O(T)` is a Lie algebra over
  `O(T)` in mathlib's sense.
* `Lie.mapHom_bracket`, `Lie.dualRestrict_bracket`: the bracket is functorial in `G` and in `T`.

## References

* SGA 3, Exposé II, 4.4–4.10.
-/

set_option linter.unusedSectionVars false

universe s t' w v u

open Opposite
open scoped commutatorElement

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

section Split

variable (F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat))

/-- The restriction map of an `O`-module along `f : T' ⟶ T`. -/
noncomputable abbrev SquareZero.mres {T T' : C} (f : T' ⟶ T) : F.obj (op T) →+ F.obj (op T') :=
  (F.map f.op).hom.toAddMonoidHom

variable {T T' T'' : C}

lemma SquareZero.mres_smul (f : T' ⟶ T) (a : O.obj (op T)) (x : F.obj (op T)) :
    mres O F f (a • x) = res O f a • mres O F f x := F.map_smul f.op a x

lemma SquareZero.mres_id (x : F.obj (op T)) : mres O F (𝟙 T) x = x := by
  change F.map (𝟙 _) x = x
  rw [F.map_id]
  rfl

lemma SquareZero.mres_comp (f' : T'' ⟶ T') (f : T' ⟶ T) (x : F.obj (op T)) :
    mres O F (f' ≫ f) x = mres O F f' (mres O F f x) := F.map_comp_apply f.op f'.op x

/-- Every element of `F(I(T))` that vanishes on `T` is `t z` for a unique `z ∈ F(T)`. Together with
condition (E) this is SGA's notion of a good `O`-module (SGA 3 II 4.4, 4.4.1). -/
class IsDualSplit : Prop where
  eq_zero {T : C} {z : F.obj (op T)} (h : t O T • mres O F (ρ O T (O.obj (op T))) z = 0) : z = 0
  exists_eq {T : C} (y : F.obj (op (dual O T)))
    (hy : mres O F (zero O T (O.obj (op T))) y = 0) :
    ∃ z : F.obj (op T), t O T • mres O F (ρ O T (O.obj (op T))) z = y

namespace IsDualSplit

variable {F}

lemma eq_of_smul_eq [IsDualSplit O F] {z z' : F.obj (op T)}
    (h : t O T • mres O F (ρ O T (O.obj (op T))) z = t O T • mres O F (ρ O T (O.obj (op T))) z') :
    z = z' := by
  refine sub_eq_zero.mp (eq_zero (O := O) ?_)
  rw [map_sub, smul_sub, h, sub_self]

/-- `F(I(T)) = F(T) ⊕ t F(T)` (SGA 3 II 4.5.1). -/
lemma existsUnique_add [IsDualSplit O F] (y : F.obj (op (dual O T))) :
    ∃! p : F.obj (op T) × F.obj (op T), y = mres O F (ρ O T (O.obj (op T))) p.1 +
      t O T • mres O F (ρ O T (O.obj (op T))) p.2 := by
  have e (a b : F.obj (op T)) : mres O F (zero O T (O.obj (op T)))
      (mres O F (ρ O T (O.obj (op T))) a + t O T • mres O F (ρ O T (O.obj (op T))) b) = a := by
    rw [map_add, mres_smul, res_zero_t, zero_smul, add_zero, ← mres_comp, zero_ρ, mres_id]
  obtain ⟨z, hz⟩ := exists_eq (O := O) (F := F) (y - mres O F (ρ O T (O.obj (op T)))
    (mres O F (zero O T (O.obj (op T))) y)) (by
      rw [map_sub, ← mres_comp, zero_ρ, mres_id, sub_self])
  refine ⟨(mres O F (zero O T (O.obj (op T))) y, z), by
    change y = _ + t O T • mres O F _ z
    rw [hz]
    abel, ?_⟩
  rintro ⟨a, b⟩ rfl
  have hb := hz
  rw [e, add_sub_cancel_left] at hb
  rw [Prod.mk.injEq, e]
  exact ⟨rfl, (eq_of_smul_eq O hb).symm⟩

/-- The map `z ↦ t t' z` from `F(T)` to `F(I(I(T)))` is injective. -/
lemma eq_of_smul_smul_eq [IsDualSplit O F] {z z' : F.obj (op T)}
    (h : (s₁ O T * s₂ O T) • mres O F (dproj O T) z = (s₁ O T * s₂ O T) • mres O F (dproj O T) z') :
    z = z' := by
  have e (x : F.obj (op T)) : (s₁ O T * s₂ O T) • mres O F (dproj O T) x =
      t O (dual O T) • mres O F (ρ O (dual O T) (O.obj (op (dual O T))))
        (t O T • mres O F (ρ O T (O.obj (op T))) x) := by
    rw [mres_smul, smul_smul, ← mres_comp, mul_comm]
    rfl
  rw [e, e] at h
  exact eq_of_smul_eq O (eq_of_smul_eq O h)

/-- The map `z ↦ t z` from `F` to its tangent vectors at `0` respects the multiplication by
functions that comes from `I(T)`: the action `t ↦ a t` on `I(T)` sends `t z` to `t (a z)`. (The
editors' note 65 at SGA 3 II 4.3.3 says that this fails in general. In the example given there, `z
↦ t z` is the zero map.) -/
lemma mres_scale_smul (a : O.obj (op T)) (z : F.obj (op T)) :
    mres O F (scale O a) (t O T • mres O F (ρ O T (O.obj (op T))) z) =
      t O T • mres O F (ρ O T (O.obj (op T))) (a • z) := by
  rw [mres_smul, res_scale_t, ← mres_comp, scale_ρ, mres_smul, smul_smul, mul_comm]

end IsDualSplit

end Split

namespace LinearAction

variable {O}
variable {G : Cᵒᵖ ⥤ GrpCat.{s}} {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}
variable (A : LinearAction G F) {T T' : C}

lemma mres_act (f : T' ⟶ T) (g : G.obj (op T)) (x : F.obj (op T)) :
    mres O F f (A.act (op T) g x) = A.act (op T') (gres G f g) (mres O F f x) := A.map_act f.op g x

lemma act_smul (g : G.obj (op T)) (a : O.obj (op T)) (x : F.obj (op T)) :
    A.act (op T) g (a • x) = a • A.act (op T) g x := map_smul _ _ _

lemma act_mul (g h : G.obj (op T)) (x : F.obj (op T)) :
    A.act (op T) (g * h) x = A.act (op T) g (A.act (op T) h x) := by
  rw [map_mul]
  rfl

variable [IsDualSplit O F]

lemma exists_derive (X : Lie O G T (O.obj (op T))) (f : F.obj (op T)) :
    ∃ z : F.obj (op T), t O T • mres O F (ρ O T (O.obj (op T))) z =
      A.act (op (dual O T)) X.val (mres O F (ρ O T (O.obj (op T))) f) -
        mres O F (ρ O T (O.obj (op T))) f :=
  IsDualSplit.exists_eq (O := O) _ (by
    rw [map_sub, mres_act, X.res_zero_val, map_one, Module.End.one_apply, sub_self])

/-- The derivative of a linear action: `X · f = f + t X(f)` (SGA 3 II 4.7.1). -/
noncomputable def deriveFun (X : Lie O G T (O.obj (op T))) (f : F.obj (op T)) : F.obj (op T) :=
  (A.exists_derive X f).choose

lemma act_val (X : Lie O G T (O.obj (op T))) (f : F.obj (op T)) :
    A.act (op (dual O T)) X.val (mres O F (ρ O T (O.obj (op T))) f) =
      mres O F (ρ O T (O.obj (op T))) f +
        t O T • mres O F (ρ O T (O.obj (op T))) (A.deriveFun X f) := by
  rw [deriveFun, (A.exists_derive X f).choose_spec]
  abel

lemma deriveFun_eq {X : Lie O G T (O.obj (op T))} {f z : F.obj (op T)}
    (h : A.act (op (dual O T)) X.val (mres O F (ρ O T (O.obj (op T))) f) =
      mres O F (ρ O T (O.obj (op T))) f + t O T • mres O F (ρ O T (O.obj (op T))) z) :
    A.deriveFun X f = z := by
  rw [act_val] at h
  exact IsDualSplit.eq_of_smul_eq O (add_left_cancel h)

/-- For any function `x` with square zero on `T'`, the element of `G(T')` defined by `X` acts by
`f ↦ f + x X(f)`. -/
lemma act_toDual (X : Lie O G T (O.obj (op T))) (h : T' ⟶ T) (x : O.obj (op T')) (hx : x * x = 0)
    (f : F.obj (op T)) :
    A.act (op T') (gres G (toDual O h x hx) X.val) (mres O F h f) =
      mres O F h f + x • mres O F h (A.deriveFun X f) := by
  have e (y : F.obj (op T)) : mres O F h y =
      mres O F (toDual O h x hx) (mres O F (ρ O T (O.obj (op T))) y) := by
    rw [← mres_comp, toDual_ρ]
  rw [e f, ← mres_act, act_val, map_add, mres_smul, res_toDual_t, ← e, ← e]

section Linear

variable [ConditionE O (G ⋙ forget GrpCat)]

/-- The derivative of a linear action of `G` on `F`, as a linear map from `Lie(G)(T)` to the
endomorphisms of `F(T)` (SGA 3 II 4.7.1). -/
noncomputable def derive :
    Lie O G T (O.obj (op T)) →ₗ[O.obj (op T)] Module.End (O.obj (op T)) (F.obj (op T)) where
  toFun X :=
    { toFun := A.deriveFun X
      map_add' f g := A.deriveFun_eq (by
        rw [map_add, map_add, act_val, act_val, map_add, smul_add]
        abel)
      map_smul' a f := A.deriveFun_eq (by
        rw [mres_smul, act_smul, act_val, smul_add, RingHom.id_apply, mres_smul, smul_comm]) }
  map_add' X Y := LinearMap.ext fun f ↦ A.deriveFun_eq (by
    change A.act _ _ _ = _ + t O T • mres O F _ (A.deriveFun X f + A.deriveFun Y f)
    rw [Lie.val_add, act_mul, act_val, map_add, act_val, act_smul, act_val, smul_add, smul_smul,
      t_mul_t, zero_smul, add_zero, map_add, smul_add, add_assoc])
  map_smul' a X := LinearMap.ext fun f ↦ A.deriveFun_eq (by
    change A.act _ _ _ = _ + t O T • mres O F _ (a • A.deriveFun X f)
    have h : mres O F (ρ O T (O.obj (op T))) f =
        mres O F (scale O a) (mres O F (ρ O T (O.obj (op T))) f) := by
      rw [← mres_comp, scale_ρ]
    rw [Lie.val_smul, ← IsDualSplit.mres_scale_smul]
    nth_rw 1 [h]
    rw [← mres_act, act_val, map_add, ← h])

lemma act_val_eq (X : Lie O G T (O.obj (op T))) (f : F.obj (op T)) :
    A.act (op (dual O T)) X.val (mres O F (ρ O T (O.obj (op T))) f) =
      mres O F (ρ O T (O.obj (op T))) f +
        t O T • mres O F (ρ O T (O.obj (op T))) (A.derive X f) := A.act_val X f

lemma derive_eq {X : Lie O G T (O.obj (op T))} {f z : F.obj (op T)}
    (h : A.act (op (dual O T)) X.val (mres O F (ρ O T (O.obj (op T))) f) =
      mres O F (ρ O T (O.obj (op T))) f + t O T • mres O F (ρ O T (O.obj (op T))) z) :
    A.derive X f = z := A.deriveFun_eq h

/-- The derivative is compatible with base change. -/
lemma mres_derive (f : T' ⟶ T) (X : Lie O G T (O.obj (op T))) (x : F.obj (op T)) :
    mres O F f (A.derive X x) = A.derive (Lie.dualRestrict f X) (mres O F f x) := by
  refine (A.derive_eq ?_).symm
  have e (y : F.obj (op T)) : mres O F (ρ O T' (O.obj (op T'))) (mres O F f y) =
      mres O F (dualMap O f) (mres O F (ρ O T (O.obj (op T))) y) := by
    rw [← mres_comp, ← mres_comp, dualMap_ρ]
  rw [e, Lie.val_dualRestrict, ← mres_act, act_val_eq, map_add, mres_smul, res_dualMap_t, ← e, ← e]

end Linear

end LinearAction

namespace Lie

variable {O}
variable {G H : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] {T T' : C}

section Bracket

/-- The element of `G(I(I(T)))` defined by `z ∈ Lie(G)(T)` and the function `t t'`. -/
lemma gres_τ (z : Lie O G T (O.obj (op T))) :
    gres G (τ O T) z.val = (t O T • dualRestrict (ρ O T (O.obj (op T))) z).val := by
  rw [val_smul, val_dualRestrict, ← gres_comp]
  congr 2
  refine dual_hom_ext ?_ ?_
  · rw [τ_ρ, Category.assoc, dualMap_ρ, scale_ρ_assoc]
    rfl
  · rw [res_τ_t, res_comp, res_dualMap_t, res_scale_t]
    rfl

variable [IsDualSplit O (lieModule O G)]

/-- The bracket on `Lie(G)(T)`: the derivative of the adjoint action (SGA 3 II 4.7.2). -/
noncomputable instance : Bracket (Lie O G T (O.obj (op T))) (Lie O G T (O.obj (op T))) :=
  ⟨fun x y ↦ (toLieModule O G).symm ((adjointAction O G).derive x (toLieModule O G y))⟩

lemma bracket_def (x y : Lie O G T (O.obj (op T))) :
    toLieModule O G ⁅x, y⁆ = (adjointAction O G).derive x (toLieModule O G y) := rfl

lemma eq_of_gres_τ {z z' : Lie O G T (O.obj (op T))}
    (h : gres G (τ O T) z.val = gres G (τ O T) z'.val) : z = z' := by
  rw [gres_τ, gres_τ] at h
  exact (toLieModule O G).injective
    (IsDualSplit.eq_of_smul_eq O (F := lieModule O G) (congrArg (toLieModule O G) (ext h)))

/-- In `G(I(I(T)))`, the commutator of `x` (with coordinate `t`) and `y` (with coordinate `t'`) is
`[x, y]` (with coordinate `t t'`): `x y x⁻¹ = [x, y] y` (SGA 3 II 4.7.3). -/
theorem conj_eq (x y : Lie O G T (O.obj (op T))) :
    gres G (pr₁ O T) x.val * gres G (pr₂ O T) y.val * (gres G (pr₁ O T) x.val)⁻¹ =
      gres G (τ O T) ⁅x, y⁆.val * gres G (pr₂ O T) y.val := by
  have h := (adjointAction O G).act_val_eq x (toLieModule O G y)
  have h₁ := congrArg (fun z ↦ ((toLieModule O G).symm z).val) h
  rw [add_comm] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · rfl
  · rw [gres_τ]
    rfl

/-- The commutator formula for the bracket (SGA 3 II 4.7.3). -/
theorem commutator_eq (x y : Lie O G T (O.obj (op T))) :
    ⁅gres G (pr₁ O T) x.val, gres G (pr₂ O T) y.val⁆ = gres G (τ O T) ⁅x, y⁆.val := by
  rw [commutatorElement_def, conj_eq, mul_inv_cancel_right]

/-- SGA 3 II 4.7.3: the commutator does not depend on the lifts of `x` and `y`. -/
theorem commutator_eq_of_lift (x y : Lie O G T (O.obj (op T))) {a b : G.obj (op (double O T))}
    (u v : Lie O G T (O.obj (op T))) (ha : a = gres G (pr₁ O T) x.val * gres G (τ O T) u.val)
    (hb : b = gres G (pr₂ O T) y.val * gres G (τ O T) v.val) :
    ⁅a, b⁆ = gres G (τ O T) ⁅x, y⁆.val := by
  -- `pr₂` and `τ` are points of the commutative group `Lie(G)(I(T))`
  have c₂ (p q : Lie O G T (O.obj (op T))) :
      Commute (gres G (pr₂ O T) p.val) (gres G (τ O T) q.val) := by
    have := add_comm (dualRestrict (ρ O T (O.obj (op T))) p)
      (t O T • dualRestrict (ρ O T (O.obj (op T))) q)
    have := congrArg val this
    rw [val_add, val_add, ← gres_τ] at this
    exact this
  have c₁ (p q : Lie O G T (O.obj (op T))) :
      Commute (gres G (pr₁ O T) p.val) (gres G (τ O T) q.val) := by
    have := (c₂ p q).map (gres G (swap O T))
    rwa [← gres_comp, ← gres_comp, swap_pr₂, swap_τ] at this
  have c₃ (p q : Lie O G T (O.obj (op T))) :
      Commute (gres G (τ O T) p.val) (gres G (τ O T) q.val) := by
    have := add_comm p q
    have := congrArg (fun z ↦ gres G (τ O T) z.val) this
    simp only [val_add, map_mul] at this
    exact this
  rw [← commutator_eq, ha, hb, commutatorElement_def, commutatorElement_def, mul_inv_rev,
    mul_inv_rev]
  set p := gres G (pr₁ O T) x.val
  set q := gres G (pr₂ O T) y.val
  set u' := gres G (τ O T) u.val
  set v' := gres G (τ O T) v.val
  have h₁ : Commute u' q := (c₂ y u).symm
  have h₂ : Commute u' v' := c₃ u v
  have h₃ : Commute v' p := (c₁ x v).symm
  calc p * u' * (q * v') * (u'⁻¹ * p⁻¹) * (v'⁻¹ * q⁻¹)
      = p * (u' * (q * v') * u'⁻¹) * p⁻¹ * (v'⁻¹ * q⁻¹) := by group
    _ = p * (q * v') * p⁻¹ * (v'⁻¹ * q⁻¹) := by
        rw [(h₁.mul_right h₂).eq, mul_inv_cancel_right]
    _ = p * q * (v' * p⁻¹ * v'⁻¹) * q⁻¹ := by group
    _ = p * q * p⁻¹ * q⁻¹ := by rw [(h₃.inv_right).eq, mul_inv_cancel_right]

/-- SGA 3 II 4.7.3 (ii). -/
theorem bracket_add_bracket_swap (x y : Lie O G T (O.obj (op T))) : ⁅x, y⁆ + ⁅y, x⁆ = 0 := by
  refine eq_of_gres_τ ?_
  have h := congrArg (gres G (swap O T)) (commutator_eq y x)
  rw [← gres_comp, swap_τ, map_commutatorElement, ← gres_comp, ← gres_comp, swap_pr₁, swap_pr₂] at h
  rw [val_add, map_mul, ← h, ← commutator_eq, ← commutatorElement_inv, inv_mul_cancel, val_zero,
    map_one]

theorem bracket_swap (x y : Lie O G T (O.obj (op T))) : -⁅x, y⁆ = ⁅y, x⁆ :=
  neg_eq_of_add_eq_zero_right (bracket_add_bracket_swap x y)

lemma add_bracket (x y z : Lie O G T (O.obj (op T))) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ :=
  (toLieModule O G).injective (by rw [bracket_def, map_add, LinearMap.add_apply]; rfl)

lemma bracket_add (x y z : Lie O G T (O.obj (op T))) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ :=
  (toLieModule O G).injective (by rw [bracket_def, map_add, map_add]; rfl)

lemma smul_bracket (a : O.obj (op T)) (x y : Lie O G T (O.obj (op T))) :
    ⁅a • x, y⁆ = a • ⁅x, y⁆ :=
  (toLieModule O G).injective (by rw [bracket_def, map_smul, LinearMap.smul_apply]; rfl)

lemma bracket_smul (a : O.obj (op T)) (x y : Lie O G T (O.obj (op T))) :
    ⁅x, a • y⁆ = a • ⁅x, y⁆ :=
  (toLieModule O G).injective (by rw [bracket_def, toLieModule_smul, map_smul]; rfl)

/-- If the adjoint action is trivial, the bracket is zero (SGA 3 II 4.7.2). -/
lemma bracket_eq_zero_of_comm (hG : ∀ (U : Cᵒᵖ) (a b : G.obj U), a * b = b * a)
    (x y : Lie O G T (O.obj (op T))) : ⁅x, y⁆ = 0 := by
  refine eq_of_gres_τ ?_
  rw [← commutator_eq, commutatorElement_def, hG _ (gres G (pr₁ O T) x.val), mul_inv_cancel_right,
    mul_inv_cancel, val_zero, map_one]

/-- The bracket is compatible with base change. -/
theorem dualRestrict_bracket (f : T' ⟶ T) (x y : Lie O G T (O.obj (op T))) :
    dualRestrict f ⁅x, y⁆ = ⁅dualRestrict f x, dualRestrict f y⁆ :=
  (toLieModule O G).injective ((adjointAction O G).mres_derive f x (toLieModule O G y))

/-- The bracket is functorial in the group (SGA 3 II 4.7.3 (i)). -/
theorem mapHom_bracket [ConditionE O (H ⋙ forget GrpCat)] [IsDualSplit O (lieModule O H)]
    (φ : G ⟶ H) (x y : Lie O G T (O.obj (op T))) : mapHom φ ⁅x, y⁆ = ⁅mapHom φ x, mapHom φ y⁆ := by
  refine eq_of_gres_τ ?_
  have n {A B : C} (f : A ⟶ B) (g : G.obj (op B)) :
      gres H f ((φ.app _).hom g) = (φ.app _).hom (gres G f g) :=
    (NatTrans.naturality_apply φ f.op g).symm
  rw [← commutator_eq, val_mapHom, val_mapHom, val_mapHom, n, n, n, ← map_commutatorElement,
    commutator_eq]

end Bracket

end Lie

namespace LinearAction

variable {O}
variable {G : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)]
variable {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)} [IsDualSplit O F]
variable (A : LinearAction G F) {T : C}

/-- The derivative of a linear action is a representation (SGA 3 II 4.8.2). -/
theorem derive_bracket (x y : Lie O G T (O.obj (op T))) :
    A.derive ⁅x, y⁆ = A.derive x ∘ₗ A.derive y - A.derive y ∘ₗ A.derive x := by
  ext f
  refine IsDualSplit.eq_of_smul_smul_eq O ?_
  have e₁ : pr₁ O T = toDual O (dproj O T) (s₁ O T) (s₁_mul_s₁ O) :=
    dual_hom_ext (by rw [toDual_ρ]; rfl) (by rw [res_toDual_t]; rfl)
  have e₂ : pr₂ O T = toDual O (dproj O T) (s₂ O T) (s₂_mul_s₂ O) :=
    dual_hom_ext (by rw [toDual_ρ, pr₂_ρ]) (by rw [res_toDual_t, res_pr₂_t])
  -- the actions of `x`, `y` and `[x, y]`
  have h₁ (z : F.obj (op T)) : A.act _ (gres G (pr₁ O T) x.val) (mres O F (dproj O T) z) =
      mres O F (dproj O T) z + s₁ O T • mres O F (dproj O T) (A.derive x z) := by
    rw [e₁]
    exact A.act_toDual x _ _ _ z
  have h₂ (z : F.obj (op T)) : A.act _ (gres G (pr₂ O T) y.val) (mres O F (dproj O T) z) =
      mres O F (dproj O T) z + s₂ O T • mres O F (dproj O T) (A.derive y z) := by
    rw [e₂]
    exact A.act_toDual y _ _ _ z
  have h₃ (z : F.obj (op T)) : A.act _ (gres G (τ O T) ⁅x, y⁆.val) (mres O F (dproj O T) z) =
      mres O F (dproj O T) z +
        (s₁ O T * s₂ O T) • mres O F (dproj O T) (A.derive ⁅x, y⁆ z) :=
    A.act_toDual ⁅x, y⁆ _ _ _ z
  have h := Lie.conj_eq x y
  rw [mul_inv_eq_iff_eq_mul] at h
  have h := congrArg (fun g ↦ A.act _ g (mres O F (dproj O T) f)) h
  simp only [act_mul, h₁, h₂, h₃, map_add, act_smul, smul_add, smul_smul] at h
  have k₁ : s₁ O T * (s₁ O T * s₂ O T) = 0 := by rw [← mul_assoc, s₁_mul_s₁, zero_mul]
  have k₂ : s₂ O T * (s₁ O T * s₂ O T) = 0 := by
    rw [mul_comm (s₁ O T), ← mul_assoc, s₂_mul_s₂, zero_mul]
  have k₃ : s₂ O T * s₁ O T = s₁ O T * s₂ O T := mul_comm _ _
  simp only [k₁, k₂, k₃, mul_zero, zero_smul, add_zero] at h
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub, smul_sub,
    eq_sub_iff_add_eq]
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_eq_zero, ← h]
  abel

end LinearAction

namespace Lie

variable {O}
variable {G : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)]
variable {T : C}

/-- The bracket acts on itself as a Lie algebra does. -/
theorem bracket_bracket (x y z : Lie O G T (O.obj (op T))) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  (toLieModule O G).injective
    (congr($((adjointAction O G).derive_bracket x y) (toLieModule O G z)))

/-- The Jacobi identity (SGA 3 II 4.8.1). -/
theorem jacobi (x y z : Lie O G T (O.obj (op T))) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  have h : ⁅z, ⁅x, y⁆⁆ = -(⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆) := by
    rw [← bracket_swap, bracket_bracket]
  have h' : ⁅y, ⁅z, x⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
    rw [← bracket_swap x z, eq_neg_iff_add_eq_zero, ← bracket_add, neg_add_cancel]
    have := bracket_add y (0 : Lie O G T (O.obj (op T))) 0
    rwa [add_zero, left_eq_add] at this
  rw [h, h']
  abel

end Lie

/-- A very good group functor (SGA 3 II 4.10): it satisfies (E), its Lie functor is a good module
and `[x, x] = 0`. -/
class VeryGoodGroup (G : Cᵒᵖ ⥤ GrpCat.{s}) : Prop where
  conditionE : ConditionE O (G ⋙ forget GrpCat)
  isDualSplit : IsDualSplit O (lieModule O G)
  bracket_self {T : C} (x : Lie O G T (O.obj (op T))) : ⁅x, x⁆ = 0

namespace VeryGoodGroup

attribute [instance] VeryGoodGroup.conditionE VeryGoodGroup.isDualSplit

variable {O}
variable (G : Cᵒᵖ ⥤ GrpCat.{s}) [VeryGoodGroup O G] {T : C}

noncomputable instance : LieRing (Lie O G T (O.obj (op T))) where
  add_lie := Lie.add_bracket
  lie_add := Lie.bracket_add
  lie_self := VeryGoodGroup.bracket_self
  leibniz_lie x y z := by rw [Lie.bracket_bracket]; abel

/-- The Lie algebra `Lie(G)(T)` over `O(T)`, for a very good group functor `G` (SGA 3 II 4.9,
4.10). -/
noncomputable instance : LieAlgebra (O.obj (op T)) (Lie O G T (O.obj (op T))) where
  lie_smul := Lie.bracket_smul

variable {G} in
/-- A homomorphism of very good group functors defines a homomorphism of Lie algebras. -/
noncomputable def mapLieHom {H : Cᵒᵖ ⥤ GrpCat.{s}} [VeryGoodGroup O H] (φ : G ⟶ H) :
    Lie O G T (O.obj (op T)) →ₗ⁅O.obj (op T)⁆ Lie O H T (O.obj (op T)) where
  __ := Lie.mapHomₗ φ
  map_lie' := Lie.mapHom_bracket φ _ _

/-- A subgroup of a very good group functor is very good if it satisfies the first two conditions
(SGA 3 II 4.10.1). -/
lemma of_injective {G' H : Cᵒᵖ ⥤ GrpCat.{s}} [VeryGoodGroup O H]
    [ConditionE O (G' ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G')] (φ : G' ⟶ H)
    (hφ : ∀ U, Function.Injective (φ.app U)) : VeryGoodGroup O G' where
  conditionE := inferInstance
  isDualSplit := inferInstance
  bracket_self x := Lie.mapHom_injective φ hφ (by
    rw [Lie.mapHom_bracket, VeryGoodGroup.bracket_self, map_zero])

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The derivative of a linear action of a very good group functor, as a homomorphism of Lie
algebras (SGA 3 II 4.8.2). -/
noncomputable def deriveLieHom {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}
    [IsDualSplit O F] (A : LinearAction G F) :
    Lie O G T (O.obj (op T)) →ₗ⁅O.obj (op T)⁆ Module.End (O.obj (op T)) (F.obj (op T)) where
  __ := A.derive
  map_lie' {x y} := A.derive_bracket x y

end VeryGoodGroup

end CategoryTheory
