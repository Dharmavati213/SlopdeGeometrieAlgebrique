/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Matrix.Basis
import SGA.Foundations.GroupScheme.LieBracket

/-!
# The Lie algebra of the units of an algebra; the general linear group

Let `C` be a category with a ring functor `O` and square-zero thickenings, and let `𝒜` be a presheaf
of `O`-algebras, not necessarily commutative.

* `OAlgebra O 𝒜`: the ring functor `𝒜` is an algebra over `O`.
* `OAlgebra.IsGood O 𝒜`: `𝒜` is a good `O`-module (SGA 3 II 4.4): it satisfies (E), and every
  element of `𝒜(I(T))` that vanishes on `T` is `t z` for a unique `z ∈ 𝒜(T)`.
* `unitsFunctor 𝒜`: the presheaf of groups of units of `𝒜`.
* `LieUnits.equiv`: `Lie(𝒜ˣ)(T) = 𝒜(T)`; a unit `1 + t X` corresponds to `X`.
* `LieUnits.equiv_bracket`: the bracket is `[X, Y] = XY - YX`; `LieUnits.equiv_Ad`: the adjoint
  action is `Ad(g) Y = g Y g⁻¹` (SGA 3 II 4.8). The group functor `𝒜ˣ` is very good (4.7, 4.10.1).
* `matrixRing O n`: the algebra of `n × n` matrices. It is good if `IsSplit O` holds, so the Lie
  algebra of `GL_n` is the algebra of matrices.

## References

* SGA 3, Exposé II, 4.5–4.8, 4.10.1.
-/

set_option linter.unusedSectionVars false

universe s w v u

open Opposite
open scoped commutatorElement

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) (𝒜 : Cᵒᵖ ⥤ RingCat.{s})

/-- The ring functor `𝒜` is an algebra over the ring functor `O`. -/
class OAlgebra where
  /-- The ring `𝒜(U)` is an algebra over `O(U)`. -/
  algebra (U : Cᵒᵖ) : Algebra (O.obj U) (𝒜.obj U)
  map_algebraMap {U V : Cᵒᵖ} (f : U ⟶ V) (a : O.obj U) :
    (𝒜.map f).hom (algebraMap (O.obj U) (𝒜.obj U) a) =
      algebraMap (O.obj V) (𝒜.obj V) ((O.map f).hom a)

attribute [instance_reducible, instance] OAlgebra.algebra

/-- The presheaf of groups of units of a presheaf of rings. -/
def unitsFunctor : Cᵒᵖ ⥤ GrpCat.{s} where
  obj U := GrpCat.of (𝒜.obj U)ˣ
  map f := GrpCat.ofHom (Units.map (𝒜.map f).hom.toMonoidHom)
  map_id U := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ Units.ext
    (congr(RingCat.Hom.hom $(𝒜.map_id U) (show (𝒜.obj U)ˣ from x).1))
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ Units.ext
    (congr(RingCat.Hom.hom $(𝒜.map_comp f g) (show (𝒜.obj _)ˣ from x).1))

namespace OAlgebra

/-- The restriction map of a presheaf of rings. -/
abbrev ares {T T' : C} (f : T' ⟶ T) : 𝒜.obj (op T) →+* 𝒜.obj (op T') := (𝒜.map f.op).hom

variable {T T' T'' : C}

lemma ares_id (x : 𝒜.obj (op T)) : ares 𝒜 (𝟙 T) x = x := by simp [ares]

lemma ares_comp (f' : T'' ⟶ T') (f : T' ⟶ T) (x : 𝒜.obj (op T)) :
    ares 𝒜 (f' ≫ f) x = ares 𝒜 f' (ares 𝒜 f x) := by simp [ares]

lemma ares_smul [OAlgebra O 𝒜] (f : T' ⟶ T) (a : O.obj (op T)) (x : 𝒜.obj (op T)) :
    ares 𝒜 f (a • x) = res O f a • ares 𝒜 f x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  exact OAlgebra.map_algebraMap f.op a

variable [SquareZero O]

/-- `𝒜` is a good `O`-module (SGA 3 II 4.4). -/
class IsGood [OAlgebra O 𝒜] : Prop where
  conditionE : ConditionE O (𝒜 ⋙ forget RingCat)
  eq_zero {T : C} {z : 𝒜.obj (op T)} (h : t O T • ares 𝒜 (ρ O T (O.obj (op T))) z = 0) : z = 0
  exists_eq {T : C} (y : 𝒜.obj (op (dual O T)))
    (hy : ares 𝒜 (zero O T (O.obj (op T))) y = 0) :
    ∃ z : 𝒜.obj (op T), t O T • ares 𝒜 (ρ O T (O.obj (op T))) z = y

attribute [instance] IsGood.conditionE

end OAlgebra

open OAlgebra

variable [SquareZero O] [OAlgebra O 𝒜]

/-- The units of an algebra that satisfies (E) satisfy (E). -/
instance conditionE_unitsFunctor [ConditionE O (𝒜 ⋙ forget RingCat)] :
    ConditionE O (unitsFunctor 𝒜 ⋙ forget GrpCat) where
  ext h₁ h₂ := Units.ext (ConditionE.ext (O := O) (X := 𝒜 ⋙ forget RingCat)
    (congrArg Units.val h₁) (congrArg Units.val h₂))
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    let a' : (𝒜.obj (op (I O T M)))ˣ := a
    let b' : (𝒜.obj (op (I O T N)))ˣ := b
    have h' : Units.map (ares 𝒜 (zero O T M)).toMonoidHom a' =
      Units.map (ares 𝒜 (zero O T N)).toMonoidHom b' := h
    have hi : ares 𝒜 (zero O T M) (a'⁻¹).1 = ares 𝒜 (zero O T N) (b'⁻¹).1 := by
      have := congrArg (fun u : (𝒜.obj (op T))ˣ ↦ (u⁻¹).1) h'
      exact this
    obtain ⟨x, hx₁, hx₂⟩ := ConditionE.exists_lift (O := O) (X := 𝒜 ⋙ forget RingCat)
      a'.1 b'.1 (congrArg Units.val h')
    obtain ⟨y, hy₁, hy₂⟩ := ConditionE.exists_lift (O := O) (X := 𝒜 ⋙ forget RingCat)
      (a'⁻¹).1 (b'⁻¹).1 hi
    let f₁ := ares 𝒜 (mapLin O (LinearMap.fst (O.obj (op T)) M N))
    let f₂ := ares 𝒜 (mapLin O (LinearMap.snd (O.obj (op T)) M N))
    let x' : 𝒜.obj (op (I O T (M × N))) := x
    let y' : 𝒜.obj (op (I O T (M × N))) := y
    have hx₁' : f₁ x' = a'.1 := hx₁
    have hx₂' : f₂ x' = b'.1 := hx₂
    have hy₁' : f₁ y' = (a'⁻¹).1 := hy₁
    have hy₂' : f₂ y' = (b'⁻¹).1 := hy₂
    have key {u : 𝒜.obj (op (I O T (M × N)))} (h₁ : f₁ u = 1) (h₂ : f₂ u = 1) : u = 1 :=
      ConditionE.ext (O := O) (X := 𝒜 ⋙ forget RingCat) (h₁.trans (map_one f₁).symm)
        (h₂.trans (map_one f₂).symm)
    have hxy : x' * y' = 1 := key (by rw [map_mul, hx₁', hy₁', Units.mul_inv])
      (by rw [map_mul, hx₂', hy₂', Units.mul_inv])
    have hyx : y' * x' = 1 := key (by rw [map_mul, hx₁', hy₁', Units.inv_mul])
      (by rw [map_mul, hx₂', hy₂', Units.inv_mul])
    exact ⟨(⟨x', y', hxy, hyx⟩ : (𝒜.obj (op (I O T (M × N))))ˣ), Units.ext hx₁', Units.ext hx₂'⟩

namespace LieUnits

variable {O 𝒜} [IsGood O 𝒜] {T T' : C}

/-- The element of `𝒜(I(T, M))` underlying an element of the Lie group. -/
def toRing {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
    (x : Lie O (unitsFunctor 𝒜) T M) : 𝒜.obj (op (I O T M)) :=
  (show (𝒜.obj (op (I O T M)))ˣ from x.val).1

lemma toRing_injective {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] :
    Function.Injective (toRing (O := O) (𝒜 := 𝒜) (T := T) (M := M)) :=
  fun _ _ h ↦ Lie.ext (Units.ext h)

lemma toRing_add (x y : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    toRing (x + y) = toRing x * toRing y := rfl

lemma ares_zero_toRing (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    ares 𝒜 (zero O T (O.obj (op T))) (toRing x) = 1 :=
  congrArg Units.val x.res_zero_val

lemma eq_of_smul_eq {z z' : 𝒜.obj (op T)} (h : t O T • ares 𝒜 (ρ O T (O.obj (op T))) z =
    t O T • ares 𝒜 (ρ O T (O.obj (op T))) z') : z = z' := by
  refine sub_eq_zero.mp (IsGood.eq_zero (O := O) ?_)
  rw [map_sub, smul_sub, h, sub_self]

lemma exists_toRing_eq (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) : ∃ z : 𝒜.obj (op T),
    toRing x = 1 + t O T • ares 𝒜 (ρ O T (O.obj (op T))) z := by
  obtain ⟨z, hz⟩ := IsGood.exists_eq (O := O) (toRing x - 1) (by
    rw [map_sub, ares_zero_toRing, map_one, sub_self])
  exact ⟨z, by rw [hz]; abel⟩

/-- The element `X` such that `x = 1 + t X`. -/
noncomputable def fun' (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) : 𝒜.obj (op T) :=
  (exists_toRing_eq x).choose

lemma toRing_eq (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    toRing x = 1 + t O T • ares 𝒜 (ρ O T (O.obj (op T))) (fun' x) :=
  (exists_toRing_eq x).choose_spec

lemma fun'_eq {x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))} {z : 𝒜.obj (op T)}
    (h : toRing x = 1 + t O T • ares 𝒜 (ρ O T (O.obj (op T))) z) : fun' x = z := by
  rw [toRing_eq] at h
  exact eq_of_smul_eq (add_left_cancel h)

/-- The unit `1 + x X` of `𝒜(T')`, for a function `x` with square zero on `T'`. -/
lemma ares_toDual (X : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) (h : T' ⟶ T)
    (x : O.obj (op T')) (hx : x * x = 0) :
    ares 𝒜 (toDual O h x hx) (toRing X) = 1 + x • ares 𝒜 h (fun' X) := by
  rw [toRing_eq, map_add, map_one, ares_smul O 𝒜, res_toDual_t, ← ares_comp, toDual_ρ]

lemma fun'_add (x y : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    fun' (x + y) = fun' x + fun' y := fun'_eq (by
  rw [toRing_add, toRing_eq x, toRing_eq y, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
    smul_mul_smul_comm, t_mul_t, zero_smul, add_zero, map_add, smul_add, add_assoc])

lemma fun'_smul (a : O.obj (op T)) (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    fun' (a • x) = a • fun' x := fun'_eq (by
  have h : toRing (a • x) = ares 𝒜 (scale O a) (toRing x) := rfl
  rw [h, toRing_eq x, map_add, map_one, ares_smul O 𝒜, res_scale_t, ← ares_comp, scale_ρ,
    ares_smul O 𝒜, smul_smul, mul_comm])

lemma fun'_surjective : Function.Surjective (fun' (O := O) (𝒜 := 𝒜) (T := T)) := by
  intro z
  let d := t O T • ares 𝒜 (ρ O T (O.obj (op T))) z
  have hd : d * d = 0 := by
    change (t O T • _) * (t O T • _) = 0
    rw [smul_mul_smul_comm, t_mul_t, zero_smul]
  let u : (𝒜.obj (op (dual O T)))ˣ := ⟨1 + d, 1 - d,
    by rw [add_mul, one_mul, mul_sub, mul_one, hd, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hd, add_zero, add_sub_cancel_right]⟩
  refine ⟨Lie.mk (G := unitsFunctor 𝒜) u (Units.ext ?_), fun'_eq rfl⟩
  change ares 𝒜 (zero O T _) (1 + d) = 1
  rw [map_add, map_one, ares_smul O 𝒜, res_zero_t, zero_smul, add_zero]

/-- `Lie(𝒜ˣ)(T) = 𝒜(T)`: the unit `1 + t X` corresponds to `X` (SGA 3 II 4.5). -/
noncomputable def equiv : Lie O (unitsFunctor 𝒜) T (O.obj (op T)) ≃ₗ[O.obj (op T)] 𝒜.obj (op T) :=
  .ofBijective
    { toFun := fun'
      map_add' := fun'_add
      map_smul' := fun'_smul }
    ⟨fun x y h ↦ toRing_injective (by
      have : fun' x = fun' y := h
      rw [toRing_eq, toRing_eq, this]), fun'_surjective⟩

lemma equiv_apply (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) : equiv x = fun' x := rfl

/-- The defining formula `x = 1 + t X`. -/
lemma toRing_eq_equiv (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    toRing x = 1 + t O T • ares 𝒜 (ρ O T (O.obj (op T))) (equiv x) := toRing_eq x

/-- The identification of `Lie(𝒜ˣ)` with `𝒜` is compatible with base change. -/
lemma equiv_dualRestrict (f : T' ⟶ T) (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    equiv (Lie.dualRestrict f x) = ares 𝒜 f (equiv x) := fun'_eq (by
  have h : toRing (Lie.dualRestrict f x) = ares 𝒜 (dualMap O f) (toRing x) := rfl
  rw [h, toRing_eq x, map_add, map_one, ares_smul O 𝒜, res_dualMap_t, ← ares_comp, ← ares_comp,
    dualMap_ρ]
  rfl)

/-- The Lie functor of the units of a good algebra is a good module. -/
instance : IsDualSplit O (lieModule O (unitsFunctor 𝒜)) where
  eq_zero {T z} h := by
    obtain ⟨z, rfl⟩ := (toLieModule O (unitsFunctor 𝒜)).surjective z
    have hz : t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z = 0 :=
      (toLieModule O (unitsFunctor 𝒜)).injective h
    have := congrArg (equiv (O := O) (𝒜 := 𝒜) (T := dual O T)) hz
    rw [map_smul, map_zero, equiv_dualRestrict] at this
    have hz' := IsGood.eq_zero (O := O) this
    rw [(LinearEquiv.map_eq_zero_iff (equiv (O := O) (𝒜 := 𝒜) (T := T))).mp hz', map_zero]
  exists_eq {T y} hy := by
    obtain ⟨y, rfl⟩ := (toLieModule O (unitsFunctor 𝒜)).surjective y
    have h₀ : Lie.dualRestrict (zero O T (O.obj (op T))) y = 0 :=
      (toLieModule O (unitsFunctor 𝒜)).injective hy
    have h₁ := congrArg (equiv (O := O) (𝒜 := 𝒜) (T := T)) h₀
    rw [equiv_dualRestrict, map_zero] at h₁
    obtain ⟨z, hz⟩ := IsGood.exists_eq (O := O) _ h₁
    refine ⟨toLieModule O (unitsFunctor 𝒜) (equiv.symm z), ?_⟩
    change toLieModule O (unitsFunctor 𝒜) (t O T • Lie.dualRestrict
      (ρ O T (O.obj (op T))) ((equiv (O := O) (𝒜 := 𝒜) (T := T)).symm z)) = _
    refine congrArg _ ((equiv (O := O) (𝒜 := 𝒜) (T := dual O T)).injective ?_)
    rw [map_smul, equiv_dualRestrict, LinearEquiv.apply_symm_apply, hz]

/-- The adjoint action is conjugation (SGA 3 II 4.8). -/
theorem equiv_Ad (g : (𝒜.obj (op T))ˣ) (x : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    equiv (Lie.Ad O (unitsFunctor 𝒜) T _ g x) = g.1 * equiv x * (g⁻¹).1 := fun'_eq (by
  have h : toRing (Lie.Ad O (unitsFunctor 𝒜) T _ g x) =
      ares 𝒜 (ρ O T _) g.1 * toRing x * ares 𝒜 (ρ O T _) (g⁻¹).1 := rfl
  rw [h, toRing_eq x, mul_add, add_mul, mul_one, ← map_mul, Units.mul_inv, map_one, equiv_apply,
    map_mul, map_mul, mul_smul_comm, smul_mul_assoc])

/-- The bracket is `[X, Y] = XY - YX` (SGA 3 II 4.8). -/
theorem equiv_bracket (x y : Lie O (unitsFunctor 𝒜) T (O.obj (op T))) :
    equiv ⁅x, y⁆ = equiv x * equiv y - equiv y * equiv x := by
  have e₁ : pr₁ O T = toDual O (dproj O T) (s₁ O T) (s₁_mul_s₁ O) :=
    dual_hom_ext (by rw [toDual_ρ]; rfl) (by rw [res_toDual_t]; rfl)
  have e₂ : pr₂ O T = toDual O (dproj O T) (s₂ O T) (s₂_mul_s₂ O) :=
    dual_hom_ext (by rw [toDual_ρ, pr₂_ρ]) (by rw [res_toDual_t, res_pr₂_t])
  have h := Lie.conj_eq x y
  rw [mul_inv_eq_iff_eq_mul] at h
  have h' : ares 𝒜 (pr₁ O T) (toRing x) * ares 𝒜 (pr₂ O T) (toRing y) =
      ares 𝒜 (τ O T) (toRing ⁅x, y⁆) * ares 𝒜 (pr₂ O T) (toRing y) *
        ares 𝒜 (pr₁ O T) (toRing x) := congrArg Units.val h
  rw [e₁, e₂, τ, ares_toDual, ares_toDual, ares_toDual] at h'
  change _ = (1 + _ • ares 𝒜 _ (equiv ⁅x, y⁆)) * _ * _ at h'
  set X := ares 𝒜 (dproj O T) (fun' x) with hX
  set Y := ares 𝒜 (dproj O T) (fun' y) with hY
  set Z := ares 𝒜 (dproj O T) (equiv ⁅x, y⁆) with hZ
  have k₃ : s₁ O T * s₂ O T * s₂ O T = 0 := by rw [mul_assoc, s₂_mul_s₂, mul_zero]
  have k₄ : s₁ O T * s₂ O T * s₁ O T = 0 := by
    rw [mul_comm, ← mul_assoc, s₁_mul_s₁, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, k₃, k₄, zero_smul, add_zero]
    at h'
  have k' : (s₁ O T * s₂ O T) • (X * Y) = (s₁ O T * s₂ O T) • (Y * X + Z) := by
    rw [smul_add, ← sub_eq_zero]
    rw [← sub_eq_zero, mul_comm (s₂ O T)] at h'
    rw [← h']
    abel
  rw [hX, hY, hZ, ← map_mul, ← map_mul, ← map_add] at k'
  have q (c : 𝒜.obj (op T)) : (s₁ O T * s₂ O T) • ares 𝒜 (dproj O T) c =
      t O (dual O T) • ares 𝒜 (ρ O (dual O T) (O.obj (op (dual O T))))
        (t O T • ares 𝒜 (ρ O T (O.obj (op T))) c) := by
    rw [ares_smul O 𝒜, smul_smul, ← ares_comp, mul_comm]
    rfl
  rw [q, q] at k'
  have k := eq_of_smul_eq (eq_of_smul_eq k')
  exact (sub_eq_of_eq_add' k).symm

/-- The units of a good algebra form a very good group functor (SGA 3 II 4.7, 4.10.1). -/
instance : VeryGoodGroup O (unitsFunctor 𝒜) where
  conditionE := inferInstance
  isDualSplit := inferInstance
  bracket_self x := equiv.injective (by rw [equiv_bracket, sub_self, map_zero])

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `Lie(𝒜ˣ)(T) = 𝒜(T)` as Lie algebras (SGA 3 II 4.8). -/
noncomputable def lieEquiv :
    Lie O (unitsFunctor 𝒜) T (O.obj (op T)) ≃ₗ⁅O.obj (op T)⁆ 𝒜.obj (op T) where
  __ := equiv
  map_lie' {x y} := equiv_bracket x y

end LieUnits

section Matrix

variable (n : Type) [Fintype n] [DecidableEq n]

/-- The presheaf of rings of `n × n` matrices with entries in `O`. -/
def matrixRing : Cᵒᵖ ⥤ RingCat.{w} where
  obj U := RingCat.of (Matrix n n (O.obj U))
  map f := RingCat.ofHom ((O.map f).hom.mapMatrix)
  map_id U := by
    ext x i j
    change (O.map (𝟙 U)).hom (x i j) = x i j
    rw [O.map_id]
    rfl
  map_comp f g := by
    ext x i j
    change (O.map (f ≫ g)).hom (x i j) = (O.map g).hom ((O.map f).hom (x i j))
    rw [O.map_comp]
    rfl

instance : OAlgebra O (matrixRing O n) where
  algebra U := inferInstanceAs (Algebra (O.obj U) (Matrix n n (O.obj U)))
  map_algebraMap {U V} f a := by
    change (algebraMap (O.obj U) (Matrix n n (O.obj U)) a).map (O.map f).hom =
      algebraMap (O.obj V) (Matrix n n (O.obj V)) ((O.map f).hom a)
    ext i j
    simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs
    · rfl
    · exact map_zero _

variable [IsSplit O]

lemma SquareZero.eq_of_coord_eq {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
    [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] {a a' : O.obj (op T)} {m m' : M}
    (h : res O (ρ O T M) a + coord T M m = res O (ρ O T M) a' + coord T M m') :
    a = a' ∧ m = m' := by
  have := (IsSplit.bijective (O := O) T M).1 (a₁ := (a, m)) (a₂ := (a', m')) h
  exact ⟨congr(($this).1), congr(($this).2)⟩

/-- The ring functor `O` satisfies (E). -/
instance conditionE_ring : ConditionE O (O ⋙ forget CommRingCat) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    obtain ⟨⟨a, m, n⟩, rfl⟩ := (IsSplit.bijective (O := O) T (M × N)).2 x
    obtain ⟨⟨a', m', n'⟩, rfl⟩ := (IsSplit.bijective (O := O) T (M × N)).2 y
    change res O (mapLin O _) _ = res O (mapLin O _) _ at h₁
    change res O (mapLin O _) _ = res O (mapLin O _) _ at h₂
    rw [map_add, map_add, res_mapLin_ρ, res_mapLin_ρ, res_mapLin_coord, res_mapLin_coord] at h₁ h₂
    obtain ⟨ha, hm⟩ := eq_of_coord_eq O h₁
    obtain ⟨-, hn⟩ := eq_of_coord_eq O h₂
    have hm' : m = m' := hm
    have hn' : n = n' := hn
    have ha' : a = a' := ha
    rw [ha', hm', hn']
  exists_lift {T M N _ _ _ _ _ _ _ _} x y h := by
    obtain ⟨⟨a, m⟩, rfl⟩ := (IsSplit.bijective (O := O) T M).2 x
    obtain ⟨⟨b, n⟩, rfl⟩ := (IsSplit.bijective (O := O) T N).2 y
    change res O (zero O T M) _ = res O (zero O T N) _ at h
    rw [map_add, map_add, res_zero_ρ, res_zero_ρ, res_zero_coord, res_zero_coord, add_zero,
      add_zero] at h
    subst h
    refine ⟨res O (ρ O T (M × N)) a + coord T (M × N) (m, n), ?_, ?_⟩
    · change res O (mapLin O _) _ = _
      rw [map_add, res_mapLin_ρ, res_mapLin_coord]
      rfl
    · change res O (mapLin O _) _ = _
      rw [map_add, res_mapLin_ρ, res_mapLin_coord]
      rfl

/-- The algebra of matrices is good. -/
instance : IsGood O (matrixRing O n) where
  conditionE :=
    { ext := fun {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ ↦ Matrix.ext fun i j ↦
        ConditionE.ext (O := O) (X := O ⋙ forget CommRingCat)
          (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j)
      exists_lift := fun {T M N _ _ _ _ _ _ _ _} x y h ↦ by
        have hij (i j : n) := ConditionE.exists_lift (O := O) (X := O ⋙ forget CommRingCat)
          (show O.obj (op (I O T M)) from x i j) (show O.obj (op (I O T N)) from y i j)
          (congrFun (congrFun h i) j)
        choose z hz₁ hz₂ using hij
        exact ⟨(Matrix.of z : Matrix n n (O.obj (op (I O T (M × N))))),
          Matrix.ext hz₁, Matrix.ext hz₂⟩ }
  eq_zero {T z} h := by
    refine Matrix.ext fun i j ↦ ?_
    have hij : t O T * res O (ρ O T (O.obj (op T))) (z i j) = 0 := congrFun (congrFun h i) j
    have := eq_of_coord_eq O (T := T) (M := O.obj (op T)) (a := 0) (a' := 0) (m := z i j) (m' := 0)
      (by rw [coord_eq, mul_comm, hij, coord_eq, map_zero, zero_mul])
    exact this.2
  exists_eq {T y} hy := by
    have hij (i j : n) : ∃ z : O.obj (op T),
        t O T * res O (ρ O T (O.obj (op T))) z = y i j := by
      obtain ⟨⟨a, m⟩, h⟩ := (IsSplit.bijective (O := O) T (O.obj (op T))).2 (y i j)
      have h₀ : res O (zero O T (O.obj (op T))) (y i j) = 0 := congrFun (congrFun hy i) j
      change res O (ρ O T _) a + coord T _ m = y i j at h
      rw [← h, map_add, res_zero_ρ, res_zero_coord, add_zero] at h₀
      rw [h₀, map_zero, zero_add, coord_eq, mul_comm] at h
      exact ⟨m, h⟩
    choose z hz using hij
    exact ⟨(Matrix.of z : Matrix n n (O.obj (op T))), Matrix.ext hz⟩

end Matrix

end CategoryTheory
