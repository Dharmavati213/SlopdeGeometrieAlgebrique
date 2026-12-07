/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.Tactic.LinearCombination
import SGA.Foundations.GroupScheme.AffineGroupModule
import SGA.Foundations.GroupScheme.InvariantDerivation
import SGA.Foundations.GroupScheme.LieBracket

/-!
# The Lie algebra of an affine group

Let `A` be a commutative Hopf algebra over `R`. Let `C` be a category with a ring functor `O` with
values in `R`-algebras, with square-zero thickenings. The group functor of `A` is `T ↦ Hom(A,
O(T))` (homomorphisms of `R`-algebras), with the convolution product.

* `affinePoints O R A`: this group functor.
* `AffineLie.pointDerivation x`, for `x ∈ Lie(G)(T)`: the derivation `D_x : A → O(T)` at the unit.
  The homomorphism of `x` is `a ↦ ε(a) + D_x(a) t`.
* `AffineLie.lieEquiv`: the map `x ↦ D_x` is an isomorphism of `O(T)`-modules from `Lie(G)(T)` to
  the derivations at the unit with values in `O(T)`.
* `AffineLie.pointDerivation_bracket`: `D_{[x, y]} = D_x * D_y - D_y * D_x`, with convolution
  products.
* `AffineLie.lieEquivInvariant`: if `O(T) = R`, the map `x ↦ -d_x` to the right invariant
  derivations of `A` is bijective, and it respects sums, multiples by `R` and brackets (SGA 3 II
  4.11).

The case of schemes is in `SGA.Foundations.GroupScheme.LieAffineScheme`.

## References

* SGA 3, Exposé II, 4.11.
-/

set_option linter.unusedSectionVars false

universe w v u

open Opposite WithConv

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C]

/-- The ring functor `O` has values in algebras over `R`. -/
class OverRing (R : Type w) [CommRing R] (O : Cᵒᵖ ⥤ CommRingCat.{w}) where
  /-- The ring `O(U)` is an algebra over `R`. -/
  algebra (U : Cᵒᵖ) : Algebra R (O.obj U)
  map_algebraMap {U V : Cᵒᵖ} (f : U ⟶ V) (r : R) :
    (O.map f).hom (algebraMap R (O.obj U) r) = algebraMap R (O.obj V) r

attribute [instance_reducible, instance] OverRing.algebra

variable (R A : Type w) [CommRing R] [CommRing A] [HopfAlgebra R A]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w}) [OverRing R O]

/-- The restriction of functions, as a homomorphism of `R`-algebras. -/
def OverRing.map {U V : Cᵒᵖ} (f : U ⟶ V) : O.obj U →ₐ[R] O.obj V where
  __ := (O.map f).hom
  commutes' := OverRing.map_algebraMap f

/-- The group functor `T ↦ Hom(A, O(T))` of a Hopf algebra `A`. -/
noncomputable def affinePoints : Cᵒᵖ ⥤ GrpCat.{w} where
  obj U := @GrpCat.of (WithConv (A →ₐ[R] O.obj U)) (AffOver.pointsGroup R A (O.obj U))
  map {U V} f := @GrpCat.ofHom _ _ (AffOver.pointsGroup R A (O.obj U))
    (AffOver.pointsGroup R A (O.obj V))
    { toFun g := toConv ((OverRing.map R O f).comp g.ofConv)
      map_one' := congrArg toConv (AlgHom.ext fun _ ↦ (OverRing.map R O f).commutes _)
      map_mul' g h := congrArg toConv (AlgHom.comp_convMul_distrib (OverRing.map R O f) g h) }
  map_id U := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ congrArg toConv
    (AlgHom.ext fun a ↦ congr(($(O.map_id U)).hom
      ((show WithConv (A →ₐ[R] O.obj U) from x).ofConv a)))
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ congrArg toConv
    (AlgHom.ext fun a ↦ congr(($(O.map_comp f g)).hom
      ((show WithConv (A →ₐ[R] O.obj _) from x).ofConv a)))

namespace AffineLie

variable {R A O} {T T' : C}

/-- The restriction of functions, as a homomorphism of `R`-algebras. -/
def resAlgHom (f : T' ⟶ T) : O.obj (op T) →ₐ[R] O.obj (op T') := OverRing.map R O f.op

@[simp]
lemma resAlgHom_apply (f : T' ⟶ T) (a : O.obj (op T)) :
    resAlgHom (R := R) f a = res O f a := rfl

lemma res_algebraMap (f : T' ⟶ T) (r : R) :
    res O f (algebraMap R (O.obj (op T)) r) = algebraMap R (O.obj (op T')) r :=
  OverRing.map_algebraMap f.op r

/-- The homomorphism of algebras of a point. -/
def ringMap (φ : (affinePoints R A O).obj (op T)) : A →ₐ[R] O.obj (op T) :=
  (show WithConv (A →ₐ[R] O.obj (op T)) from φ).ofConv

lemma ringMap_injective : Function.Injective (ringMap (R := R) (A := A) (O := O) (T := T)) :=
  fun _ _ h ↦ WithConv.ofConv_injective h

/-- The point of a homomorphism of algebras. -/
def ofRingMap (f : A →ₐ[R] O.obj (op T)) : (affinePoints R A O).obj (op T) := toConv f

@[simp]
lemma ringMap_ofRingMap (f : A →ₐ[R] O.obj (op T)) : ringMap (ofRingMap f) = f := rfl

lemma ringMap_gres (f : T' ⟶ T) (φ : (affinePoints R A O).obj (op T)) (a : A) :
    ringMap (gres (affinePoints R A O) f φ) a = res O f (ringMap φ a) := rfl

/-- The unit point corresponds to the counit. -/
lemma ringMap_one (a : A) : ringMap (1 : (affinePoints R A O).obj (op T)) a =
    algebraMap R _ (Coalgebra.counit (R := R) a) := rfl

/-- The product of points corresponds to the convolution product. -/
lemma ringMap_mul (φ ψ : (affinePoints R A O).obj (op T)) :
    toConv (ringMap (φ * ψ)).toLinearMap =
      toConv (ringMap φ).toLinearMap * toConv (ringMap ψ).toLinearMap :=
  AlgHom.toLinearMap_convMul (show WithConv (A →ₐ[R] O.obj (op T)) from φ)
    (show WithConv (A →ₐ[R] O.obj (op T)) from ψ)

variable [SquareZero O] [IsSplit O]

lemma exists_val_eq (x : Lie O (affinePoints R A O) T (O.obj (op T))) (a : A) :
    ∃ d : O.obj (op T), ringMap x.val a =
      algebraMap R _ (Coalgebra.counit (R := R) a) + coord T (O.obj (op T)) d := by
  obtain ⟨⟨b, d⟩, h⟩ := (IsSplit.bijective (O := O) T (O.obj (op T))).2 (ringMap x.val a)
  change res O (ρ O T (O.obj (op T))) b + coord T (O.obj (op T)) d = ringMap x.val a at h
  have h₀ := congrArg (res O (zero O T (O.obj (op T)))) h
  rw [map_add, res_zero_ρ, res_zero_coord, add_zero, ← ringMap_gres, x.res_zero_val,
    ringMap_one] at h₀
  exact ⟨d, by rw [← h, h₀, res_algebraMap]⟩

/-- The value `D_x(a)` of the derivation at the unit defined by `x ∈ Lie(G)(T)`. -/
noncomputable def pointDerivationFun (x : Lie O (affinePoints R A O) T (O.obj (op T))) (a : A) :
    O.obj (op T) := (exists_val_eq x a).choose

lemma ringMap_val (x : Lie O (affinePoints R A O) T (O.obj (op T))) (a : A) :
    ringMap x.val a = algebraMap R _ (Coalgebra.counit (R := R) a) +
      coord T (O.obj (op T)) (pointDerivationFun x a) :=
  (exists_val_eq x a).choose_spec

lemma coord_injective : Function.Injective (coord (O := O) T (O.obj (op T))) := by
  intro a b h
  have := (IsSplit.bijective (O := O) T (O.obj (op T))).1 (a₁ := (0, a)) (a₂ := (0, b))
    (by simpa using h)
  exact congr(($this).2)

lemma pointDerivationFun_eq {x : Lie O (affinePoints R A O) T (O.obj (op T))} {a : A}
    {d : O.obj (op T)} (h : ringMap x.val a =
      algebraMap R _ (Coalgebra.counit (R := R) a) + coord T (O.obj (op T)) d) :
    pointDerivationFun x a = d := by
  rw [ringMap_val] at h
  exact coord_injective (add_left_cancel h)

lemma coord_algebraMap_mul (r : R) (d : O.obj (op T)) :
    coord T (O.obj (op T)) (algebraMap R (O.obj (op T)) r * d) =
      algebraMap R (O.obj (op (dual O T))) r * coord T (O.obj (op T)) d := by
  rw [← smul_eq_mul, coord_smul, res_algebraMap]

/-- The derivation `D_x : A → O(T)` at the unit defined by `x ∈ Lie(G)(T)`: the homomorphism of
`x` is `a ↦ ε(a) + D_x(a) t`. -/
noncomputable def pointDerivation (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    pointDerivations R A (O.obj (op T)) :=
  ⟨{ toFun := pointDerivationFun x
     map_add' := fun a b ↦ pointDerivationFun_eq (by
       rw [map_add, ringMap_val, ringMap_val, map_add, map_add, map_add]
       abel)
     map_smul' := fun r a ↦ pointDerivationFun_eq (by
       rw [map_smul, ringMap_val, RingHom.id_apply, map_smul, Algebra.smul_def r (_ + _), mul_add,
         smul_eq_mul, map_mul, Algebra.smul_def r (pointDerivationFun x a),
         coord_algebraMap_mul]) },
   fun a b ↦ pointDerivationFun_eq (by
     change _ = _ + coord T _ (_ * pointDerivationFun x b + _ * pointDerivationFun x a)
     rw [map_mul, ringMap_val, ringMap_val, Bialgebra.counit_mul, map_mul, map_add,
       coord_algebraMap_mul, coord_algebraMap_mul, mul_add, add_mul, add_mul, coord_mul_coord]
     ring)⟩

lemma ringMap_val_eq (x : Lie O (affinePoints R A O) T (O.obj (op T))) (a : A) :
    ringMap x.val a = algebraMap R _ (Coalgebra.counit (R := R) a) +
      res O (ρ O T (O.obj (op T))) ((pointDerivation x).1 a) * t O T := by
  rw [ringMap_val, coord_eq]
  rfl

/-- For a function `s` with square zero on `T'`, the point of `G` on `T'` defined by `x` is
`a ↦ ε(a) + D_x(a) s`. -/
lemma ringMap_toDual (x : Lie O (affinePoints R A O) T (O.obj (op T))) (h : T' ⟶ T)
    (s : O.obj (op T')) (hs : s * s = 0) (a : A) :
    ringMap (gres (affinePoints R A O) (toDual O h s hs) x.val) a =
      algebraMap R _ (Coalgebra.counit (R := R) a) + res O h ((pointDerivation x).1 a) * s := by
  rw [ringMap_gres, ringMap_val_eq, map_add, map_mul, res_algebraMap, res_toDual_t, ← res_comp,
    toDual_ρ]

/-- A derivation `D : A → O(T)`, followed by the restriction to `T'`, as an element of the
convolution ring. -/
def conv (h : T' ⟶ T) (D : A →ₗ[R] O.obj (op T)) : WithConv (A →ₗ[R] O.obj (op T')) :=
  toConv ((resAlgHom h).toLinearMap ∘ₗ D)

lemma conv_mul (h : T' ⟶ T) (D E : A →ₗ[R] O.obj (op T)) :
    conv h D * conv h E = conv h (toConv D * toConv E).ofConv :=
  WithConv.ofConv_injective
    (LinearMap.algHom_comp_convMul_distrib (resAlgHom h) (toConv D) (toConv E)).symm

/-- The point defined by `x` and a function `s` with square zero, in the convolution ring. -/
lemma toConv_ringMap_toDual (x : Lie O (affinePoints R A O) T (O.obj (op T))) (h : T' ⟶ T)
    (s : O.obj (op T')) (hs : s * s = 0) :
    toConv (ringMap (gres (affinePoints R A O) (toDual O h s hs) x.val)).toLinearMap =
      1 + s • conv h (pointDerivation x).1 := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
  refine (ringMap_toDual x h s hs a).trans ?_
  rw [mul_comm]
  rfl

lemma toConv_ringMap_val (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    toConv (ringMap x.val).toLinearMap =
      1 + t O T • conv (ρ O T (O.obj (op T))) (pointDerivation x).1 := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
  refine (ringMap_val_eq x a).trans ?_
  rw [mul_comm]
  rfl

section Equiv

lemma pointDerivation_injective :
    Function.Injective (pointDerivation (R := R) (A := A) (O := O) (T := T)) :=
  fun x y h ↦ Lie.ext (ringMap_injective
    (AlgHom.ext fun a ↦ by rw [ringMap_val_eq, ringMap_val_eq, h]))

lemma pointDerivation_surjective :
    Function.Surjective (pointDerivation (R := R) (A := A) (O := O) (T := T)) := by
  intro D
  let f : A →ₐ[R] O.obj (op (dual O T)) :=
    AlgHom.ofLinearMap (Algebra.linearMap R _ ∘ₗ Coalgebra.counit +
      t O T • ((resAlgHom (ρ O T (O.obj (op T)))).toLinearMap ∘ₗ D.1)) (by
      have h1 : D.1 1 = 0 := by
        have := D.2 1 1
        rw [Bialgebra.counit_one, map_one, one_mul, one_mul] at this
        exact left_eq_add.mp this
      simp [h1]) (fun a b ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, D.2 a b,
        Bialgebra.counit_mul, Algebra.linearMap_apply, map_mul, map_add, AlgHom.toLinearMap_apply,
        AlgHom.commutes, smul_eq_mul]
      have h := t_mul_t O (T := T)
      linear_combination (-(resAlgHom (R := R) (ρ O T (O.obj (op T))) (D.1 a)) *
        resAlgHom (R := R) (ρ O T (O.obj (op T))) (D.1 b)) * h)
  have hf (a : A) : f a = algebraMap R _ (Coalgebra.counit (R := R) a) +
      coord T (O.obj (op T)) (D.1 a) := by
    rw [coord_eq, mul_comm]
    rfl
  have hz : gres (affinePoints R A O) (zero O T (O.obj (op T))) (ofRingMap f) = 1 := by
    refine ringMap_injective (AlgHom.ext fun a ↦ ?_)
    rw [ringMap_gres, ringMap_one, ringMap_ofRingMap, hf, map_add, res_zero_coord, add_zero,
      res_algebraMap]
  exact ⟨Lie.mk (ofRingMap f) hz, Subtype.ext (LinearMap.ext fun a ↦ pointDerivationFun_eq (hf a))⟩

lemma pointDerivation_add (x y : Lie O (affinePoints R A O) T (O.obj (op T))) :
    pointDerivation (x + y) = pointDerivation x + pointDerivation y := by
  have hm := ringMap_mul x.val y.val
  have hxy := toConv_ringMap_val (x + y)
  rw [Lie.val_add] at hxy
  have h := hxy.symm.trans hm
  rw [toConv_ringMap_val, toConv_ringMap_val, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    smul_mul_smul_comm, t_mul_t, zero_smul, add_zero, add_assoc, add_right_inj] at h
  refine Subtype.ext (LinearMap.ext fun a ↦ coord_injective ?_)
  have ha := congr(($h).ofConv a)
  rw [coord_eq, coord_eq, mul_comm, mul_comm (res _ _ _)]
  refine ha.trans ?_
  change t O T * res O (ρ O T _) ((pointDerivation y).1 a) +
    t O T * res O (ρ O T _) ((pointDerivation x).1 a) =
    t O T * res O (ρ O T _) ((pointDerivation x).1 a + (pointDerivation y).1 a)
  rw [map_add, mul_add, add_comm]

variable [ConditionE O (affinePoints R A O ⋙ forget GrpCat)]

lemma pointDerivation_smul (c : O.obj (op T)) (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    pointDerivation (c • x) = c • pointDerivation x := by
  refine Subtype.ext (LinearMap.ext fun a ↦ pointDerivationFun_eq ?_)
  change _ = _ + coord T _ (c * (pointDerivation x).1 a)
  rw [Lie.val_smul, ringMap_gres, ringMap_val_eq, map_add, res_algebraMap, map_mul, ← res_comp,
    scale_ρ, res_scale_t, coord_eq, map_mul]
  ring

/-- The linear map `x ↦ D_x`. -/
noncomputable def pointDerivationₗ :
    Lie O (affinePoints R A O) T (O.obj (op T)) →ₗ[O.obj (op T)]
      pointDerivations R A (O.obj (op T)) where
  toFun x := pointDerivation x
  map_add' x y := pointDerivation_add x y
  map_smul' c x := pointDerivation_smul c x

/-- `x ↦ D_x` is an isomorphism of `O(T)`-modules from `Lie(G)(T)` to the derivations at the unit
with values in `O(T)`. -/
noncomputable def lieEquiv :
    Lie O (affinePoints R A O) T (O.obj (op T)) ≃ₗ[O.obj (op T)]
      pointDerivations R A (O.obj (op T)) :=
  LinearEquiv.ofBijective pointDerivationₗ ⟨pointDerivation_injective, pointDerivation_surjective⟩

lemma lieEquiv_apply (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    lieEquiv x = pointDerivation x := rfl

variable [IsDualSplit O (lieModule O (affinePoints R A O))]

/-- The bracket of `Lie(G)` is the commutator for the convolution product:
`D_{[x, y]} = D_x * D_y - D_y * D_x`. -/
theorem pointDerivation_bracket (x y : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (pointDerivation ⁅x, y⁆).1 = (toConv (pointDerivation x).1 * toConv (pointDerivation y).1 -
      toConv (pointDerivation y).1 * toConv (pointDerivation x).1).ofConv := by
  have e₁ : pr₁ O T = toDual O (dproj O T) (s₁ O T) (s₁_mul_s₁ O) :=
    dual_hom_ext (by rw [toDual_ρ]; rfl) (by rw [res_toDual_t]; rfl)
  have e₂ : pr₂ O T = toDual O (dproj O T) (s₂ O T) (s₂_mul_s₂ O) :=
    dual_hom_ext (by rw [toDual_ρ, pr₂_ρ]) (by rw [res_toDual_t, res_pr₂_t])
  have h := Lie.conj_eq x y
  rw [mul_inv_eq_iff_eq_mul] at h
  have k := congrArg (fun φ ↦ toConv (ringMap φ).toLinearMap) h
  simp only [ringMap_mul] at k
  rw [e₁, e₂, τ, toConv_ringMap_toDual, toConv_ringMap_toDual, toConv_ringMap_toDual] at k
  set X := conv (dproj O T) (pointDerivation x).1 with hX
  set Y := conv (dproj O T) (pointDerivation y).1 with hY
  set Z := conv (dproj O T) (pointDerivation ⁅x, y⁆).1 with hZ
  have k₃ : s₁ O T * s₂ O T * s₂ O T = 0 := by rw [mul_assoc, s₂_mul_s₂, mul_zero]
  have k₄ : s₁ O T * s₂ O T * s₁ O T = 0 := by
    rw [mul_comm, ← mul_assoc, s₁_mul_s₁, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, k₃, k₄, zero_smul,
    add_zero] at k
  have k' : (s₁ O T * s₂ O T) • (X * Y) = (s₁ O T * s₂ O T) • (Y * X + Z) := by
    rw [smul_add, ← sub_eq_zero]
    rw [← sub_eq_zero, mul_comm (s₂ O T)] at k
    rw [← k]
    abel
  rw [hX, hY, hZ, conv_mul, conv_mul] at k'
  refine LinearMap.ext fun a ↦ ?_
  have ha := congr(($k').ofConv a)
  have q (c : O.obj (op T)) : s₁ O T * s₂ O T * res O (dproj O T) c =
      coord (dual O T) (O.obj (op (dual O T))) (coord T (O.obj (op T)) c) := by
    rw [coord_eq, coord_eq, map_mul, dproj, res_comp]
    change res O _ (t O T) * t O (dual O T) * _ = _ * res O _ (t O T) * t O (dual O T)
    ring
  have hc {c c' : O.obj (op T)} (hcc : s₁ O T * s₂ O T * res O (dproj O T) c =
      s₁ O T * s₂ O T * res O (dproj O T) c') : c = c' := by
    rw [q, q] at hcc
    exact coord_injective (coord_injective hcc)
  have hd : (toConv (pointDerivation x).1 * toConv (pointDerivation y).1).ofConv a =
      (toConv (pointDerivation y).1 * toConv (pointDerivation x).1).ofConv a +
        (pointDerivation ⁅x, y⁆).1 a := by
    refine hc (ha.trans ?_)
    rw [map_add]
    rfl
  exact (sub_eq_of_eq_add' hd).symm

end Equiv

section Base

variable (e : R ≃ₐ[R] O.obj (op T))

/-- Derivations at the unit with values in an algebra isomorphic to `R`. -/
noncomputable def pointDerivationsBase (B : Type w) [CommRing B] [Algebra R B] (e : R ≃ₐ[R] B) :
    pointDerivations R A B ≃+ pointDerivations R A R where
  toFun D := ⟨e.symm.toLinearMap ∘ₗ D.1, fun a b ↦ by
    change e.symm (D.1 (a * b)) = _
    rw [D.2 a b, map_add, map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl⟩
  invFun D := ⟨e.toLinearMap ∘ₗ D.1, fun a b ↦ by
    change e (D.1 (a * b)) = _
    rw [D.2 a b, map_add, map_mul, map_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, LinearMap.comp_apply,
      AlgEquiv.toLinearMap_apply]
    rw [← AlgEquiv.commutes e, ← AlgEquiv.commutes e]
    rfl⟩
  left_inv D := Subtype.ext (LinearMap.ext fun a ↦ e.apply_symm_apply (D.1 a))
  right_inv D := Subtype.ext (LinearMap.ext fun a ↦ e.symm_apply_apply (D.1 a))
  map_add' D E := Subtype.ext (LinearMap.ext fun a ↦ map_add e.symm (D.1 a) (E.1 a))

variable [ConditionE O (affinePoints R A O ⋙ forget GrpCat)]

/-- If `O(T) = R`, then `x ↦ -d_x` is a bijection from `Lie(G)(T)` to the right invariant
derivations of `A` (SGA 3 II 4.11). Here `d_x = (D_x ⊗ 1) ∘ Δ` is the derivation of `A` defined by
the left translation by `x`. -/
noncomputable def lieEquivInvariant :
    Lie O (affinePoints R A O) T (O.obj (op T)) ≃+ rightInvariantDerivations R A :=
  ((lieEquiv.toAddEquiv.trans (pointDerivationsBase _ e)).trans
    pointDerivationEquiv.toAddEquiv).trans (AddEquiv.neg _)

lemma lieEquivInvariant_apply (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    lieEquivInvariant e x = -pointDerivationEquiv (pointDerivationsBase _ e (pointDerivation x)) :=
  rfl

/-- `x ↦ -d_x` is linear over `R`. -/
lemma lieEquivInvariant_smul (r : R) (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    lieEquivInvariant e (e r • x) = r • lieEquivInvariant e x := by
  rw [lieEquivInvariant_apply, lieEquivInvariant_apply, pointDerivation_smul, smul_neg, ← map_smul]
  congr 2
  refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
  change e.symm (e r * (pointDerivation x).1 a) = r * e.symm ((pointDerivation x).1 a)
  rw [map_mul, AlgEquiv.symm_apply_apply]

/-- `x ↦ -d_x` respects brackets (SGA 3 II 4.11, 4.11.1). -/
theorem lieEquivInvariant_bracket [IsDualSplit O (lieModule O (affinePoints R A O))]
    (x y : Lie O (affinePoints R A O) T (O.obj (op T))) :
    lieEquivInvariant e ⁅x, y⁆ = ⁅lieEquivInvariant e x, lieEquivInvariant e y⁆ := by
  rw [lieEquivInvariant_apply, lieEquivInvariant_apply, lieEquivInvariant_apply]
  refine neg_pointDerivationEquiv_convolution ?_
  change e.symm.toLinearMap ∘ₗ (pointDerivation ⁅x, y⁆).1 = _
  rw [pointDerivation_bracket]
  have h (D E : A →ₗ[R] O.obj (op T)) :
      e.symm.toLinearMap ∘ₗ (toConv D * toConv E).ofConv =
        (toConv (e.symm.toLinearMap ∘ₗ D) * toConv (e.symm.toLinearMap ∘ₗ E)).ofConv :=
    LinearMap.algHom_comp_convMul_distrib e.symm.toAlgHom (toConv D) (toConv E)
  have hs (u v : WithConv (A →ₗ[R] O.obj (op T))) : (u - v).ofConv = u.ofConv - v.ofConv := rfl
  rw [hs, LinearMap.comp_sub, h, h]
  rfl

end Base

end AffineLie

end CategoryTheory
