/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.SemidirectProduct
import SGA.Foundations.GroupScheme.GroupFunctorModule
import SGA.Foundations.GroupScheme.TangentFunctor

/-!
# The Lie functor of a group functor, and the adjoint action

Let `C` be a category with a ring functor `O` and square-zero thickenings, and let `G` be a presheaf
of groups on `C`.

* `Lie O G T M` is the group of elements of `G(I(T, M))` that restrict to `1` on `T`, written
  additively. This is `Lie(G/S, M)(T)` of SGA 3 II 3.9.0; for `M = O(T)` it is `Lie(G/S)(T)`.
* If `G` satisfies condition (E), `Lie O G T M` is an `O(T)`-module for `M` free of finite type. Its
  addition is the group law of `G`. `Lie.equivTangentAt` says that this is the module of tangent
  vectors at `1` (SGA 3 II 3.9).
* `Lie.Ad`: the adjoint action of `G(T)`, by linear maps (SGA 3 II 4.1.A, 4.1.1.1).
* `Lie.semidirectEquiv`: `G(I(T, M))` is the semidirect product of `G(T)` and `Lie O G T M` (4.1).
* `Lie.mapHomₗ`: the map `Lie(G) → Lie(H)` defined by `G ⟶ H` (4.1.B, 4.1.C).
* `lieModule O G`: the `O`-module `T ↦ Lie O G T O(T)`, and `adjointAction O G`: the linear action
  of `G` on it (4.1.1.1).
* `LinearAction G F`: a linear representation of `G` on an `O`-module `F` (SGA 3 I 4.7.1).

## References

* SGA 3, Exposé II, 3.9–3.10, 4.1.
-/

set_option linter.unusedSectionVars false

universe s t w v u

open Opposite

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

namespace SquareZero

/-- The restriction map of a presheaf of groups along `f : T' ⟶ T`. -/
abbrev gres (G : Cᵒᵖ ⥤ GrpCat.{s}) {T T' : C} (f : T' ⟶ T) : G.obj (op T) →* G.obj (op T') :=
  (G.map f.op).hom

variable (G : Cᵒᵖ ⥤ GrpCat.{s}) {T T' T'' : C}

lemma gres_id (g : G.obj (op T)) : gres G (𝟙 T) g = g := by simp [gres]

lemma gres_comp (f' : T'' ⟶ T') (f : T' ⟶ T) (g : G.obj (op T)) :
    gres G (f' ≫ f) g = gres G f' (gres G f g) := by simp [gres]

end SquareZero

section Lie

variable (G H : Cᵒᵖ ⥤ GrpCat.{s}) (T : C) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M]

/-- The elements of `G(I(T, M))` that restrict to `1` on `T`. -/
def lieSubgroup : Subgroup (G.obj (op (I O T M))) := (gres G (zero O T M)).ker

/-- `Lie(G/S, M)(T)`: the elements of `G(I(T, M))` that restrict to `1` on `T`, written additively
(SGA 3 II 3.9.0). -/
def Lie : Type s := Additive (lieSubgroup O G T M)

instance : AddGroup (Lie O G T M) := inferInstanceAs (AddGroup (Additive (lieSubgroup O G T M)))

namespace Lie

variable {O G H T M}
variable {N P : Type w} [AddCommGroup N] [Module (O.obj (op T)) N]
  [AddCommGroup P] [Module (O.obj (op T)) P]

/-- The element of `G(I(T, M))` underlying an element of the Lie group. -/
def val (x : Lie O G T M) : G.obj (op (I O T M)) := (Additive.toMul (α := lieSubgroup O G T M) x).1

lemma res_zero_val (x : Lie O G T M) : gres G (zero O T M) x.val = 1 :=
  (Additive.toMul (α := lieSubgroup O G T M) x).2

/-- An element of the Lie group, from an element of `G(I(T, M))` that restricts to `1`. -/
def mk (g : G.obj (op (I O T M))) (hg : gres G (zero O T M) g = 1) : Lie O G T M :=
  Additive.ofMul (α := lieSubgroup O G T M) ⟨g, hg⟩

@[simp] lemma val_mk (g : G.obj (op (I O T M))) (hg) : (mk g hg : Lie O G T M).val = g := rfl

@[ext]
lemma ext {x y : Lie O G T M} (h : x.val = y.val) : x = y :=
  congrArg (Additive.ofMul (α := lieSubgroup O G T M)) (Subtype.ext h)

@[simp] lemma val_add (x y : Lie O G T M) : (x + y).val = x.val * y.val := rfl

@[simp] lemma val_zero : (0 : Lie O G T M).val = 1 := rfl

@[simp] lemma val_neg (x : Lie O G T M) : (-x).val = x.val⁻¹ := rfl

@[simp] lemma val_sub (x y : Lie O G T M) : (x - y).val = x.val * y.val⁻¹ := by
  rw [sub_eq_add_neg, val_add, val_neg]

/-- The map `Lie(G, M) → Lie(G, N)` defined by a linear map `M → N`. -/
def map (g : M →ₗ[O.obj (op T)] N) : Lie O G T M →+ Lie O G T N where
  toFun x := mk (gres G (mapLin O g) x.val) (by
    rw [← gres_comp, zero_mapLin, res_zero_val])
  map_zero' := ext (map_one (gres G (mapLin O g)))
  map_add' x y := ext (map_mul (gres G (mapLin O g)) x.val y.val)

@[simp]
lemma val_map (g : M →ₗ[O.obj (op T)] N) (x : Lie O G T M) :
    (map g x).val = gres G (mapLin O g) x.val := rfl

@[simp]
lemma map_id (x : Lie O G T M) : map LinearMap.id x = x :=
  ext (by rw [val_map, mapLin_id, gres_id])

lemma map_comp (g : M →ₗ[O.obj (op T)] N) (h : N →ₗ[O.obj (op T)] P) (x : Lie O G T M) :
    map (h ∘ₗ g) x = map h (map g x) :=
  ext (by rw [val_map, val_map, val_map, mapLin_comp, gres_comp])

lemma map_zero_apply (x : Lie O G T M) : map (0 : M →ₗ[O.obj (op T)] N) x = 0 :=
  ext (by rw [val_map, mapLin_zero, gres_comp, res_zero_val, map_one, val_zero])

section Restrict

variable {T' : C} {M' : Type w} [AddCommGroup M'] [Module (O.obj (op T')) M']

/-- The restriction map of the Lie functor along `f : T' ⟶ T`, for a map of modules over `f`. -/
def restrict (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) : Lie O G T M →+ Lie O G T' M' where
  toFun x := mk (gres G (SquareZero.map O f g hg) x.val) (by
    rw [← gres_comp, SquareZero.zero_map, gres_comp, res_zero_val, map_one])
  map_zero' := ext (map_one (gres G (SquareZero.map O f g hg)))
  map_add' x y := ext (map_mul (gres G (SquareZero.map O f g hg)) x.val y.val)

@[simp]
lemma val_restrict (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) (x : Lie O G T M) :
    (restrict f g hg x).val = gres G (SquareZero.map O f g hg) x.val := rfl

lemma restrict_map {N' : Type w} [AddCommGroup N'] [Module (O.obj (op T')) N']
    (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) (k : N →+ N')
    (hk : ∀ (a : O.obj (op T)) n, k (a • n) = res O f a • k n) (h : M →ₗ[O.obj (op T)] N)
    (h' : M' →ₗ[O.obj (op T')] N') (w : ∀ m, k (h m) = h' (g m)) (x : Lie O G T M) :
    restrict f k hk (map h x) = map h' (restrict f g hg x) :=
  ext (by
    rw [val_restrict, val_map, val_map, val_restrict, ← gres_comp, ← gres_comp,
      map_mapLin O f g hg k hk h h' w])

end Restrict

section Hom

/-- The map `Lie(G, M) → Lie(H, M)` defined by a morphism `φ : G ⟶ H` (SGA 3 II 4.1.B). -/
def mapHom (φ : G ⟶ H) : Lie O G T M →+ Lie O H T M where
  toFun x := mk ((φ.app _).hom x.val) (by
    refine (NatTrans.naturality_apply φ (zero O T M).op x.val).symm.trans ?_
    exact (congrArg (φ.app _).hom x.res_zero_val).trans (map_one _))
  map_zero' := ext (map_one (φ.app _).hom)
  map_add' x y := ext (map_mul (φ.app _).hom x.val y.val)

@[simp]
lemma val_mapHom (φ : G ⟶ H) (x : Lie O G T M) : (mapHom φ x).val = (φ.app _).hom x.val := rfl

lemma mapHom_map (φ : G ⟶ H) (g : M →ₗ[O.obj (op T)] N) (x : Lie O G T M) :
    mapHom φ (map g x) = map g (mapHom φ x) :=
  ext (NatTrans.naturality_apply φ _ _)

/-- If `G ⟶ H` is injective, so is the map on Lie groups (SGA 3 II 3.7). -/
lemma mapHom_injective (φ : G ⟶ H) (hφ : ∀ U, Function.Injective (φ.app U)) :
    Function.Injective (mapHom (O := O) (T := T) (M := M) φ) :=
  fun _ _ e ↦ ext (hφ _ congr(($e).val))

end Hom

section Conj

/-- Conjugation by `g ∈ G(T)` on `Lie O G T M`. -/
def conj (g : G.obj (op T)) : Lie O G T M →+ Lie O G T M where
  toFun x := mk (gres G (ρ O T M) g * x.val * (gres G (ρ O T M) g)⁻¹) (by
    rw [map_mul, map_mul, res_zero_val, mul_one, map_inv, mul_inv_cancel])
  map_zero' := ext (by simp)
  map_add' x y := ext (by simp)

lemma val_conj (g : G.obj (op T)) (x : Lie O G T M) :
    (conj g x).val = gres G (ρ O T M) g * x.val * (gres G (ρ O T M) g)⁻¹ := rfl

lemma conj_map (g : G.obj (op T)) (h : M →ₗ[O.obj (op T)] N) (x : Lie O G T M) :
    conj g (map h x) = map h (conj g x) :=
  ext (by
    rw [val_conj, val_map, val_map, val_conj, map_mul, map_mul, map_inv, ← gres_comp, mapLin_ρ])

lemma conj_one (x : Lie O G T M) : conj 1 x = x := ext (by simp [val_conj])

lemma conj_mul (g h : G.obj (op T)) (x : Lie O G T M) : conj (g * h) x = conj g (conj h x) :=
  ext (by simp [val_conj, mul_assoc])

end Conj

section Module

variable [ConditionE O (G ⋙ forget GrpCat)]
variable [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
  [Module.Free (O.obj (op T)) P] [Module.Finite (O.obj (op T)) P]

lemma ext_prod {x y : Lie O G T (M × N)}
    (h₁ : map (LinearMap.fst _ M N) x = map (LinearMap.fst _ M N) y)
    (h₂ : map (LinearMap.snd _ M N) x = map (LinearMap.snd _ M N) y) : x = y :=
  ext (ConditionE.ext (O := O) (X := G ⋙ forget GrpCat) congr(($h₁).val) congr(($h₂).val))

/-- An element of `Lie(G, M × N)` is the sum of its components. -/
lemma map_inl_add_map_inr (x : Lie O G T M) (y : Lie O G T N) :
    map (LinearMap.inl _ M N) x + map (LinearMap.inr _ M N) y =
      map (LinearMap.inr _ M N) y + map (LinearMap.inl _ M N) x := by
  refine ext_prod ?_ ?_ <;>
  simp only [map_add, ← map_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
    LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, map_zero_apply, add_zero, zero_add]

lemma map_add_map (f g : N →ₗ[O.obj (op T)] M) (x : Lie O G T N) :
    map f x + map g x = map (f + g) x := by
  have key : map (LinearMap.id.prod LinearMap.id) x =
      map (LinearMap.inl _ N N) x + map (LinearMap.inr _ N N) x := by
    refine ext_prod ?_ ?_ <;>
    simp only [map_add, ← map_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
      LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, map_zero_apply, add_zero, zero_add,
      LinearMap.fst_prod, LinearMap.snd_prod]
  have e : f + g = f.coprod g ∘ₗ LinearMap.id.prod LinearMap.id := by
    ext n
    simp
  rw [e, map_comp, key, map_add, ← map_comp, ← map_comp, LinearMap.coprod_inl,
    LinearMap.coprod_inr]

/-- If `G` satisfies (E), the group `Lie(G, M)` is commutative (SGA 3 II 3.9). -/
instance : AddCommGroup (Lie O G T M) where
  add_comm x y := by
    have h := congrArg (map (LinearMap.id.coprod LinearMap.id)) (map_inl_add_map_inr x y)
    rwa [map_add, map_add, ← map_comp, ← map_comp, LinearMap.coprod_inl, LinearMap.coprod_inr,
      map_id, map_id] at h

/-- If `G` satisfies (E), then `Lie(G, M)` is a module (SGA 3 II 3.6). -/
instance : Module (O.obj (op T)) (Lie O G T M) where
  smul a x := map (a • LinearMap.id) x
  one_smul x := by
    change map _ x = x
    rw [one_smul, map_id]
  mul_smul a b x := by
    change map _ x = map _ (map _ x)
    rw [← map_comp, mul_smul]
    congr 1
  smul_zero a := map_zero (map (a • LinearMap.id))
  smul_add a x y := map_add (map (a • LinearMap.id)) x y
  add_smul a b x := by
    change map _ x = map _ x + map _ x
    rw [map_add_map, add_smul]
  zero_smul x := by
    change map _ x = 0
    rw [zero_smul, map_zero_apply]

lemma smul_def (a : O.obj (op T)) (x : Lie O G T M) : a • x = map (a • LinearMap.id) x := rfl

/-- `Lie(G, M) → Lie(G, N)` is linear, for a linear map `M → N`. -/
@[simps!]
def mapₗ (g : M →ₗ[O.obj (op T)] N) : Lie O G T M →ₗ[O.obj (op T)] Lie O G T N where
  __ := map g
  map_smul' a x := by
    change map g (map _ x) = map _ (map g x)
    rw [← map_comp, ← map_comp]
    congr 2
    ext m
    simp

/-- The two additions on `Lie(G, M)` agree (SGA 3 II 3.9): as a module, `Lie O G T M` is the module
of tangent vectors of the functor `G` at `1 ∈ G(T)`. The group law of `Lie O G T M` comes from `G`,
and that of the tangent vectors comes from (E). -/
noncomputable def equivTangentAt :
    Lie O G T M ≃ₗ[O.obj (op T)]
      TangentAt O (G ⋙ forget GrpCat) (T := T) (1 : G.obj (op T)) M where
  toFun x := ⟨x.val, x.res_zero_val⟩
  invFun v := mk v.1 v.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    let e (N : Type w) [AddCommGroup N] [Module (O.obj (op T)) N] (z : Lie O G T N) :
      TangentAt O (G ⋙ forget GrpCat) (T := T) (1 : G.obj (op T)) N := ⟨z.val, z.res_zero_val⟩
    have h : TangentAt.pair O (e M x) (e M y) =
        e (M × M) (map (LinearMap.inl _ M M) x + map (LinearMap.inr _ M M) y) := by
      refine TangentAt.ext_prod ((TangentAt.map_fst_pair _ _).trans ?_)
        ((TangentAt.map_snd_pair _ _).trans ?_)
      · change e M x = e M (map (LinearMap.fst _ M M)
          (map (LinearMap.inl _ M M) x + map (LinearMap.inr _ M M) y))
        rw [map_add, ← map_comp, ← map_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
          map_zero_apply, add_zero, map_id]
      · change e M y = e M (map (LinearMap.snd _ M M)
          (map (LinearMap.inl _ M M) x + map (LinearMap.inr _ M M) y))
        rw [map_add, ← map_comp, ← map_comp, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
          map_zero_apply, zero_add, map_id]
    change e M (x + y) = TangentAt.map _ (TangentAt.pair O (e M x) (e M y))
    rw [h]
    change _ = e M (map (LinearMap.fst _ M M + LinearMap.snd _ M M)
      (map (LinearMap.inl _ M M) x + map (LinearMap.inr _ M M) y))
    rw [map_add, ← map_comp, ← map_comp]
    simp [LinearMap.add_comp]
  map_smul' _ _ := rfl

/-- The map `Lie(G) → Lie(H)` defined by `G ⟶ H` is linear (SGA 3 II 4.1.C). -/
@[simps!]
def mapHomₗ [ConditionE O (H ⋙ forget GrpCat)] (φ : G ⟶ H) :
    Lie O G T M →ₗ[O.obj (op T)] Lie O H T M where
  __ := mapHom φ
  map_smul' _ x := mapHom_map φ _ x

variable (O G T M) in
/-- The adjoint action of `G(T)` on `Lie(G, M)` (SGA 3 II 4.1.A). It is linear (4.1.1.1). -/
def Ad : G.obj (op T) →* Module.End (O.obj (op T)) (Lie O G T M) where
  toFun g :=
    { __ := conj g
      map_smul' _ x := conj_map g _ x }
  map_one' := LinearMap.ext conj_one
  map_mul' g h := LinearMap.ext (conj_mul g h)

lemma val_Ad (g : G.obj (op T)) (x : Lie O G T M) :
    (Ad O G T M g x).val = gres G (ρ O T M) g * x.val * (gres G (ρ O T M) g)⁻¹ := rfl

lemma restrict_smul {T' : C} {M' : Type w} [AddCommGroup M'] [Module (O.obj (op T')) M']
    [Module.Free (O.obj (op T')) M'] [Module.Finite (O.obj (op T')) M'] (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) (a : O.obj (op T))
    (x : Lie O G T M) : restrict f g hg (a • x) = res O f a • restrict f g hg x :=
  restrict_map f g hg g hg _ _ (fun m ↦ hg a m) x

omit [ConditionE O (G ⋙ forget GrpCat)] [Module.Free (O.obj (op T)) M]
  [Module.Finite (O.obj (op T)) M] in
/-- The adjoint action is compatible with base change. -/
lemma restrict_conj {T' : C} {M' : Type w} [AddCommGroup M'] [Module (O.obj (op T')) M']
    (f : T' ⟶ T) (g : M →+ M') (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m)
    (h : G.obj (op T)) (x : Lie O G T M) :
    restrict f g hg (conj h x) = conj (gres G f h) (restrict f g hg x) :=
  ext (by
    rw [val_restrict, val_conj, val_conj, val_restrict, map_mul, map_mul, map_inv, ← gres_comp,
      map_ρ, gres_comp])

end Module

section Semidirect

variable (O G T M)

/-- The action of `G(T)` on the Lie group, by automorphisms of groups. -/
def conjAut : G.obj (op T) →* MulAut (Multiplicative (Lie O G T M)) where
  toFun g := AddEquiv.toMultiplicative
    { conj g with
      invFun := conj g⁻¹
      left_inv x := by
        change conj g⁻¹ (conj g x) = x
        rw [← conj_mul, inv_mul_cancel, conj_one]
      right_inv x := by
        change conj g (conj g⁻¹ x) = x
        rw [← conj_mul, mul_inv_cancel, conj_one] }
  map_one' := MulEquiv.ext fun x ↦
    congrArg Multiplicative.ofAdd (conj_one (O := O) (G := G) (T := T) (M := M) x.toAdd)
  map_mul' g h := MulEquiv.ext fun x ↦ congrArg Multiplicative.ofAdd (conj_mul g h x.toAdd)

/-- The tangent group `G(I(T, M))` is the semidirect product of `G(T)` by `Lie(G, M)` (SGA 3 II
4.1). -/
def semidirectEquiv :
    Multiplicative (Lie O G T M) ⋊[conjAut O G T M] G.obj (op T) ≃* G.obj (op (I O T M)) where
  toFun p := p.left.toAdd.val * gres G (ρ O T M) p.right
  invFun g := ⟨Multiplicative.ofAdd (mk (g * (gres G (ρ O T M) (gres G (zero O T M) g))⁻¹) (by
      rw [map_mul, map_inv, ← gres_comp, zero_ρ, gres_id, mul_inv_cancel])),
    gres G (zero O T M) g⟩
  left_inv p := by
    have h : gres G (zero O T M) (p.left.toAdd.val * gres G (ρ O T M) p.right) = p.right := by
      rw [map_mul, res_zero_val, one_mul, ← gres_comp, zero_ρ, gres_id]
    refine SemidirectProduct.ext ?_ h
    refine Multiplicative.toAdd.injective (ext ?_)
    change _ * (gres G (ρ O T M) (gres G (zero O T M) _))⁻¹ = _
    rw [h, mul_inv_cancel_right]
  right_inv g := by
    change g * _ * _ = g
    rw [inv_mul_cancel_right]
  map_mul' p q := by
    change (p.left.toAdd.val * (gres G (ρ O T M) p.right * q.left.toAdd.val *
      (gres G (ρ O T M) p.right)⁻¹)) * gres G (ρ O T M) (p.right * q.right) = _
    rw [map_mul]
    simp only [mul_assoc, inv_mul_cancel_left]

end Semidirect

section Dual

/-- The restriction of `Lie(G)` along `f : T' ⟶ T`. -/
def dualRestrict {T' : C} (f : T' ⟶ T) :
    Lie O G T (O.obj (op T)) →+ Lie O G T' (O.obj (op T')) :=
  restrict f (res O f).toAddMonoidHom (fun a m ↦ by simp)

@[simp]
lemma val_dualRestrict {T' : C} (f : T' ⟶ T) (x : Lie O G T (O.obj (op T))) :
    (dualRestrict f x).val = gres G (dualMap O f) x.val := rfl

lemma val_smul [ConditionE O (G ⋙ forget GrpCat)] (a : O.obj (op T))
    (x : Lie O G T (O.obj (op T))) : (a • x).val = gres G (scale O a) x.val := rfl

end Dual

end Lie

end Lie

section LinearAction

variable {O}

/-- A linear action of a presheaf of groups `G` on an `O`-module `F` (SGA 3 I 4.7.1): actions of the
groups `G(U)` on the modules `F(U)` by linear maps, compatible with restriction. -/
structure LinearAction (G : Cᵒᵖ ⥤ GrpCat.{s})
    (F : PresheafOfModules.{t} (O ⋙ forget₂ CommRingCat RingCat)) where
  /-- The action of `G(U)` on `F(U)`. -/
  act (U : Cᵒᵖ) : G.obj U →* Module.End (O.obj U) (F.obj U)
  map_act {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (x : F.obj U) :
    F.map f (act U g x) = act V ((G.map f).hom g) (F.map f x)

end LinearAction

section LieModule

variable (G : Cᵒᵖ ⥤ GrpCat.{s}) [ConditionE O (G ⋙ forget GrpCat)]

/-- `Lie(G)(U)` for `U` in the opposite category. -/
abbrev LieOp (U : Cᵒᵖ) : Type s := Lie O G U.unop (O.obj (op U.unop))

noncomputable instance (U : Cᵒᵖ) : Module (O.obj U) (LieOp O G U) :=
  inferInstanceAs (Module (O.obj (op U.unop)) (Lie O G U.unop (O.obj (op U.unop))))

/-- The `O`-module `T ↦ Lie(G)(T)` (SGA 3 II 3.6, 3.9). -/
noncomputable def lieModule : PresheafOfModules.{s} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (O.obj U) (LieOp O G U)
  map {U V} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (LieOp O G V)))
    { __ := Lie.dualRestrict (O := O) (G := G) f.unop
      map_smul' := fun a x ↦ Lie.restrict_smul f.unop _ _ a x }
  map_id U := by
    ext x
    refine Lie.ext ?_
    change gres G (dualMap O (𝟙 _)) _ = _
    rw [dualMap_id, gres_id]
    rfl
  map_comp f g := by
    ext x
    refine Lie.ext ?_
    change gres G (dualMap O (g.unop ≫ f.unop)) _ = _
    rw [dualMap_comp, gres_comp]
    rfl

/-- The sections of `lieModule O G` over `T` are `Lie O G T O(T)`. -/
def toLieModule {T : C} : Lie O G T (O.obj (op T)) ≃+ (lieModule O G).obj (op T) := AddEquiv.refl _

lemma toLieModule_smul {T : C} (a : O.obj (op T)) (x : Lie O G T (O.obj (op T))) :
    toLieModule O G (a • x) = a • toLieModule O G x := rfl

lemma lieModule_map_apply {T T' : C} (f : T' ⟶ T) (x : Lie O G T (O.obj (op T))) :
    (lieModule O G).map f.op (toLieModule O G x) = toLieModule O G (Lie.dualRestrict f x) := rfl

/-- The adjoint action of `G` on `Lie(G)` is a linear representation (SGA 3 II 4.1.1.1). -/
noncomputable def adjointAction : LinearAction G (lieModule O G) where
  act U := Lie.Ad O G U.unop (O.obj (op U.unop))
  map_act f g x := Lie.restrict_conj f.unop _ _ g (show Lie O G _ _ from x)

lemma adjointAction_act {T : C} (g : G.obj (op T)) (x : Lie O G T (O.obj (op T))) :
    (adjointAction O G).act (op T) g (toLieModule O G x) =
      toLieModule O G (Lie.Ad O G T _ g x) := rfl

end LieModule

end CategoryTheory
