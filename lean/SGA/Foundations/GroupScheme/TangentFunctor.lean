/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Types.Basic
import SGA.Foundations.GroupScheme.SquareZero

/-!
# Tangent vectors of a functor, and their module structure

Let `C` be a category with a ring functor `O` and square-zero thickenings `I(T, M)`
(`SGA.Foundations.GroupScheme.SquareZero`), and let `X` be a presheaf of sets on `C`.

* `TangentAt O X x M`, for `x ∈ X(T)` and an `O(T)`-module `M`: the elements of `X(I(T, M))` that
  restrict to `x` on `T`. These are the points of the tangent bundle `T_X(M)` over `x` (SGA 3 II
  3.1, 3.4.2).
* `ConditionE O X`: SGA's condition (E) (II 3.5). It says that a point of `X` on `I(T, M × N)` is
  the same as a pair of points on `I(T, M)` and on `I(T, N)` that agree on `T`, for `M` and `N`
  free of finite type.
* If (E) holds, `TangentAt O X x M` is an `O(T)`-module, for `M` free of finite type (II 3.6).
  The key formula is `TangentAt.map_add_apply`: for `w` a tangent vector with values in `N` and
  linear maps `f, g : N → M`, the sum of `f(w)` and `g(w)` is `(f + g)(w)`.
* The module structure is compatible with linear maps of `M` (`TangentAt.mapₗ`), base change
  `T' ⟶ T` (`TangentAt.restrict`) and maps `X ⟶ Y` (`TangentAt.pushₗ`, II 3.7 bis).

## References

* SGA 3, Exposé II, §3.
-/

set_option linter.unusedSectionVars false

universe s w v u

open Opposite

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

/-- Condition (E) (SGA 3 II 3.5): a point of `X` on `I(T, M × N)` is the same as a pair of points
on `I(T, M)` and on `I(T, N)` that agree on `T`, for `M` and `N` free of finite type. -/
class ConditionE (X : Cᵒᵖ ⥤ Type s) : Prop where
  ext {T : C} {M N : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
    [Module (O.obj (op T)) N] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
    [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
    {x y : X.obj (op (I O T (M × N)))}
    (h₁ : X.map (mapLin O (LinearMap.fst (O.obj (op T)) M N)).op x =
      X.map (mapLin O (LinearMap.fst (O.obj (op T)) M N)).op y)
    (h₂ : X.map (mapLin O (LinearMap.snd (O.obj (op T)) M N)).op x =
      X.map (mapLin O (LinearMap.snd (O.obj (op T)) M N)).op y) : x = y
  exists_lift {T : C} {M N : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
    [Module (O.obj (op T)) N] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
    [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
    (a : X.obj (op (I O T M))) (b : X.obj (op (I O T N)))
    (h : X.map (zero O T M).op a = X.map (zero O T N).op b) :
    ∃ x : X.obj (op (I O T (M × N))),
      X.map (mapLin O (LinearMap.fst (O.obj (op T)) M N)).op x = a ∧
      X.map (mapLin O (LinearMap.snd (O.obj (op T)) M N)).op x = b

section

variable (X Y Z : Cᵒᵖ ⥤ Type s)

/-- The tangent vectors of `X` at `x ∈ X(T)` with values in `M`: the points of `X` on `I(T, M)`
that restrict to `x` on `T` (SGA 3 II 3.1, 3.4.2). -/
def TangentAt {T : C} (x : X.obj (op T)) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] :
    Type s :=
  { y : X.obj (op (I O T M)) // X.map (zero O T M).op y = x }

namespace TangentAt

variable {O X Y Z}
variable {T T' : C} {x : X.obj (op T)} {M N P : Type w}
  [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N] [Module (O.obj (op T)) N]
  [AddCommGroup P] [Module (O.obj (op T)) P]

@[ext]
lemma ext {v w : TangentAt O X x M} (h : v.1 = w.1) : v = w := Subtype.ext h

/-- A linear map `M → N` acts on tangent vectors. -/
def map (g : M →ₗ[O.obj (op T)] N) (v : TangentAt O X x M) : TangentAt O X x N :=
  ⟨X.map (mapLin O g).op v.1, by
    rw [← X.map_comp_apply, ← op_comp, zero_mapLin, v.2]⟩

@[simp]
lemma map_val (g : M →ₗ[O.obj (op T)] N) (v : TangentAt O X x M) :
    (map g v).1 = X.map (mapLin O g).op v.1 := rfl

@[simp]
lemma map_id (v : TangentAt O X x M) : map LinearMap.id v = v := by
  ext
  simp

lemma map_comp (g : M →ₗ[O.obj (op T)] N) (h : N →ₗ[O.obj (op T)] P) (v : TangentAt O X x M) :
    map (h ∘ₗ g) v = map h (map g v) := by
  ext
  rw [map_val, map_val, map_val, mapLin_comp, op_comp, X.map_comp_apply]

/-- The zero tangent vector. -/
instance : Zero (TangentAt O X x M) :=
  ⟨⟨X.map (ρ O T M).op x, by rw [← X.map_comp_apply, ← op_comp, zero_ρ, op_id, X.map_id_apply]⟩⟩

lemma zero_val : (0 : TangentAt O X x M).1 = X.map (ρ O T M).op x := rfl

lemma map_zero_apply (v : TangentAt O X x M) :
    map (0 : M →ₗ[O.obj (op T)] N) v = 0 := by
  ext
  rw [map_val, mapLin_zero, op_comp, X.map_comp_apply, v.2, zero_val]

variable [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
  [Module.Free (O.obj (op T)) P] [Module.Finite (O.obj (op T)) P]

section E

variable [ConditionE O X]

lemma ext_prod {v w : TangentAt O X x (M × N)}
    (h₁ : map (LinearMap.fst _ M N) v = map (LinearMap.fst _ M N) w)
    (h₂ : map (LinearMap.snd _ M N) v = map (LinearMap.snd _ M N) w) : v = w :=
  ext (ConditionE.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))

variable (O) in
/-- Two tangent vectors with values in `M` and `N` come from one with values in `M × N`. -/
noncomputable def pair (v : TangentAt O X x M) (w : TangentAt O X x N) :
    TangentAt O X x (M × N) :=
  have h := ConditionE.exists_lift v.1 w.1 (v.2.trans w.2.symm)
  ⟨h.choose, by
    refine Eq.trans ?_ ((congrArg (X.map (zero O T M).op) h.choose_spec.1).trans v.2)
    rw [← X.map_comp_apply, ← op_comp, zero_mapLin]⟩

@[simp]
lemma map_fst_pair (v : TangentAt O X x M) (w : TangentAt O X x N) :
    map (LinearMap.fst _ M N) (pair O v w) = v :=
  ext (ConditionE.exists_lift v.1 w.1 (v.2.trans w.2.symm)).choose_spec.1

@[simp]
lemma map_snd_pair (v : TangentAt O X x M) (w : TangentAt O X x N) :
    map (LinearMap.snd _ M N) (pair O v w) = w :=
  ext (ConditionE.exists_lift v.1 w.1 (v.2.trans w.2.symm)).choose_spec.2

lemma map_prod (f : P →ₗ[O.obj (op T)] M) (g : P →ₗ[O.obj (op T)] N) (v : TangentAt O X x P) :
    map (f.prod g) v = pair O (map f v) (map g v) := by
  refine ext_prod ?_ ?_
  · rw [map_fst_pair, ← map_comp, LinearMap.fst_prod]
  · rw [map_snd_pair, ← map_comp, LinearMap.snd_prod]

/-- The sum of two tangent vectors (SGA 3 II 3.5.1). -/
noncomputable instance : Add (TangentAt O X x M) :=
  ⟨fun v w ↦ map (LinearMap.fst _ M M + LinearMap.snd _ M M) (pair O v w)⟩

/-- The key formula: `f(v) + g(v) = (f + g)(v)`. -/
lemma map_add_map (f g : N →ₗ[O.obj (op T)] M) (v : TangentAt O X x N) :
    map f v + map g v = map (f + g) v := by
  change map _ (pair O (map f v) (map g v)) = _
  rw [← map_prod, ← map_comp]
  congr 1

/-- The product of a tangent vector by a function (SGA 3 II 3.4.1). -/
instance : SMul (O.obj (op T)) (TangentAt O X x M) := ⟨fun a v ↦ map (a • LinearMap.id) v⟩

lemma smul_def (a : O.obj (op T)) (v : TangentAt O X x M) : a • v = map (a • LinearMap.id) v := rfl

lemma smul_map (a : O.obj (op T)) (f : N →ₗ[O.obj (op T)] M) (v : TangentAt O X x N) :
    a • map f v = map (a • f) v := by
  rw [smul_def, ← map_comp]
  congr 1

instance : Neg (TangentAt O X x M) := ⟨map (-LinearMap.id)⟩

lemma neg_def (v : TangentAt O X x M) : -v = map (-LinearMap.id) v := rfl

lemma exists_pair (v w : TangentAt O X x M) : ∃ z : TangentAt O X x (M × M),
    v = map (LinearMap.fst _ M M) z ∧ w = map (LinearMap.snd _ M M) z :=
  ⟨pair O v w, by simp⟩

lemma exists_triple (v w z : TangentAt O X x M) : ∃ q : TangentAt O X x (M × M × M),
    v = map (LinearMap.fst _ M (M × M)) q ∧
    w = map (LinearMap.fst _ M M ∘ₗ LinearMap.snd _ M (M × M)) q ∧
    z = map (LinearMap.snd _ M M ∘ₗ LinearMap.snd _ M (M × M)) q :=
  ⟨pair O v (pair O w z), by simp [map_comp]⟩

/-- The module structure on tangent vectors, when (E) holds (SGA 3 II 3.5.1 and 3.6). -/
noncomputable instance : AddCommGroup (TangentAt O X x M) where
  add_assoc v w z := by
    obtain ⟨q, rfl, rfl, rfl⟩ := exists_triple v w z
    rw [map_add_map, map_add_map, map_add_map, map_add_map, add_assoc]
  zero_add v := by
    nth_rw 2 [← map_id v]
    rw [← map_zero_apply (N := M) v]
    nth_rw 2 [← map_id v]
    rw [map_add_map, zero_add]
  add_zero v := by
    nth_rw 2 [← map_id v]
    rw [← map_zero_apply (N := M) v]
    nth_rw 1 [← map_id v]
    rw [map_add_map, add_zero]
  neg_add_cancel v := by
    nth_rw 2 [← map_id v]
    rw [neg_def, map_add_map, neg_add_cancel, map_zero_apply]
  add_comm v w := by
    obtain ⟨q, rfl, rfl⟩ := exists_pair v w
    rw [map_add_map, map_add_map, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module (O.obj (op T)) (TangentAt O X x M) where
  one_smul v := by rw [smul_def, one_smul, map_id]
  mul_smul a b v := by
    rw [smul_def b, smul_map, smul_smul, smul_def]
  smul_zero a := by
    rw [← map_zero_apply (N := M) (0 : TangentAt O X x M), smul_map, smul_zero]
  smul_add a v w := by
    obtain ⟨q, rfl, rfl⟩ := exists_pair v w
    rw [map_add_map, smul_map, smul_map, smul_map, map_add_map, smul_add]
  add_smul a b v := by
    rw [smul_def, smul_def, smul_def, map_add_map, add_smul]
  zero_smul v := by rw [smul_def, zero_smul, map_zero_apply]

/-- `map g` is linear. -/
@[simps]
noncomputable def mapₗ (g : M →ₗ[O.obj (op T)] N) :
    TangentAt O X x M →ₗ[O.obj (op T)] TangentAt O X x N where
  toFun := map g
  map_add' v w := by
    obtain ⟨q, rfl, rfl⟩ := exists_pair v w
    rw [map_add_map, ← map_comp, ← map_comp, ← map_comp, map_add_map, LinearMap.comp_add]
  map_smul' a v := by
    rw [RingHom.id_apply, smul_map, smul_def, ← map_comp]
    congr 1
    ext m
    simp

/-- Condition (E): tangent vectors with values in `M × N` are pairs of tangent vectors. -/
noncomputable def prodEquiv :
    TangentAt O X x (M × N) ≃ₗ[O.obj (op T)] TangentAt O X x M × TangentAt O X x N :=
  .ofBijective ((mapₗ (LinearMap.fst _ M N)).prod (mapₗ (LinearMap.snd _ M N)))
    ⟨fun _ _ h ↦ ext_prod congr(($h).1) congr(($h).2),
      fun p ↦ ⟨pair O p.1 p.2, Prod.ext (map_fst_pair ..) (map_snd_pair ..)⟩⟩

end E

section Restrict

variable {M' N' : Type w} [AddCommGroup M'] [Module (O.obj (op T')) M']
  [AddCommGroup N'] [Module (O.obj (op T')) N']

omit [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N] in
/-- The restriction of tangent vectors along `f : T' ⟶ T` and a map of modules over `f`. -/
def restrict (f : T' ⟶ T) (g : M →+ M') (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m)
    (v : TangentAt O X x M) : TangentAt O X (X.map f.op x) M' :=
  ⟨X.map (SquareZero.map O f g hg).op v.1, by
    rw [← X.map_comp_apply, ← op_comp, SquareZero.zero_map, op_comp, X.map_comp_apply, v.2]⟩

omit [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N] in
lemma restrict_map (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) (k : N →+ N')
    (hk : ∀ (a : O.obj (op T)) n, k (a • n) = res O f a • k n) (h : M →ₗ[O.obj (op T)] N)
    (h' : M' →ₗ[O.obj (op T')] N') (w : ∀ m, k (h m) = h' (g m)) (v : TangentAt O X x M) :
    restrict f k hk (map h v) = map h' (restrict f g hg v) := by
  ext
  change X.map _ (X.map _ v.1) = X.map _ (X.map _ v.1)
  rw [← X.map_comp_apply, ← X.map_comp_apply, ← op_comp, ← op_comp, map_mapLin O f g hg k hk h h' w]

variable [ConditionE O X] [Module.Free (O.obj (op T')) M'] [Module.Finite (O.obj (op T')) M']

lemma restrict_add (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) (v w : TangentAt O X x M) :
    restrict f g hg (v + w) = restrict f g hg v + restrict f g hg w := by
  obtain ⟨q, rfl, rfl⟩ := exists_pair v w
  have hgg : ∀ (a : O.obj (op T)) (m : M × M), (g.prodMap g) (a • m) = res O f a • g.prodMap g m :=
    fun a m ↦ Prod.ext (hg a m.1) (hg a m.2)
  rw [map_add_map, restrict_map f (g.prodMap g) hgg g hg (LinearMap.fst _ M M)
      (LinearMap.fst _ M' M') (fun _ ↦ rfl),
    restrict_map f (g.prodMap g) hgg g hg (LinearMap.snd _ M M) (LinearMap.snd _ M' M')
      (fun _ ↦ rfl),
    restrict_map f (g.prodMap g) hgg g hg (LinearMap.fst _ M M + LinearMap.snd _ M M)
      (LinearMap.fst _ M' M' + LinearMap.snd _ M' M') (fun _ ↦ map_add g _ _), map_add_map]

lemma restrict_smul (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) (a : O.obj (op T))
    (v : TangentAt O X x M) : restrict f g hg (a • v) = res O f a • restrict f g hg v :=
  restrict_map f g hg g hg _ _ (fun m ↦ hg a m) v

end Restrict

section Push

variable {Y : Cᵒᵖ ⥤ Type s} (φ : X ⟶ Y)

omit [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N] in
/-- The image of a tangent vector under a map `X ⟶ Y` (SGA 3 II 3.7). -/
def push (v : TangentAt O X x M) : TangentAt O Y (φ.app _ x) M :=
  ⟨φ.app _ v.1, by rw [← NatTrans.naturality_apply, v.2]⟩

omit [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N] in
lemma push_map (g : M →ₗ[O.obj (op T)] N) (v : TangentAt O X x M) :
    push φ (map g v) = map g (push φ v) :=
  ext (NatTrans.naturality_apply φ _ _)

omit [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] in
/-- II 3.7: if `X ⟶ Y` is injective, so is the map on tangent vectors. -/
lemma push_injective (h : ∀ U, Function.Injective (φ.app U)) :
    Function.Injective (push (O := O) (x := x) (M := M) φ) :=
  fun _ _ e ↦ ext (h _ congr(($e).1))

variable [ConditionE O X] [ConditionE O Y]

/-- The image of tangent vectors under `X ⟶ Y` is linear (SGA 3 II 3.7 bis). -/
@[simps]
noncomputable def pushₗ : TangentAt O X x M →ₗ[O.obj (op T)] TangentAt O Y (φ.app _ x) M where
  toFun := push φ
  map_add' v w := by
    obtain ⟨q, rfl, rfl⟩ := exists_pair v w
    rw [map_add_map, push_map, push_map, push_map, map_add_map]
  map_smul' a v := push_map φ _ v

end Push

end TangentAt

end

end CategoryTheory
