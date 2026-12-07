/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Square-zero thickenings in a category with a ring functor

Let `O` be a presheaf of commutative rings on a category `C`. Think of `C` as the category of
schemes over `S` and of `O(T)` as the functions on `T`. For an object `T` and an `O(T)`-module `M`,
we want an object `I(T, M)`: "`T` with functions `O(T) ⊕ M`, where `M · M = 0`". This is the scheme
`I_T(M)` of SGA 3 II 2.1; for `M = O(T)` it is the scheme of dual numbers over `T`.

* `SquareZero O`: the category `C` has such objects. They are described by their points: a map
  `T' ⟶ I(T, M)` is a map `f : T' ⟶ T` with an additive map `φ : M → O(T')` such that
  `φ(a m) = f^*(a) φ(m)` and `φ(m) φ(n) = 0`.
* `SquareZero.proj`, `SquareZero.zero`: the projection `ρ : I(T, M) ⟶ T` and the zero section `ε`.
* `SquareZero.map`: for `f : T' ⟶ T` and a map of modules `g : M → M'` over `f`, the morphism
  `I(T', M') ⟶ I(T, M)`; `SquareZero.mapLin` is the case `f = 𝟙 T`.
* `SquareZero.dual O T` is `I(T, O(T))`, with its coordinate `t`. `SquareZero.double` is
  `I(I(T))`, with two projections to `I(T)` and the map `τ` to `I(T)` given by the product `t t'`.
* `SquareZero.IsSplit O`: every function on `I(T, M)` is `a + m` for unique `a ∈ O(T)`, `m ∈ M`,
  when `M` is free of finite type.

## References

* SGA 3, Exposé II, §2.
-/

universe w v u

open Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w})

namespace SquareZero

/-- The restriction of functions along `f : T' ⟶ T`. -/
abbrev res {T T' : C} (f : T' ⟶ T) : O.obj (op T) →+* O.obj (op T') := (O.map f.op).hom

lemma res_id {T : C} (a : O.obj (op T)) : res O (𝟙 T) a = a := by simp [res]

lemma res_comp {T T' T'' : C} (g : T'' ⟶ T') (f : T' ⟶ T) (a : O.obj (op T)) :
    res O (g ≫ f) a = res O g (res O f a) := by simp [res]

end SquareZero

open SquareZero in
/-- Square-zero thickenings `I(T, M)` for all objects `T` and all `O(T)`-modules `M`: the functions
on `I(T, M)` are the functions on `T` together with elements of `M`, two of which have product
zero (SGA 3 II 2.1). -/
class SquareZero where
  /-- The thickening `I(T, M)`. -/
  obj (T : C) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] : C
  /-- The projection `I(T, M) ⟶ T`. -/
  proj (T : C) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] : obj T M ⟶ T
  /-- The elements of `M` are functions on `I(T, M)`. -/
  coord (T : C) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] :
    M →+ O.obj (op (obj T M))
  coord_smul {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] (a : O.obj (op T))
    (m : M) : coord T M (a • m) = res O (proj T M) a * coord T M m
  coord_mul_coord {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] (m n : M) :
    coord T M m * coord T M n = 0
  /-- A map to `I(T, M)` given by its components. -/
  lift {T' T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] (f : T' ⟶ T)
    (φ : M →+ O.obj (op T')) (hφ : ∀ a m, φ (a • m) = res O f a * φ m)
    (hφ' : ∀ m n, φ m * φ n = 0) : T' ⟶ obj T M
  lift_proj {T' T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] (f : T' ⟶ T)
    (φ : M →+ O.obj (op T')) (hφ : ∀ a m, φ (a • m) = res O f a * φ m)
    (hφ' : ∀ m n, φ m * φ n = 0) : lift f φ hφ hφ' ≫ proj T M = f
  res_lift_coord {T' T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] (f : T' ⟶ T)
    (φ : M →+ O.obj (op T')) (hφ : ∀ a m, φ (a • m) = res O f a * φ m)
    (hφ' : ∀ m n, φ m * φ n = 0) (m : M) : res O (lift f φ hφ hφ') (coord T M m) = φ m
  hom_ext {T' T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
    {g g' : T' ⟶ obj T M} (h : g ≫ proj T M = g' ≫ proj T M)
    (h' : ∀ m, res O g (coord T M m) = res O g' (coord T M m)) : g = g'

namespace SquareZero

attribute [reassoc (attr := simp)] lift_proj

variable [SquareZero O]

/-- The thickening `I(T, M)` (SGA 3 II 2.1). -/
abbrev I (T : C) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] : C :=
  SquareZero.obj (O := O) T M

section Maps

variable {T T' T'' : C} (M N P : Type w) [AddCommGroup M] [Module (O.obj (op T)) M]
  [AddCommGroup N] [Module (O.obj (op T)) N] [AddCommGroup P] [Module (O.obj (op T)) P]

variable (T) in
/-- The projection `ρ : I(T, M) ⟶ T`. -/
abbrev ρ : I O T M ⟶ T := proj T M

variable (T) in
/-- The zero section `ε : T ⟶ I(T, M)`: the elements of `M` vanish on it. -/
def zero : T ⟶ I O T M := lift (𝟙 T) 0 (by simp) (by simp)

variable (T) in
@[reassoc (attr := simp)]
lemma zero_ρ : zero O T M ≫ ρ O T M = 𝟙 T := lift_proj _ _ _ _

@[simp]
lemma res_zero_coord (m : M) : res O (zero O T M) (coord T M m) = 0 := res_lift_coord ..

lemma res_zero_ρ (a : O.obj (op T)) : res O (zero O T M) (res O (ρ O T M) a) = a := by
  rw [← res_comp, zero_ρ, res_id]

variable {M N P}
variable {M' : Type w} [AddCommGroup M'] [Module (O.obj (op T')) M']
  {M'' : Type w} [AddCommGroup M''] [Module (O.obj (op T'')) M'']

/-- The map `I(T', M') ⟶ I(T, M)` given by a map `f : T' ⟶ T` and a map of modules `g : M → M'`
over `f`. -/
def map (f : T' ⟶ T) (g : M →+ M') (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) :
    I O T' M' ⟶ I O T M :=
  lift (ρ O T' M' ≫ f) ((coord T' M').comp g)
    (fun a m ↦ by
      rw [AddMonoidHom.comp_apply, hg, coord_smul, res_comp]
      rfl)
    (fun _ _ ↦ coord_mul_coord _ _)

variable (f : T' ⟶ T) (g : M →+ M') (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m)

@[reassoc (attr := simp)]
lemma map_ρ : map O f g hg ≫ ρ O T M = ρ O T' M' ≫ f := lift_proj _ _ _ _

@[simp]
lemma res_map_coord (m : M) : res O (map O f g hg) (coord T M m) = coord T' M' (g m) :=
  res_lift_coord ..

@[reassoc (attr := simp)]
lemma zero_map : zero O T' M' ≫ map O f g hg = f ≫ zero O T M := by
  refine hom_ext (by simp) fun m ↦ ?_
  rw [res_comp, res_map_coord, res_zero_coord, res_comp, res_zero_coord, map_zero]

@[reassoc]
lemma map_map (f' : T'' ⟶ T') (g' : M' →+ M'')
    (hg' : ∀ (a : O.obj (op T')) m, g' (a • m) = res O f' a • g' m) :
    map O f' g' hg' ≫ map O f g hg = map O (f' ≫ f) (g'.comp g) (fun a m ↦ by
      rw [AddMonoidHom.comp_apply, hg, hg', res_comp]; rfl) := by
  refine hom_ext (by simp) fun m ↦ ?_
  rw [res_comp, res_map_coord, res_map_coord, res_map_coord]
  rfl

/-- The map `I(T, N) ⟶ I(T, M)` given by a linear map `M → N` (SGA 3 II 2.1: `I_S(M)` is a
contravariant functor of `M`). -/
def mapLin (g : M →ₗ[O.obj (op T)] N) : I O T N ⟶ I O T M :=
  map O (𝟙 T) g.toAddMonoidHom (fun a m ↦ by rw [res_id]; exact g.map_smul a m)

@[reassoc (attr := simp)]
lemma mapLin_ρ (g : M →ₗ[O.obj (op T)] N) : mapLin O g ≫ ρ O T M = ρ O T N := by
  simp [mapLin]

@[simp]
lemma res_mapLin_coord (g : M →ₗ[O.obj (op T)] N) (m : M) :
    res O (mapLin O g) (coord T M m) = coord T N (g m) := res_map_coord ..

lemma res_mapLin_ρ (g : M →ₗ[O.obj (op T)] N) (a : O.obj (op T)) :
    res O (mapLin O g) (res O (ρ O T M) a) = res O (ρ O T N) a := by
  rw [← res_comp, mapLin_ρ]

@[reassoc (attr := simp)]
lemma zero_mapLin (g : M →ₗ[O.obj (op T)] N) : zero O T N ≫ mapLin O g = zero O T M := by
  simp [mapLin]

@[simp]
lemma mapLin_id : mapLin O (LinearMap.id : M →ₗ[O.obj (op T)] M) = 𝟙 _ := by
  refine hom_ext (by simp) fun m ↦ ?_
  rw [res_mapLin_coord, res_id, LinearMap.id_apply]

@[reassoc]
lemma mapLin_comp (g : M →ₗ[O.obj (op T)] N) (h : N →ₗ[O.obj (op T)] P) :
    mapLin O (h ∘ₗ g) = mapLin O h ≫ mapLin O g := by
  refine hom_ext (by simp) fun m ↦ ?_
  rw [res_comp, res_mapLin_coord, res_mapLin_coord, res_mapLin_coord, LinearMap.comp_apply]

lemma mapLin_zero : mapLin O (0 : M →ₗ[O.obj (op T)] N) = ρ O T N ≫ zero O T M := by
  refine hom_ext (by simp) fun m ↦ ?_
  rw [res_comp, res_mapLin_coord, res_zero_coord, LinearMap.zero_apply, map_zero, map_zero]

/-- A map over `f : T' ⟶ T` commutes with linear maps. -/
@[reassoc]
lemma map_mapLin {N' : Type w} [AddCommGroup N'] [Module (O.obj (op T')) N'] (k : N →+ N')
    (hk : ∀ (a : O.obj (op T)) n, k (a • n) = res O f a • k n) (h : M →ₗ[O.obj (op T)] N)
    (h' : M' →ₗ[O.obj (op T')] N') (w : ∀ m, k (h m) = h' (g m)) :
    map O f k hk ≫ mapLin O h = mapLin O h' ≫ map O f g hg := by
  refine hom_ext (by simp) fun m ↦ ?_
  rw [res_comp, res_mapLin_coord, res_map_coord, res_comp, res_map_coord, res_mapLin_coord, w]

end Maps

section BaseChange

open Limits

variable {T T' : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
  {M' : Type w} [AddCommGroup M'] [Module (O.obj (op T')) M']

/-- `I(T', M') = T' ×_T I(T, M)` if `M'` is the base change of the free module `M` (SGA 3 II
2.1.2). -/
lemma isPullback_map (f : T' ⟶ T) (g : M →+ M')
    (hg : ∀ (a : O.obj (op T)) m, g (a • m) = res O f a • g m) {ι : Type*} [Finite ι]
    (b : Module.Basis ι (O.obj (op T)) M) (b' : Module.Basis ι (O.obj (op T')) M')
    (hb : ∀ i, g (b i) = b' i) :
    IsPullback (map O f g hg) (ρ O T' M') (ρ O T M) f := by
  have := Fintype.ofFinite ι
  have hb' (m' : M') : m' = ∑ i, b'.repr m' i • g (b i) := by
    simp_rw [hb]
    exact (b'.sum_repr m').symm
  refine ⟨⟨map_ρ O f g hg⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift s.snd
    { toFun := fun m' ↦ ∑ i, res O s.snd (b'.repr m' i) * res O s.fst (coord T M (b i))
      map_zero' := by simp
      map_add' := fun m n ↦ by simp [add_mul, Finset.sum_add_distrib] }
    (fun a m' ↦ by
      change ∑ i, _ = _ * ∑ i, _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc])
    (fun m n ↦ by
      change (∑ i, _) * ∑ i, _ = _
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_mul_mul_comm, ← map_mul (res O s.fst), coord_mul_coord, map_zero, mul_zero]))
    (fun s ↦ ?_) (fun s ↦ lift_proj ..) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine hom_ext ?_ fun m ↦ ?_
    · rw [Category.assoc, map_ρ, lift_proj_assoc, s.condition]
    · rw [res_comp, res_map_coord, res_lift_coord]
      change ∑ i, _ = _
      have e : coord T M m = ∑ i, res O (ρ O T M) (b.repr m i) * coord T M (b i) := by
        conv_lhs => rw [← b.sum_repr m]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ coord_smul _ _
      have e' (i : ι) : b'.repr (g m) i = res O f (b.repr m i) := by
        have : g m = ∑ i, res O f (b.repr m i) • b' i := by
          conv_lhs => rw [← b.sum_repr m]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hg, hb]
        rw [this, b'.repr_sum_self]
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, e', ← res_comp, ← res_comp, s.condition]
  · refine hom_ext (h₂.trans (lift_proj ..).symm) fun m' ↦ ?_
    rw [res_lift_coord]
    change _ = ∑ i, _
    conv_lhs => rw [hb' m']
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord_smul, map_mul, ← res_comp, h₂, ← h₁, res_comp, res_map_coord]

end BaseChange

section Dual

/-- The scheme of dual numbers over `T` (SGA 3 II 2.1): `I(T) = I(T, O(T))`. -/
abbrev dual (T : C) : C := I O T (O.obj (op T))

variable {T T' T'' : C}

variable (T) in
/-- The coordinate `t` on `I(T)`, with `t² = 0`. -/
def t : O.obj (op (dual O T)) := coord T (O.obj (op T)) 1

@[simp]
lemma t_mul_t : t O T * t O T = 0 := coord_mul_coord _ _

lemma coord_eq (a : O.obj (op T)) :
    coord T (O.obj (op T)) a = res O (ρ O T (O.obj (op T))) a * t O T := by
  rw [t, ← coord_smul, smul_eq_mul, mul_one]

@[simp]
lemma res_zero_t : res O (zero O T (O.obj (op T))) (t O T) = 0 := res_zero_coord ..

/-- A map to `I(T)` is a map to `T` and a function with square zero. -/
def toDual (f : T' ⟶ T) (x : O.obj (op T')) (hx : x * x = 0) : T' ⟶ dual O T :=
  lift f ((AddMonoidHom.mulRight x).comp (res O f).toAddMonoidHom)
    (fun a m ↦ by simp [mul_assoc])
    (fun m n ↦ by
      change (res O f m * x) * (res O f n * x) = 0
      rw [mul_mul_mul_comm, hx, mul_zero])

@[reassoc (attr := simp)]
lemma toDual_ρ (f : T' ⟶ T) (x : O.obj (op T')) (hx : x * x = 0) :
    toDual O f x hx ≫ ρ O T (O.obj (op T)) = f := lift_proj _ _ _ _

@[simp]
lemma res_toDual_t (f : T' ⟶ T) (x : O.obj (op T')) (hx : x * x = 0) :
    res O (toDual O f x hx) (t O T) = x := by
  refine (res_lift_coord ..).trans ?_
  change res O f 1 * x = x
  rw [map_one, one_mul]

variable {O} in
lemma dual_hom_ext {g g' : T' ⟶ dual O T}
    (h : g ≫ ρ O T (O.obj (op T)) = g' ≫ ρ O T (O.obj (op T)))
    (h' : res O g (t O T) = res O g' (t O T)) : g = g' :=
  hom_ext h fun m ↦ by
    rw [coord_eq, map_mul, map_mul, ← res_comp, ← res_comp, h, h']

/-- The map `I(T') ⟶ I(T)` defined by `T' ⟶ T`. -/
def dualMap (f : T' ⟶ T) : dual O T' ⟶ dual O T :=
  map O f (res O f).toAddMonoidHom (fun a m ↦ by simp)

@[reassoc (attr := simp)]
lemma dualMap_ρ (f : T' ⟶ T) :
    dualMap O f ≫ ρ O T (O.obj (op T)) = ρ O T' (O.obj (op T')) ≫ f := map_ρ ..

@[simp]
lemma res_dualMap_t (f : T' ⟶ T) : res O (dualMap O f) (t O T) = t O T' := by
  rw [t, dualMap, res_map_coord]
  change coord T' _ (res O f 1) = _
  rw [map_one, t]

@[reassoc (attr := simp)]
lemma zero_dualMap (f : T' ⟶ T) :
    zero O T' (O.obj (op T')) ≫ dualMap O f = f ≫ zero O T (O.obj (op T)) := zero_map ..

@[simp]
lemma dualMap_id : dualMap O (𝟙 T) = 𝟙 _ :=
  dual_hom_ext (by simp) (by rw [res_dualMap_t, res_id])

@[reassoc]
lemma dualMap_comp (g : T'' ⟶ T') (f : T' ⟶ T) :
    dualMap O (g ≫ f) = dualMap O g ≫ dualMap O f :=
  dual_hom_ext (by simp) (by rw [res_comp, res_dualMap_t, res_dualMap_t, res_dualMap_t])

/-- `I(T') = T' ×_T I(T)`. -/
lemma isPullback_dualMap (f : T' ⟶ T) :
    IsPullback (dualMap O f) (ρ O T' (O.obj (op T'))) (ρ O T (O.obj (op T))) f :=
  isPullback_map O f _ _ (Module.Basis.singleton Unit _) (Module.Basis.singleton Unit _)
    (fun i ↦ by simp)

/-- The action of a function `a` on `I(T)`: `t` is sent to `a t` (SGA 3 II 2.1.1). -/
def scale (a : O.obj (op T)) : dual O T ⟶ dual O T :=
  mapLin O (a • (LinearMap.id : O.obj (op T) →ₗ[O.obj (op T)] O.obj (op T)))

@[reassoc (attr := simp)]
lemma scale_ρ (a : O.obj (op T)) :
    scale O a ≫ ρ O T (O.obj (op T)) = ρ O T (O.obj (op T)) := mapLin_ρ ..

@[simp]
lemma res_scale_t (a : O.obj (op T)) :
    res O (scale O a) (t O T) = res O (ρ O T (O.obj (op T))) a * t O T := by
  rw [t, scale, res_mapLin_coord]
  change coord T _ (a * 1) = _
  rw [mul_one, coord_eq]
  rfl

variable (T) in
/-- The double thickening `I(I(T))`; its functions are `a + b t + c t' + d t t'`. -/
abbrev double : C := dual O (dual O T)

variable (T) in
/-- The first projection `I(I(T)) ⟶ I(T)`. It is given by the coordinate `t` of `I(T)`. -/
abbrev pr₁ : double O T ⟶ dual O T := ρ O (dual O T) (O.obj (op (dual O T)))

variable (T) in
/-- The second projection `I(I(T)) ⟶ I(T)`. It is given by the second coordinate `t'`. -/
def pr₂ : double O T ⟶ dual O T := dualMap O (ρ O T (O.obj (op T)))

variable (T) in
/-- The projection `I(I(T)) ⟶ T`. -/
def dproj : double O T ⟶ T := pr₁ O T ≫ ρ O T (O.obj (op T))

variable (T) in
/-- The first coordinate `t` of `I(I(T))`. -/
def s₁ : O.obj (op (double O T)) := res O (pr₁ O T) (t O T)

variable (T) in
/-- The second coordinate `t'` of `I(I(T))`. -/
def s₂ : O.obj (op (double O T)) := t O (dual O T)

@[reassoc (attr := simp)]
lemma pr₁_ρ : pr₁ O T ≫ ρ O T (O.obj (op T)) = dproj O T := rfl

@[reassoc (attr := simp)]
lemma pr₂_ρ : pr₂ O T ≫ ρ O T (O.obj (op T)) = dproj O T := by
  rw [pr₂, dualMap_ρ, dproj]

@[simp]
lemma res_pr₁_t : res O (pr₁ O T) (t O T) = s₁ O T := rfl

@[simp]
lemma res_pr₂_t : res O (pr₂ O T) (t O T) = s₂ O T := res_dualMap_t ..

@[simp]
lemma s₁_mul_s₁ : s₁ O T * s₁ O T = 0 := by rw [s₁, ← map_mul, t_mul_t, map_zero]

@[simp]
lemma s₂_mul_s₂ : s₂ O T * s₂ O T = 0 := t_mul_t ..

lemma s₁_mul_s₂_sq : (s₁ O T * s₂ O T) * (s₁ O T * s₂ O T) = 0 := by
  rw [mul_mul_mul_comm, s₁_mul_s₁, zero_mul]

variable {O} in
/-- A map to `I(I(T))` is determined by its components. -/
lemma double_hom_ext {g g' : T' ⟶ double O T} (h : g ≫ dproj O T = g' ≫ dproj O T)
    (h₁ : res O g (s₁ O T) = res O g' (s₁ O T)) (h₂ : res O g (s₂ O T) = res O g' (s₂ O T)) :
    g = g' := by
  refine dual_hom_ext (dual_hom_ext ?_ ?_) h₂
  · simpa only [dproj, Category.assoc] using h
  · rw [res_comp, res_comp]
    exact h₁

/-- A map to `I(I(T))` given by its components: a map to `T` and two functions with square zero. -/
def toDouble (f : T' ⟶ T) (x y : O.obj (op T')) (hx : x * x = 0) (hy : y * y = 0) :
    T' ⟶ double O T := toDual O (toDual O f x hx) y hy

section toDouble

variable (f : T' ⟶ T) (x y : O.obj (op T')) (hx : x * x = 0) (hy : y * y = 0)

@[reassoc (attr := simp)]
lemma toDouble_pr₁ : toDouble O f x y hx hy ≫ pr₁ O T = toDual O f x hx := toDual_ρ ..

@[reassoc (attr := simp)]
lemma toDouble_pr₂ : toDouble O f x y hx hy ≫ pr₂ O T = toDual O f y hy :=
  dual_hom_ext
    (by rw [Category.assoc, pr₂_ρ, dproj, toDouble, toDual_ρ_assoc, toDual_ρ, toDual_ρ]) (by
    rw [res_comp, res_pr₂_t, s₂, toDouble, res_toDual_t, res_toDual_t])

@[reassoc (attr := simp)]
lemma toDouble_dproj : toDouble O f x y hx hy ≫ dproj O T = f := by
  rw [dproj, toDouble_pr₁_assoc, toDual_ρ]

@[simp]
lemma res_toDouble_s₁ : res O (toDouble O f x y hx hy) (s₁ O T) = x := by
  rw [s₁, ← res_comp, toDouble_pr₁, res_toDual_t]

@[simp]
lemma res_toDouble_s₂ : res O (toDouble O f x y hx hy) (s₂ O T) = y := res_toDual_t ..

end toDouble

variable (T) in
/-- The map `τ : I(I(T)) ⟶ I(T)` given by the product `t t'`. -/
def τ : double O T ⟶ dual O T := toDual O (dproj O T) (s₁ O T * s₂ O T) (s₁_mul_s₂_sq O)

@[reassoc (attr := simp)]
lemma τ_ρ : τ O T ≫ ρ O T (O.obj (op T)) = dproj O T := toDual_ρ ..

@[simp]
lemma res_τ_t : res O (τ O T) (t O T) = s₁ O T * s₂ O T := res_toDual_t ..

variable (T) in
/-- The exchange of the two coordinates of `I(I(T))`. -/
def swap : double O T ⟶ double O T :=
  toDouble O (dproj O T) (s₂ O T) (s₁ O T) (s₂_mul_s₂ O) (s₁_mul_s₁ O)

@[reassoc (attr := simp)]
lemma swap_dproj : swap O T ≫ dproj O T = dproj O T := toDouble_dproj ..

@[simp]
lemma res_swap_s₁ : res O (swap O T) (s₁ O T) = s₂ O T := res_toDouble_s₁ ..

@[simp]
lemma res_swap_s₂ : res O (swap O T) (s₂ O T) = s₁ O T := res_toDouble_s₂ ..

@[reassoc (attr := simp)]
lemma swap_pr₁ : swap O T ≫ pr₁ O T = pr₂ O T :=
  dual_hom_ext (by simp) (by rw [res_comp, res_pr₁_t, res_swap_s₁, res_pr₂_t])

@[reassoc (attr := simp)]
lemma swap_pr₂ : swap O T ≫ pr₂ O T = pr₁ O T :=
  dual_hom_ext (by simp) (by rw [res_comp, res_pr₂_t, res_swap_s₂, res_pr₁_t])

@[reassoc (attr := simp)]
lemma swap_τ : swap O T ≫ τ O T = τ O T :=
  dual_hom_ext (by simp) (by
    rw [res_comp, res_τ_t, map_mul, res_swap_s₁, res_swap_s₂, mul_comm])

variable (T) in
/-- The inclusion of the first axis `t' = 0` in `I(I(T))`. -/
abbrev axis₁ : dual O T ⟶ double O T := zero O (dual O T) (O.obj (op (dual O T)))

variable (T) in
/-- The inclusion of the second axis `t = 0` in `I(I(T))`. -/
def axis₂ : dual O T ⟶ double O T := dualMap O (zero O T (O.obj (op T)))

@[reassoc (attr := simp)]
lemma axis₁_pr₁ : axis₁ O T ≫ pr₁ O T = 𝟙 _ := zero_ρ ..

@[reassoc (attr := simp)]
lemma axis₂_pr₂ : axis₂ O T ≫ pr₂ O T = 𝟙 _ := by
  rw [axis₂, pr₂, ← dualMap_comp, zero_ρ, dualMap_id]

@[reassoc (attr := simp)]
lemma axis₂_pr₁ : axis₂ O T ≫ pr₁ O T = ρ O T (O.obj (op T)) ≫ zero O T (O.obj (op T)) :=
  dualMap_ρ ..

@[reassoc (attr := simp)]
lemma axis₁_pr₂ : axis₁ O T ≫ pr₂ O T = ρ O T (O.obj (op T)) ≫ zero O T (O.obj (op T)) :=
  zero_dualMap ..

@[simp]
lemma res_axis₁_s₁ : res O (axis₁ O T) (s₁ O T) = t O T := by
  rw [s₁, ← res_comp, axis₁_pr₁, res_id]

@[simp]
lemma res_axis₁_s₂ : res O (axis₁ O T) (s₂ O T) = 0 := res_zero_t ..

@[simp]
lemma res_axis₂_s₂ : res O (axis₂ O T) (s₂ O T) = t O T := res_dualMap_t ..

@[simp]
lemma res_axis₂_s₁ : res O (axis₂ O T) (s₁ O T) = 0 := by
  rw [s₁, ← res_comp, axis₂_pr₁, res_comp, res_zero_t, map_zero]

@[reassoc (attr := simp)]
lemma axis₁_τ : axis₁ O T ≫ τ O T = ρ O T (O.obj (op T)) ≫ zero O T (O.obj (op T)) :=
  dual_hom_ext (by rw [Category.assoc, τ_ρ, dproj, axis₁_pr₁_assoc, Category.assoc, zero_ρ,
    Category.comp_id]) (by
    rw [res_comp, res_τ_t, map_mul, res_axis₁_s₂, mul_zero, res_comp, res_zero_t, map_zero])

@[reassoc (attr := simp)]
lemma axis₂_τ : axis₂ O T ≫ τ O T = ρ O T (O.obj (op T)) ≫ zero O T (O.obj (op T)) :=
  dual_hom_ext (by rw [Category.assoc, τ_ρ, dproj, axis₂_pr₁_assoc, Category.assoc, zero_ρ]) (by
    rw [res_comp, res_τ_t, map_mul, res_axis₂_s₁, zero_mul, res_comp, res_zero_t, map_zero])

/-- `I(I(T')) = T' ×_T I(I(T))`. -/
lemma isPullback_double (f : T' ⟶ T) :
    IsPullback (dualMap O (dualMap O f)) (dproj O T') (dproj O T) f :=
  (isPullback_dualMap O (dualMap O f)).paste_vert (isPullback_dualMap O f)

@[simp]
lemma res_double_s₁ (f : T' ⟶ T) : res O (dualMap O (dualMap O f)) (s₁ O T) = s₁ O T' := by
  rw [s₁, ← res_comp, dualMap_ρ, res_comp, res_dualMap_t]
  rfl

@[simp]
lemma res_double_s₂ (f : T' ⟶ T) : res O (dualMap O (dualMap O f)) (s₂ O T) = s₂ O T' :=
  res_dualMap_t ..

@[reassoc]
lemma dualMap_τ (f : T' ⟶ T) :
    τ O T' ≫ dualMap O f = dualMap O (dualMap O f) ≫ τ O T := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, dualMap_ρ, τ_ρ_assoc, Category.assoc, τ_ρ, (isPullback_double O f).w]
  · rw [res_comp, res_dualMap_t, res_τ_t, res_comp, res_τ_t, map_mul, res_double_s₁, res_double_s₂]

@[reassoc]
lemma swap_dualMap (f : T' ⟶ T) :
    swap O T' ≫ dualMap O (dualMap O f) = dualMap O (dualMap O f) ≫ swap O T := by
  refine double_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, swap_dproj, (isPullback_double O f).w, swap_dproj_assoc]
  · rw [res_comp, res_comp, res_double_s₁, res_swap_s₁, res_swap_s₁, res_double_s₂]
  · rw [res_comp, res_comp, res_double_s₂, res_swap_s₂, res_swap_s₂, res_double_s₁]

end Dual

section Cross

variable {T T' : C}

variable (T) in
/-- The union of the two axes `t' = 0` and `t = 0` of `I(I(T))`: its functions are
`a + b ε₁ + c ε₂`, where all products of `ε₁` and `ε₂` vanish. -/
abbrev cross : C := I O T (O.obj (op T) × O.obj (op T))

variable (T) in
/-- The inclusion of the cross in `I(I(T))`. -/
def crossι : cross O T ⟶ double O T :=
  toDouble O (ρ O T _) (coord T _ (1, 0)) (coord T _ (0, 1)) (coord_mul_coord _ _)
    (coord_mul_coord _ _)

variable (T) in
/-- The inclusion of the first axis in the cross. -/
abbrev crossAxis₁ : dual O T ⟶ cross O T := mapLin O (LinearMap.fst (O.obj (op T)) _ _)

variable (T) in
/-- The inclusion of the second axis in the cross. -/
abbrev crossAxis₂ : dual O T ⟶ cross O T := mapLin O (LinearMap.snd (O.obj (op T)) _ _)

variable (T) in
/-- The map from the cross to `I(T)` given by `ε₁ + ε₂`. It is the identity on both axes. -/
abbrev crossFold : cross O T ⟶ dual O T :=
  mapLin O (LinearMap.id.prod LinearMap.id)

@[reassoc (attr := simp)]
lemma crossι_dproj : crossι O T ≫ dproj O T = ρ O T _ := toDouble_dproj ..

@[simp]
lemma res_crossι_s₁ : res O (crossι O T) (s₁ O T) = coord T _ (1, 0) := res_toDouble_s₁ ..

@[simp]
lemma res_crossι_s₂ : res O (crossι O T) (s₂ O T) = coord T _ (0, 1) := res_toDouble_s₂ ..

@[reassoc (attr := simp)]
lemma crossAxis₁_crossι : crossAxis₁ O T ≫ crossι O T = axis₁ O T := by
  refine double_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, crossι_dproj, mapLin_ρ, dproj, axis₁_pr₁_assoc]
  · rw [res_comp, res_crossι_s₁, res_mapLin_coord, res_axis₁_s₁]
    rfl
  · rw [res_comp, res_crossι_s₂, res_mapLin_coord, res_axis₁_s₂]
    exact map_zero _

@[reassoc (attr := simp)]
lemma crossAxis₂_crossι : crossAxis₂ O T ≫ crossι O T = axis₂ O T := by
  refine double_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, crossι_dproj, mapLin_ρ, dproj, axis₂_pr₁_assoc, zero_ρ, Category.comp_id]
  · rw [res_comp, res_crossι_s₁, res_mapLin_coord, res_axis₂_s₁]
    exact map_zero _
  · rw [res_comp, res_crossι_s₂, res_mapLin_coord, res_axis₂_s₂]
    rfl

@[reassoc (attr := simp)]
lemma crossι_τ : crossι O T ≫ τ O T = ρ O T _ ≫ zero O T (O.obj (op T)) := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, τ_ρ, crossι_dproj, Category.assoc, zero_ρ, Category.comp_id]
  · rw [res_comp, res_τ_t, map_mul, res_crossι_s₁, res_crossι_s₂, coord_mul_coord, res_comp,
      res_zero_t, map_zero]

@[reassoc (attr := simp)]
lemma crossAxis₁_crossFold : crossAxis₁ O T ≫ crossFold O T = 𝟙 _ := by
  rw [← mapLin_comp, LinearMap.fst_prod, mapLin_id]

@[reassoc (attr := simp)]
lemma crossAxis₂_crossFold : crossAxis₂ O T ≫ crossFold O T = 𝟙 _ := by
  rw [← mapLin_comp, LinearMap.snd_prod, mapLin_id]

/-- The map of crosses defined by `f : T' ⟶ T`. -/
def crossMap (f : T' ⟶ T) : cross O T' ⟶ cross O T :=
  map O f ((res O f).toAddMonoidHom.prodMap (res O f).toAddMonoidHom) (fun a m ↦ by
    ext <;> exact map_mul (res O f) _ _)

@[reassoc]
lemma crossι_dualMap (f : T' ⟶ T) :
    crossι O T' ≫ dualMap O (dualMap O f) = crossMap O f ≫ crossι O T := by
  have h₁ : ((res O f).toAddMonoidHom.prodMap (res O f).toAddMonoidHom) (1, 0) = (1, 0) :=
    Prod.ext (map_one (res O f)) (map_zero (res O f))
  have h₂ : ((res O f).toAddMonoidHom.prodMap (res O f).toAddMonoidHom) (0, 1) = (0, 1) :=
    Prod.ext (map_zero (res O f)) (map_one (res O f))
  refine double_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, crossι_dproj, (isPullback_double O f).w, crossι_dproj_assoc,
      crossMap, map_ρ]
  · rw [res_comp, res_comp, res_double_s₁, res_crossι_s₁, res_crossι_s₁, crossMap, res_map_coord,
      h₁]
  · rw [res_comp, res_comp, res_double_s₂, res_crossι_s₂, res_crossι_s₂, crossMap, res_map_coord,
      h₂]

end Cross

/-- The functions on `I(T, M)`, for `M` free of finite type, are the sums `a + m` with `a ∈ O(T)`
and `m ∈ M`, in a unique way. This holds for schemes. -/
class IsSplit : Prop where
  bijective (T : C) (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M]
    [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] :
    Function.Bijective fun p : O.obj (op T) × M ↦ res O (ρ O T M) p.1 + coord T M p.2

end SquareZero

end CategoryTheory
