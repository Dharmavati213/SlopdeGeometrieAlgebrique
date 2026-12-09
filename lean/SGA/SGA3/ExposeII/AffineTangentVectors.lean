/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieAffine
import SGA.Foundations.GroupScheme.TangentFunctor
import SGA.Foundations.GroupScheme.LieUnits
import Mathlib.RingTheory.Kaehler.Basic


/-!
# SGA 3, Exposé II, 3.3 for affine schemes, fibre by fibre

`C` is a category with a ring functor `O` with values in `R`-algebras and split square-zero
thickenings `I(T, M)` (`SquareZero`, `IsSplit`), for example schemes over `Spec R`. `X = Spec A`
is the functor `T ↦ Hom_R(A, O(T))` (`algHomFunctor`). Fix `x ∈ X(T)` and a free `O(T)`-module
`M` of finite type, an `A`-module through `x`.

* `tangentEquivDerivation`: the tangent vectors of `X` at `x` with values in `M` (the points
  `y ∈ X(I(T, M))` over `x`) are the `R`-derivations `D : A → M`, by `y = x + D`.
* `tangentEquivKaehler`: **II 3.3** over `x`. They are the `A`-linear maps `Ω_{A/R} → M`: `T_{X/S}`
  is `V(Ω_{X/S})` on points over `x` (for `V`, see `ExposeI/VectorGroups`).

* `conditionE_algHomFunctor`: **II 3.5**, `X = Spec A` satisfies condition (E).
* `tangentDerivFun_add_tangent`, `tangentDerivFun_smul_tangent`: **II 3.6.1** over `x`. The module
  structure of the tangent vectors (II 3.6, from (E)) is that of the derivations.

For `M = O(T)`, the whole tangent bundle as a functor, natural in `T` and compatible with the
projection to `X`, is `TangentBundleAffine` (`tangentBundleEquiv`); at a section,
`SectionTangentVectors`. Missing: the statements for general `M` as isomorphisms of functors over
`X`.
-/

universe w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] (R A : Type w) [CommRing R] [CommRing A] [Algebra R A]
  (O : Cᵒᵖ ⥤ CommRingCat.{w}) [OverRing R O]

/-- The functor of points `T ↦ Hom_R(A, O(T))` of the affine scheme `Spec A`. -/
abbrev algHomFunctor : Cᵒᵖ ⥤ Type w where
  obj U := A →ₐ[R] O.obj U
  map f := ↾fun g ↦ (OverRing.map R O f).comp g
  map_id U := by
    ext g a
    exact congr(($(O.map_id U)).hom (g a))
  map_comp f f' := by
    ext g a
    exact congr(($(O.map_comp f f')).hom (g a))

variable {R A O}

/-- A point of `algHomFunctor`, as a homomorphism of algebras. -/
def asAlgHom {U : Cᵒᵖ} (y : (algHomFunctor R A O).obj U) : A →ₐ[R] O.obj U := y

lemma asAlgHom_map {U V : Cᵒᵖ} (f : U ⟶ V) (y : (algHomFunctor R A O).obj U) (a : A) :
    asAlgHom ((algHomFunctor R A O).map f y) a = (O.map f).hom (asAlgHom y a) := rfl

variable [SquareZero O] [IsSplit O] {T : C} (x : A →ₐ[R] O.obj (op T))
  (M : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] [Module.Free (O.obj (op T)) M]
  [Module.Finite (O.obj (op T)) M]

omit [SquareZero O] [IsSplit O] in
lemma res_algebraMap' {T' : C} (f : T' ⟶ T) (r : R) :
    res O f (algebraMap R (O.obj (op T)) r) = algebraMap R (O.obj (op T')) r :=
  OverRing.map_algebraMap f.op r

variable {x M}

lemma exists_tangent_eq (y : TangentAt O (algHomFunctor R A O) x M) (a : A) :
    ∃ m : M, asAlgHom y.1 a = res O (ρ O T M) (x a) + coord T M m := by
  obtain ⟨⟨b, m⟩, h⟩ := (IsSplit.bijective (O := O) T M).2 (asAlgHom y.1 a)
  change res O (ρ O T M) b + coord T M m = _ at h
  have h₀ := congrArg (res O (zero O T M)) h
  rw [map_add, res_zero_ρ, res_zero_coord, add_zero] at h₀
  have hy : res O (zero O T M) (asAlgHom y.1 a) = x a := congr(asAlgHom $(y.2) a)
  rw [hy] at h₀
  exact ⟨m, by rw [← h, h₀]⟩

/-- The component `D(a) ∈ M` of a tangent vector `y = x + D`. -/
noncomputable def tangentDerivFun (y : TangentAt O (algHomFunctor R A O) x M) (a : A) : M :=
  (exists_tangent_eq y a).choose

lemma tangent_apply (y : TangentAt O (algHomFunctor R A O) x M) (a : A) :
    asAlgHom y.1 a =
      res O (ρ O T M) (x a) + coord T M (tangentDerivFun y a) :=
  (exists_tangent_eq y a).choose_spec

omit [IsSplit O] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] in
lemma coord_injective' [IsSplit O] [Module.Free (O.obj (op T)) M]
    [Module.Finite (O.obj (op T)) M] : Function.Injective (coord (O := O) T M) := by
  intro a b h
  have := (IsSplit.bijective (O := O) T M).1 (a₁ := (0, a)) (a₂ := (0, b)) (by simpa using h)
  exact congr(($this).2)

lemma tangentDerivFun_eq {y : TangentAt O (algHomFunctor R A O) x M} {a : A} {m : M}
    (h : asAlgHom y.1 a = res O (ρ O T M) (x a) + coord T M m) :
    tangentDerivFun y a = m := by
  rw [tangent_apply] at h
  exact coord_injective' (add_left_cancel h)

lemma tangentDerivFun_add (y : TangentAt O (algHomFunctor R A O) x M) (a b : A) :
    tangentDerivFun y (a + b) = tangentDerivFun y a + tangentDerivFun y b :=
  tangentDerivFun_eq (by
    rw [map_add, tangent_apply, tangent_apply, map_add, map_add, map_add]
    abel)

lemma tangentDerivFun_algebraMap (y : TangentAt O (algHomFunctor R A O) x M) (r : R) :
    tangentDerivFun y (algebraMap R A r) = 0 :=
  tangentDerivFun_eq (by
    rw [AlgHom.commutes, AlgHom.commutes, res_algebraMap', map_zero, add_zero])

lemma tangentDerivFun_mul (y : TangentAt O (algHomFunctor R A O) x M) (a b : A) :
    tangentDerivFun y (a * b) = x a • tangentDerivFun y b + x b • tangentDerivFun y a :=
  tangentDerivFun_eq (by
    rw [map_mul, tangent_apply, tangent_apply, map_mul, map_mul, map_add, coord_smul,
      coord_smul, mul_add, add_mul, add_mul, coord_mul_coord]
    ring)

lemma tangentDerivFun_map {N : Type w} [AddCommGroup N] [Module (O.obj (op T)) N]
    [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]
    (g : M →ₗ[O.obj (op T)] N) (y : TangentAt O (algHomFunctor R A O) x M) (a : A) :
    tangentDerivFun (TangentAt.map g y) a = g (tangentDerivFun y a) :=
  tangentDerivFun_eq (by
    change res O (mapLin O g) (asAlgHom y.1 a) = _
    rw [tangent_apply, map_add, res_mapLin_ρ, res_mapLin_coord])

omit [IsSplit O] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] in
/-- The tangent vector `x + D` of an additive map `D : A → M` which is a derivation over `x`. -/
noncomputable def tangentOfFun (D : A →+ M) (h₁ : ∀ r, D (algebraMap R A r) = 0)
    (h₂ : ∀ a b, D (a * b) = x a • D b + x b • D a) : TangentAt O (algHomFunctor R A O) x M :=
  ⟨{ toFun a := res O (ρ O T M) (x a) + coord T M (D a)
     map_one' := by rw [map_one, map_one, ← map_one (algebraMap R A), h₁, map_zero, add_zero]
     map_mul' a b := by
       rw [map_mul, map_mul, h₂, map_add, coord_smul, coord_smul, add_mul, mul_add, mul_add,
         coord_mul_coord]
       ring
     map_zero' := by rw [map_zero, map_zero, map_zero, map_zero, add_zero]
     map_add' a b := by
       rw [map_add, map_add, map_add, map_add]
       abel
     commutes' r := by rw [x.commutes, res_algebraMap', h₁, map_zero, add_zero] }, by
    change asAlgHom ((algHomFunctor R A O).map (zero O T M).op _) = x
    refine AlgHom.ext fun a ↦ ?_
    change res O (zero O T M) (res O (ρ O T M) (x a) + coord T M (D a)) = x a
    rw [map_add, res_zero_ρ, res_zero_coord, add_zero]⟩

omit [IsSplit O] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] in
lemma asAlgHom_tangentOfFun (D : A →+ M) (h₁ : ∀ r, D (algebraMap R A r) = 0)
    (h₂ : ∀ a b, D (a * b) = x a • D b + x b • D a) (a : A) :
    asAlgHom (tangentOfFun D h₁ h₂).1 a = res O (ρ O T M) (x a) + coord T M (D a) := rfl

lemma tangentDerivFun_tangentOfFun (D : A →+ M) (h₁ : ∀ r, D (algebraMap R A r) = 0)
    (h₂ : ∀ a b, D (a * b) = x a • D b + x b • D a) (a : A) :
    tangentDerivFun (tangentOfFun D h₁ h₂) a = D a :=
  tangentDerivFun_eq (asAlgHom_tangentOfFun D h₁ h₂ a)

lemma tangent_ext {y z : TangentAt O (algHomFunctor R A O) x M}
    (h : ∀ a, tangentDerivFun y a = tangentDerivFun z a) : y = z :=
  TangentAt.ext (AlgHom.ext fun a ↦ by
    change asAlgHom y.1 a = asAlgHom z.1 a
    rw [tangent_apply, tangent_apply, h])

/-- The additive map `D : A → M` of a tangent vector. -/
noncomputable def tangentDerivAddHom (y : TangentAt O (algHomFunctor R A O) x M) : A →+ M where
  toFun := tangentDerivFun y
  map_zero' := by simpa using tangentDerivFun_algebraMap y 0
  map_add' := tangentDerivFun_add y

section ConditionE

/-- **II 3.5** for `X = Spec A`: `X` satisfies condition (E). -/
instance conditionE_algHomFunctor : ConditionE O (algHomFunctor R A O) where
  ext {T M N _ _ _ _ _ _ _ _ y z} h₁ h₂ := AlgHom.ext fun a ↦
    ConditionE.ext (O := O) (X := O ⋙ forget CommRingCat) (x := asAlgHom y a)
      (y := asAlgHom z a) congr(asAlgHom $h₁ a) congr(asAlgHom $h₂ a)
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    let x₀ : A →ₐ[R] O.obj (op T) := asAlgHom ((algHomFunctor R A O).map (zero O T M).op a)
    let va : TangentAt O (algHomFunctor R A O) x₀ M := ⟨a, rfl⟩
    let vb : TangentAt O (algHomFunctor R A O) x₀ N := ⟨b, h.symm⟩
    let D : A →+ M × N := (tangentDerivAddHom va).prod (tangentDerivAddHom vb)
    let w := tangentOfFun (x := x₀) D
      (fun r ↦ Prod.ext (tangentDerivFun_algebraMap va r) (tangentDerivFun_algebraMap vb r))
      (fun c d ↦ Prod.ext (tangentDerivFun_mul va c d) (tangentDerivFun_mul vb c d))
    refine ⟨w.1, ?_, ?_⟩
    · have := tangent_ext (y := TangentAt.map (LinearMap.fst _ M N) w) (z := va) fun r ↦ by
        rw [tangentDerivFun_map, tangentDerivFun_tangentOfFun]
        rfl
      exact congrArg Subtype.val this
    · have := tangent_ext (y := TangentAt.map (LinearMap.snd _ M N) w) (z := vb) fun r ↦ by
        rw [tangentDerivFun_map, tangentDerivFun_tangentOfFun]
        rfl
      exact congrArg Subtype.val this

/-- **II 3.6.1** for `X = Spec A`: the sum of tangent vectors (from (E)) is the sum of their
derivations. -/
lemma tangentDerivFun_add_tangent (v w : TangentAt O (algHomFunctor R A O) x M) (a : A) :
    tangentDerivFun (v + w) a = tangentDerivFun v a + tangentDerivFun w a := by
  change tangentDerivFun (TangentAt.map _ (TangentAt.pair O v w)) a = _
  have h₁ := tangentDerivFun_map (LinearMap.fst _ M M) (TangentAt.pair O v w) a
  have h₂ := tangentDerivFun_map (LinearMap.snd _ M M) (TangentAt.pair O v w) a
  rw [TangentAt.map_fst_pair] at h₁
  rw [TangentAt.map_snd_pair] at h₂
  rw [tangentDerivFun_map, LinearMap.add_apply, h₁, h₂]

/-- **II 3.6.1** for `X = Spec A`: the multiple of a tangent vector by a function on `T` is the
multiple of its derivation. -/
lemma tangentDerivFun_smul_tangent (c : O.obj (op T)) (v : TangentAt O (algHomFunctor R A O) x M)
    (a : A) : tangentDerivFun (c • v) a = c • tangentDerivFun v a := by
  rw [TangentAt.smul_def, tangentDerivFun_map]
  rfl

end ConditionE

omit [IsSplit O] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M] in
lemma coord_algebraMap_smul [Module R M] [IsScalarTower R (O.obj (op T)) M] (r : R) (m : M) :
    coord T M (r • m) = algebraMap R (O.obj (op (I O T M))) r * coord T M m := by
  rw [← algebraMap_smul (O.obj (op T)) r m, coord_smul, res_algebraMap']

variable [Module R M] [IsScalarTower R (O.obj (op T)) M] [Module A M] [IsScalarTower R A M]
  (hx : ∀ (a : A) (m : M), a • m = x a • m)

include hx in
/-- **II 3.3**, for `X = Spec A` (fibre over `x`): the derivation `D : A → M` over `x` of a tangent
vector `y = x + D` of `X` at `x` with values in `M`. -/
noncomputable def tangentDerivation (y : TangentAt O (algHomFunctor R A O) x M) :
    Derivation R A M where
  toFun := tangentDerivFun y
  map_add' a b := tangentDerivFun_eq (by
    rw [map_add, tangent_apply, tangent_apply, map_add, map_add, map_add]
    abel)
  map_smul' r a := tangentDerivFun_eq (by
    rw [map_smul, tangent_apply, RingHom.id_apply, map_smul, coord_algebraMap_smul,
      Algebra.smul_def, Algebra.smul_def, ← res_algebraMap' (ρ O T M), map_mul, mul_add])
  map_one_eq_zero' := tangentDerivFun_eq (by rw [map_one, map_one, map_one, map_zero, add_zero])
  leibniz' a b := tangentDerivFun_eq (by
    rw [map_mul, tangent_apply, tangent_apply, map_mul, map_mul, map_add, hx, hx, coord_smul,
      coord_smul, mul_add, add_mul, add_mul, coord_mul_coord]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    ring)

include hx in
/-- The tangent vector `x + D` of `X = Spec A` at `x` defined by a derivation `D : A → M` over
`x`. -/
noncomputable def tangentOfDerivation (D : Derivation R A M) :
    TangentAt O (algHomFunctor R A O) x M :=
  tangentOfFun D.toLinearMap.toAddMonoidHom D.map_algebraMap fun a b ↦ by
    change D (a * b) = _
    rw [D.leibniz, hx, hx]
    rfl

omit [IsSplit O] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [IsScalarTower R (O.obj (op T)) M] [IsScalarTower R A M] in
lemma asAlgHom_tangentOfDerivation (D : Derivation R A M) (a : A) :
    asAlgHom (tangentOfDerivation hx D).1 a = res O (ρ O T M) (x a) + coord T M (D a) := rfl

/-- **II 3.3**, for `X = Spec A` over `R` (fibre over `x`): the tangent vectors of `X` at
`x : A → O(T)` with values in a free module `M` of finite type are the `R`-derivations `A → M`,
`M` being an `A`-module through `x`. -/
noncomputable def tangentEquivDerivation :
    TangentAt O (algHomFunctor R A O) x M ≃ Derivation R A M where
  toFun := tangentDerivation hx
  invFun := tangentOfDerivation hx
  left_inv y := TangentAt.ext (AlgHom.ext fun a ↦ (tangent_apply y a).symm)
  right_inv D := Derivation.ext fun a ↦ tangentDerivFun_eq (asAlgHom_tangentOfDerivation hx D a)

/-- **II 3.3**, for `X = Spec A` over `R` (fibre over `x`): `T_{X/S}(M)` over `x` is
`Hom_A(Ω_{A/R}, M)`, the points over `x` of the vector fibration `V(Ω_{A/R})`. -/
noncomputable def tangentEquivKaehler :
    TangentAt O (algHomFunctor R A O) x M ≃ (Ω[A⁄R] →ₗ[A] M) :=
  (tangentEquivDerivation hx).trans (KaehlerDifferential.linearMapEquivDerivation R A).toEquiv.symm


end SGA.SGA3.ExposeII
