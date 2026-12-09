/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.AffineTangentVectors
import SGA.SGA3.ExposeI.VectorGroups
import SGA.Foundations.GroupScheme.LieAffineScheme


/-!
# SGA 3, Exposé II, 3.3.1 for affine schemes: `L^u_{X/S} = V(m/m²)`

Let `X = Spec A` over `S = Spec R` and `u : A → R` a section (an `S`-point of `X`); `m = ker u`.

* `sectionDerivationsEquivCotangent`: the derivations `D : A → B` at `u` (`D(ab) = u(a) D(b) +
  u(b) D(a)`) are the `R`-linear maps `m/m² → B` (as `pointDerivationsEquivCotangent`, which is
  the case of the counit of a bialgebra).
* `tangentSectionEquivCotangent`: the tangent vectors of `X` at the point `u_T` with values in
  `O(T)` are the `R`-linear maps `m/m² → O(T)`, in any category with split square-zero
  thickenings (`algHomFunctor`).
* `tangentSectionEquivVectorFibration`: **II 3.3.1**, for schemes over `Spec R`:
  `L^u_{X/S}(T) ≅ V(m/m²)(T)`.

SGA's example, `L^u_{X/k} = V(m/m²) = W(t)` for a rational point of an algebraic scheme over a
field, is this with `R = k`. It is natural in `T` (`tangentSectionEquivVectorFibration_naturality`,
with `restrictSectionTangent`). Missing: `X` not affine (SGA's `m` is the ideal of the locally
closed image of `u`).
-/

universe w v u

namespace SGA.SGA3.ExposeII

section SectionCotangent

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] (u : A →ₐ[R] R)
  (B : Type w) [CommRing B] [Algebra R B]

/-- The derivations at a section `u` (a rational point) with values in `B`: the `R`-linear
`D : A → B` with `D(ab) = u(a) D(b) + u(b) D(a)`. -/
def sectionDerivations : Submodule B (A →ₗ[R] B) where
  carrier := {D | ∀ a b, D (a * b) = algebraMap R B (u a) * D b + algebraMap R B (u b) * D a}
  add_mem' {D E} hD hE a b := by
    simp only [LinearMap.add_apply, hD a b, hE a b]
    ring
  zero_mem' a b := by simp
  smul_mem' c D hD a b := by
    simp only [LinearMap.smul_apply, hD a b, smul_eq_mul]
    ring

variable {u B}

/-- `a - u(a)` is in the ideal `m = ker u`. -/
def subSection : A →ₗ[R] RingHom.ker u where
  toFun a := ⟨a - algebraMap R A (u a), by
    change u (a - algebraMap R A (u a)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
  map_add' a b := Subtype.ext (by
    simp only [map_add, Submodule.coe_add]
    ring)
  map_smul' r a := Subtype.ext (by
    change r • a - algebraMap R A (u (r • a)) = r • (a - algebraMap R A (u a))
    rw [map_smul, smul_sub, smul_eq_mul, map_mul, Algebra.smul_def r (algebraMap R A _)])

/-- `a - u(a) = a` for `a ∈ m`. -/
lemma subSection_coe (a : RingHom.ker u) : subSection (u := u) (a : A) = a := by
  refine Subtype.ext ?_
  change (a : A) - algebraMap R A (u (a : A)) = a
  rw [show u (a : A) = 0 from a.2, map_zero, sub_zero]

/-- A derivation at `u` vanishes on `1`. -/
lemma sectionDerivations_one {D : A →ₗ[R] B} (hD : D ∈ sectionDerivations u B) : D 1 = 0 := by
  have := hD 1 1
  rw [map_one, map_one, one_mul, one_mul] at this
  exact left_eq_add.mp this

/-- The linear map `m/m² → B` defined by a derivation at `u`. -/
def sectionDerivationsToCotangent (D : sectionDerivations u B) :
    (RingHom.ker u).Cotangent →ₗ[R] B :=
  Ideal.Cotangent.lift (D.1 ∘ₗ ((RingHom.ker u).subtype.restrictScalars R)) fun x y ↦ by
    change D.1 ((x : A) * (y : A)) = 0
    rw [D.2 x y, show u (x : A) = 0 from x.2, show u (y : A) = 0 from y.2, map_zero, zero_mul,
      zero_mul, add_zero]

variable (u B) in
/-- **II 3.3.1** (algebra): the derivations at a section `u` with values in `B` are the `R`-linear
maps `m/m² → B`, `m = ker u`. -/
noncomputable def sectionDerivationsEquivCotangent :
    sectionDerivations u B ≃ₗ[B] ((RingHom.ker u).Cotangent →ₗ[R] B) :=
  .ofBijective
    { toFun := sectionDerivationsToCotangent
      map_add' := fun D E ↦ LinearMap.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := (RingHom.ker u).toCotangent_surjective x
        rfl
      map_smul' := fun c D ↦ LinearMap.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := (RingHom.ker u).toCotangent_surjective x
        rfl }
    ⟨fun D E h ↦ Subtype.ext (LinearMap.ext fun a ↦ by
      have h' : D.1 (subSection (u := u) a : A) = E.1 (subSection (u := u) a : A) :=
        congr($h ((RingHom.ker u).toCotangent (subSection a)))
      have e (F : sectionDerivations u B) : F.1 (subSection (u := u) a : A) = F.1 a := by
        change F.1 (a - algebraMap R A (u a)) = _
        rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, sectionDerivations_one F.2,
          smul_zero, sub_zero]
      rw [← e D, h', e E]), fun f ↦ by
      let D : A →ₗ[R] B := f ∘ₗ ((RingHom.ker u).toCotangent.restrictScalars R) ∘ₗ subSection
      refine ⟨⟨D, fun a b ↦ ?_⟩, LinearMap.ext fun x ↦ ?_⟩
      · have key : (RingHom.ker u).toCotangent (subSection (u := u) (a * b)) =
            u a • (RingHom.ker u).toCotangent (subSection b) +
            u b • (RingHom.ker u).toCotangent (subSection a) := by
          have h₀ : (RingHom.ker u).toCotangent
              ((subSection (u := u) a : A) • subSection (u := u) b) = 0 := by
            rw [Ideal.toCotangent_eq_zero, pow_two]
            exact Ideal.mul_mem_mul (subSection a).2 (subSection b).2
          have h₁ : subSection (u := u) (a * b) = (subSection (u := u) a : A) • subSection b +
              (u a • subSection b + u b • subSection a) := by
            refine Subtype.ext ?_
            change a * b - algebraMap R A (u (a * b)) =
              (a - algebraMap R A (u a)) * (b - algebraMap R A (u b)) +
              (u a • (b - algebraMap R A (u b)) + u b • (a - algebraMap R A (u a)))
            rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
            ring
          rw [h₁, map_add, h₀, zero_add, map_add]
          rfl
        change f ((RingHom.ker u).toCotangent (subSection (a * b))) =
          algebraMap R B (u a) * f ((RingHom.ker u).toCotangent (subSection b)) +
          algebraMap R B (u b) * f ((RingHom.ker u).toCotangent (subSection a))
        rw [key, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      · obtain ⟨x, rfl⟩ := (RingHom.ker u).toCotangent_surjective x
        change f ((RingHom.ker u).toCotangent (subSection (x : A))) = _
        rw [subSection_coe]⟩

end SectionCotangent

section Tangent

open Opposite CategoryTheory SquareZero

variable {C : Type u} [Category.{v} C] {R A : Type w} [CommRing R] [CommRing A] [Algebra R A]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} [OverRing R O] [SquareZero O] [IsSplit O] (T : C)
  (u : A →ₐ[R] R)

/-- The point `u_T` of `X = Spec A` over `T` defined by a section `u : A → R`. -/
def sectionPoint : A →ₐ[R] O.obj (op T) := (Algebra.ofId R (O.obj (op T))).comp u

omit [SquareZero O] [IsSplit O] in
/-- The value of `u_T` at `a` is `u(a)`, seen in `O(T)`. -/
lemma sectionPoint_apply (a : A) :
    sectionPoint (O := O) T u a = algebraMap R (O.obj (op T)) (u a) := rfl

/-- **II 3.3.1** for `X = Spec A` over `R` with a section `u` (`m = ker u`): the tangent vectors
of `X` at `u_T` with values in `O(T)` are the `R`-linear maps `m/m² → O(T)`; so `L^u_{X/S}` is
`V(m/m²)` on points. -/
noncomputable def tangentSectionEquivCotangent :
    TangentAt O (algHomFunctor R A O) (sectionPoint (O := O) T u) (O.obj (op T)) ≃
      ((RingHom.ker u).Cotangent →ₗ[R] O.obj (op T)) := by
  letI : Module A (O.obj (op T)) := Module.compHom _ (sectionPoint (O := O) T u).toRingHom
  haveI : IsScalarTower R A (O.obj (op T)) := ⟨fun r a m ↦ by
    change (sectionPoint (O := O) T u) (r • a) * m = r • ((sectionPoint (O := O) T u) a * m)
    rw [map_smul, smul_mul_assoc]⟩
  let e : Derivation R A (O.obj (op T)) ≃ sectionDerivations u (O.obj (op T)) :=
    { toFun D := ⟨D.toLinearMap, fun a b ↦ D.leibniz a b⟩
      invFun D :=
        { toLinearMap := D.1
          map_one_eq_zero' := sectionDerivations_one D.2
          leibniz' a b := D.2 a b }
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (tangentEquivDerivation (fun a m ↦ rfl)).trans
    (e.trans (sectionDerivationsEquivCotangent u _).toEquiv)

variable {u} in
/-- `tangentSectionEquivCotangent` sends `v` to the map `[a] ↦ D_v(a)`. -/
lemma tangentSectionEquivCotangent_apply
    (v : TangentAt O (algHomFunctor R A O) (sectionPoint (O := O) T u) (O.obj (op T)))
    (a : RingHom.ker u) :
    tangentSectionEquivCotangent T u v ((RingHom.ker u).toCotangent a) = tangentDerivFun v a :=
  rfl

/-- Restricting a tangent vector along `f : T' ⟶ T` (and `k : M → M'` over `f`) restricts its
derivation: `D_{f^* y} = k ∘ D_y`. -/
lemma tangentDerivFun_restrict {T' : C} (f : T' ⟶ T) {x : A →ₐ[R] O.obj (op T)}
    {M M' : Type w} [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup M']
    [Module (O.obj (op T')) M'] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
    [Module.Free (O.obj (op T')) M'] [Module.Finite (O.obj (op T')) M'] (k : M →+ M')
    (hk : ∀ (a : O.obj (op T)) m, k (a • m) = res O f a • k m)
    {x' : A →ₐ[R] O.obj (op T')} (h : (algHomFunctor R A O).map f.op x = x')
    (y : TangentAt O (algHomFunctor R A O) x M) (a : A) :
    tangentDerivFun (⟨(TangentAt.restrict f k hk y).1, (TangentAt.restrict f k hk y).2.trans h⟩ :
      TangentAt O (algHomFunctor R A O) x' M') a = k (tangentDerivFun y a) := by
  refine tangentDerivFun_eq ?_
  change res O (SquareZero.map O f k hk) (asAlgHom y.1 a) = _
  rw [tangent_apply, map_add, res_map_coord, ← h, ← res_comp, SquareZero.map_ρ, res_comp]
  rfl

end Tangent

section Schemes

open Opposite CategoryTheory AlgebraicGeometry

variable {R A : Type w} [CommRing R] [CommRing A] [Algebra R A] (T : Over (Spec (.of R)))
  (u : A →ₐ[R] R)

/-- **II 3.3.1** for `X = Spec A` over `S = Spec R` with a section `u` (`m = ker u`): the tangent
vectors of `X` at `u_T` (`L^u_{X/S}(T)`) are the `T`-points of the vector fibration `V(m/m²)`. -/
noncomputable def tangentSectionEquivVectorFibration :
    TangentAt (structureRing (Spec (.of R))) (algHomFunctor R A (structureRing (Spec (.of R))))
        (sectionPoint T u) ((structureRing (Spec (.of R))).obj (op T)) ≃
      (T ⟶ ExposeI.vectorFibration R (RingHom.ker u).Cotangent) :=
  ((tangentSectionEquivCotangent T u).trans (ExposeI.semilinearEquivLinear T).symm).trans
    (ExposeI.vectorFibrationPoints T).symm

/-- The point `u_{T'}` is the restriction of `u_T` along `T' ⟶ T`. -/
lemma algHomFunctor_map_sectionPoint {T T' : Over (Spec (.of R))} (g : T' ⟶ T) :
    (algHomFunctor R A (structureRing (Spec (.of R)))).map g.op (sectionPoint T u) =
      sectionPoint T' u :=
  AlgHom.ext fun a ↦ (OverRing.map R (structureRing (Spec (.of R))) g.op).commutes (u a)

/-- The restriction of a tangent vector at `u_T` along `T' ⟶ T`, as a tangent vector at
`u_{T'}`. -/
noncomputable def restrictSectionTangent {T T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (v : TangentAt (structureRing (Spec (.of R))) (algHomFunctor R A (structureRing (Spec (.of R))))
      (sectionPoint T u) ((structureRing (Spec (.of R))).obj (op T))) :
    TangentAt (structureRing (Spec (.of R))) (algHomFunctor R A (structureRing (Spec (.of R))))
      (sectionPoint T' u) ((structureRing (Spec (.of R))).obj (op T')) :=
  have r := TangentAt.restrict g (SquareZero.res (structureRing (Spec (.of R))) g).toAddMonoidHom
    (fun a m ↦ map_mul (SquareZero.res (structureRing (Spec (.of R))) g) a m) v
  ⟨r.1, r.2.trans (algHomFunctor_map_sectionPoint u g)⟩

/-- **II 3.3.1**, naturality: `L^u_{X/S}(T) ≅ V(m/m²)(T)` is compatible with base change
`T' ⟶ T`. -/
lemma tangentSectionEquivVectorFibration_naturality {T T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (v : TangentAt (structureRing (Spec (.of R))) (algHomFunctor R A (structureRing (Spec (.of R))))
      (sectionPoint T u) ((structureRing (Spec (.of R))).obj (op T))) :
    tangentSectionEquivVectorFibration T' u (restrictSectionTangent u g v) =
      g ≫ tangentSectionEquivVectorFibration T u v := by
  apply (ExposeI.vectorFibrationPoints T').injective
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := (RingHom.ker u).toCotangent_surjective w
  rw [ExposeI.vectorFibrationPoints_comp]
  simp only [tangentSectionEquivVectorFibration, Equiv.trans_apply, Equiv.apply_symm_apply]
  change tangentSectionEquivCotangent T' u (restrictSectionTangent u g v)
      ((RingHom.ker u).toCotangent a) =
    (ConcreteCategory.hom g.left.appTop)
      (tangentSectionEquivCotangent T u v ((RingHom.ker u).toCotangent a))
  rw [tangentSectionEquivCotangent_apply, tangentSectionEquivCotangent_apply]
  exact tangentDerivFun_restrict T g _ _ (algHomFunctor_map_sectionPoint u g) v a

end Schemes

end SGA.SGA3.ExposeII
