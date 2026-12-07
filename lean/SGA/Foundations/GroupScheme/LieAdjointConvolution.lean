/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import SGA.Foundations.GroupScheme.LieAffineScheme

/-!
# The adjoint action of an affine group on its derivations at the unit

Let `A` be a commutative Hopf algebra over `R`, and `B` a commutative `R`-algebra. The points of `Spec A` with values in `B` are the
algebra maps `g : A → B`. They form a group for the convolution product; the inverse of `g` is `g ∘ S`.

* `HopfAdjoint.conj g D`: for a point `g` and a linear map `D : A → B`, the product `g * D * g⁻¹` in the convolution algebra. In
  Sweedler's notation, `(conj g D)(a) = ∑ g(a₁) D(a₂) g(S a₃)`. It is `B`-linear in `D`, and `conj (g * h) = conj g ∘ conj h`.
* `HopfAdjoint.conj_mem`: if `D` is a derivation at the unit, so is `conj g D`.
* `HopfAdjoint.comp_conj`: `conj` commutes with algebra maps `B → B'`.
* `AffineLie.pointDerivation_conj`: the link with the adjoint action of SGA 3 II 4.1 (`Lie.conj`, `Lie.Ad`). If `x ∈ Lie(G)(T)` has
  the derivation `D_x` at the unit, then `Ad(g) x` has the derivation `g * D_x * g⁻¹`.
* `LieAffineScheme.lieEquiv_Ad`: the same for the group scheme `Spec A` over `Spec R`.

## References

* SGA 3, Exposé II, 4.1, 4.11.
-/

universe w v u

open WithConv

namespace HopfAdjoint

variable {R A B B' : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B] [Algebra R B]
  [CommRing B'] [Algebra R B']

attribute [local instance] AffOver.pointsGroup

/-- `g * (g ∘ S) = 1` in the convolution algebra: `g ∘ S` is the inverse of the point `g`. -/
lemma mul_comp_antipode (g : A →ₐ[R] B) :
    toConv g.toLinearMap * toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap = 1 := by
  have h := AlgHom.toLinearMap_convMul (toConv g) (toConv g)⁻¹
  rw [mul_inv_cancel] at h
  exact h.symm

/-- The conjugate `g * D * g⁻¹` of a linear map `D : A → B` by a point `g`, in the convolution algebra. In Sweedler's notation,
`(conj g D)(a) = ∑ g(a₁) D(a₂) g(S a₃)`. -/
noncomputable def conj (g : A →ₐ[R] B) : (A →ₗ[R] B) →ₗ[B] (A →ₗ[R] B) where
  toFun D := (toConv g.toLinearMap * toConv D *
    toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap).ofConv
  map_add' D E := by
    simp only [toConv_add, mul_add, add_mul, ofConv_add]
  map_smul' b D := by
    simp only [toConv_smul, mul_smul_comm, smul_mul_assoc, ofConv_smul, RingHom.id_apply]

lemma toConv_conj (g : A →ₐ[R] B) (D : A →ₗ[R] B) :
    toConv (conj g D) = toConv g.toLinearMap * toConv D *
      toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap := rfl

/-- `conj` commutes with algebra maps `f : B → B'`. -/
lemma comp_conj (f : B →ₐ[R] B') (g : A →ₐ[R] B) (D : A →ₗ[R] B) :
    f.toLinearMap ∘ₗ conj g D = conj (f.comp g) (f.toLinearMap ∘ₗ D) := by
  change f.toLinearMap ∘ₗ (toConv g.toLinearMap * toConv D *
    toConv (g.comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap).ofConv = _
  rw [LinearMap.algHom_comp_convMul_distrib, ofConv_toConv, LinearMap.algHom_comp_convMul_distrib]
  rfl

/-- The unit acts trivially. -/
lemma conj_one (D : A →ₗ[R] B) : conj (1 : WithConv (A →ₐ[R] B)).ofConv D = D := by
  refine toConv_injective ?_
  have h : (toConv (1 : WithConv (A →ₐ[R] B)).ofConv)⁻¹ = 1 := by
    rw [toConv_ofConv, inv_one]
  rw [toConv_conj]
  change toConv (1 : WithConv (A →ₐ[R] B)).ofConv.toLinearMap * toConv D *
    toConv ((toConv (1 : WithConv (A →ₐ[R] B)).ofConv)⁻¹).ofConv.toLinearMap = toConv D
  rw [h, AlgHom.toLinearMap_convOne, one_mul, mul_one]

/-- `conj (g * h) = conj g ∘ conj h`: the adjoint action is an action. -/
lemma conj_mul (g h : WithConv (A →ₐ[R] B)) (D : A →ₗ[R] B) :
    conj (g * h).ofConv D = conj g.ofConv (conj h.ofConv D) := by
  refine toConv_injective ?_
  change toConv (g * h).ofConv.toLinearMap * toConv D * toConv ((g * h)⁻¹).ofConv.toLinearMap =
    toConv g.ofConv.toLinearMap * (toConv h.ofConv.toLinearMap * toConv D *
      toConv h⁻¹.ofConv.toLinearMap) * toConv g⁻¹.ofConv.toLinearMap
  rw [mul_inv_rev, AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
  simp only [mul_assoc]

section Dual

/-- The dual numbers `B[ε]` over `B`. -/
local notation "DN" => TrivSqZeroExt B B

/-- The linear map `a ↦ ε(a) + D(a) ε` from `A` to the dual numbers over `B`. -/
noncomputable def dualPoint (D : A →ₗ[R] B) : A →ₗ[R] DN :=
  Algebra.linearMap R DN ∘ₗ Coalgebra.counit + (TrivSqZeroExt.inrHom B B).restrictScalars R ∘ₗ D

lemma fst_dualPoint (D : A →ₗ[R] B) (a : A) :
    (dualPoint D a).fst = algebraMap R B (Coalgebra.counit (R := R) a) := by
  simp [dualPoint, TrivSqZeroExt.algebraMap_eq_inl']

lemma snd_dualPoint (D : A →ₗ[R] B) (a : A) : (dualPoint D a).snd = D a := by
  simp [dualPoint, TrivSqZeroExt.algebraMap_eq_inl']

/-- `D` is a derivation at the unit iff `a ↦ ε(a) + D(a) ε` is multiplicative. -/
lemma mem_pointDerivations_iff (D : A →ₗ[R] B) :
    D ∈ pointDerivations R A B ↔ ∀ a b, dualPoint D (a * b) = dualPoint D a * dualPoint D b := by
  refine ⟨fun h a b ↦ TrivSqZeroExt.ext ?_ ?_, fun h a b ↦ ?_⟩
  · rw [TrivSqZeroExt.fst_mul, fst_dualPoint, fst_dualPoint, fst_dualPoint, Bialgebra.counit_mul, map_mul]
  · rw [TrivSqZeroExt.snd_mul, snd_dualPoint, snd_dualPoint, snd_dualPoint, fst_dualPoint, fst_dualPoint, h a b,
      smul_eq_mul, op_smul_eq_mul]
    ring
  · have e := congr(($(h a b)).snd)
    rw [TrivSqZeroExt.snd_mul, snd_dualPoint, snd_dualPoint, snd_dualPoint, fst_dualPoint, fst_dualPoint,
      smul_eq_mul, op_smul_eq_mul] at e
    rw [e]
    ring

/-- The algebra map `a ↦ ε(a) + D(a) ε` of a derivation at the unit. -/
noncomputable def dualPointAlgHom {D : A →ₗ[R] B} (hD : D ∈ pointDerivations R A B) : A →ₐ[R] DN :=
  AlgHom.ofLinearMap (dualPoint D) (by
    have h1 : D 1 = 0 := by
      have := hD 1 1
      rw [mul_one, Bialgebra.counit_one, (algebraMap R B).map_one, one_mul] at this
      exact left_eq_add.mp this
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [fst_dualPoint, Bialgebra.counit_one, map_one, TrivSqZeroExt.fst_one]
    · rw [snd_dualPoint, h1, TrivSqZeroExt.snd_one]) ((mem_pointDerivations_iff D).1 hD)

/-- `a ↦ ε(a) + D(a) ε` is `1 + ε • D` in the convolution algebra. -/
lemma toConv_dualPoint (D : A →ₗ[R] B) :
    toConv (dualPoint D) = 1 + (TrivSqZeroExt.inr (1 : B) : DN) •
      toConv ((TrivSqZeroExt.inlAlgHom R B B).toLinearMap ∘ₗ D) := by
  refine WithConv.ext (LinearMap.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_)
  · simp [dualPoint, TrivSqZeroExt.algebraMap_eq_inl']
  · simp [dualPoint, TrivSqZeroExt.algebraMap_eq_inl']

end Dual

/-- XIX 1.10 and II 4.1: the adjoint action preserves the derivations at the unit. If `D : A → B` is a derivation at the unit, so is
`g * D * g⁻¹`. -/
theorem conj_mem (g : A →ₐ[R] B) {D : A →ₗ[R] B} (hD : D ∈ pointDerivations R A B) :
    conj g D ∈ pointDerivations R A B := by
  let i := TrivSqZeroExt.inlAlgHom R B B
  let P : WithConv (A →ₐ[R] TrivSqZeroExt B B) :=
    toConv (i.comp g) * toConv (dualPointAlgHom hD) * (toConv (i.comp g))⁻¹
  have key : toConv P.ofConv.toLinearMap = toConv (dualPoint (conj g D)) := by
    change toConv (i.comp g).toLinearMap * toConv (dualPoint D) *
      toConv ((i.comp g).comp (HopfAlgebra.antipodeAlgHom R A)).toLinearMap = _
    rw [toConv_dualPoint, toConv_dualPoint, mul_add, add_mul, mul_one, mul_comp_antipode, mul_smul_comm,
      smul_mul_assoc, comp_conj]
    rfl
  rw [mem_pointDerivations_iff]
  intro a b
  have e := toConv_injective key
  rw [← e]
  exact map_mul P.ofConv a b

end HopfAdjoint

namespace CategoryTheory

namespace Lie

open Opposite SquareZero

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G H : Cᵒᵖ ⥤ GrpCat.{w}} {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]

/-- A morphism of group functors commutes with the adjoint actions (SGA 3 II 4.1). -/
lemma mapHom_conj (φ : G ⟶ H) (g : G.obj (op T)) (x : Lie O G T M) :
    mapHom φ (conj g x) = conj ((φ.app _).hom g) (mapHom φ x) := by
  refine ext ?_
  rw [val_mapHom, val_conj, val_conj, val_mapHom, map_mul, map_mul, map_inv]
  rw [← NatTrans.naturality_apply φ (ρ O T M).op g]

end Lie

namespace AffineLie

open Opposite SquareZero

variable {C : Type u} [Category.{v} C] {R A : Type w} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} [OverRing R O] [SquareZero O] [IsSplit O] {T : C}

/-- II 4.1 for an affine group: if `x ∈ Lie(G)(T)` has the derivation `D_x` at the unit, then `Ad(g) x` has the derivation
`g * D_x * g⁻¹` (convolution product). -/
theorem pointDerivation_conj (g : (affinePoints R A O).obj (op T))
    (x : Lie O (affinePoints R A O) T (O.obj (op T))) :
    (pointDerivation (Lie.conj g x)).1 = HopfAdjoint.conj (ringMap g) (pointDerivation x).1 := by
  set g' := gres (affinePoints R A O) (ρ O T (O.obj (op T))) g with hg'
  have hr : ringMap g' = (resAlgHom (ρ O T (O.obj (op T)))).comp (ringMap g) :=
    AlgHom.ext fun a ↦ ringMap_gres _ g a
  have h1 := toConv_ringMap_val (Lie.conj g x)
  rw [Lie.val_conj, ← hg', ringMap_mul, ringMap_mul, toConv_ringMap_val] at h1
  have h2 : toConv (ringMap g').toLinearMap * toConv (ringMap g'⁻¹).toLinearMap = 1 :=
    HopfAdjoint.mul_comp_antipode (ringMap g')
  have h3 : toConv (ringMap g').toLinearMap * conv (ρ O T (O.obj (op T))) (pointDerivation x).1 *
      toConv (ringMap g'⁻¹).toLinearMap =
      conv (ρ O T (O.obj (op T))) (HopfAdjoint.conj (ringMap g) (pointDerivation x).1) := by
    change _ = toConv ((resAlgHom (ρ O T (O.obj (op T)))).toLinearMap ∘ₗ HopfAdjoint.conj (ringMap g) _)
    rw [HopfAdjoint.comp_conj, ← hr]
    rfl
  rw [mul_add, add_mul, mul_one, h2, mul_smul_comm, smul_mul_assoc, h3, add_right_inj] at h1
  refine LinearMap.ext fun a ↦ coord_injective ?_
  have ha := congr(($h1).ofConv a)
  rw [coord_eq, coord_eq, mul_comm, mul_comm (res _ _ _)]
  exact ha.symm

end AffineLie

end CategoryTheory

namespace AlgebraicGeometry.LieAffineScheme

open CategoryTheory Opposite

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] {T : Over (Spec (.of R))}

/-- II 4.1 for the group scheme `G = Spec A` over `Spec R`: if `x ∈ Lie(G)(T)` has the derivation `D_x : A → Γ(T, 𝒪_T)` at the unit,
then `Ad(g) x` has the derivation `g * D_x * g⁻¹`, where the point `g` of `G` is seen as an algebra map `A → Γ(T, 𝒪_T)`. -/
theorem lieEquiv_Ad (g : (yonedaGrpObj (group R A)).obj (op T))
    (x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    (lieEquiv (Lie.Ad _ _ T _ g x)).1 = HopfAdjoint.conj (toAlgHom g) (lieEquiv x).1 := by
  have e : Lie.Ad _ _ T _ g x = Lie.conj g x := rfl
  rw [lieEquiv_apply, lieEquiv_apply, e, Lie.mapHom_conj, AffineLie.pointDerivation_conj]
  rfl

end AlgebraicGeometry.LieAffineScheme
