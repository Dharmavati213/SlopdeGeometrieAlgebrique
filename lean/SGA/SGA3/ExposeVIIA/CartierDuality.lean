/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import SGA.Foundations.CommAlg.HopfDualPoints
import SGA.SGA3.ExposeIX.Integral

/-!
# SGA 3, Exposé VII_A, §3: Cartier duality over an affine base

Let `A` be a commutative Hopf algebra over `R`, and `G = Spec A`.

* `homDiagonalizableEquiv`: the homomorphisms of groups from `G` to `D(M) = Spec R[M]` are the homomorphisms from `M` to the group of group-like
  elements of `A`.
* `homGmEquiv`: in particular the homomorphisms from `G` to `𝔾_m = Spec R[ℤ]` are the group-like elements of `A` (3.3.0 for sections over the base).
* `pointsDualEquiv`: 3.3.0 and 3.3.1. Let `A` be finite and projective over `R`, and cocommutative. For every `R`-algebra `C`, the points of
  `Spec A^*` with values in `C` are the homomorphisms of groups `G_C ⟶ 𝔾_{m, C}`. (Here `A^*` is the dual Hopf algebra, `HopfDual R A`.)

The duality of Hopf algebras itself (3.1.1, 3.3.1) is in `Foundations/CommAlg/HopfDual.lean` and `HopfDualPoints.lean`: the dual is a Hopf algebra, the
double dual is the Hopf algebra itself (`HopfDual.evalEquiv`), and the transposition is a bijection on homomorphisms (`HopfDual.bijective_map`).

Not done: bases that are not affine, and test schemes that are not affine.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Coalgebra
open SGA.SGA3.ExposeIX

namespace SGA.SGA3.ExposeVIIA

section Homs

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] {M : Type u} [CommGroup M]

/-- A homomorphism from `M` to the group-like elements gives a homomorphism from the group algebra. -/
noncomputable def bialgHomOfGroupLike (χ : M →* GroupLike R A) : MonoidAlgebra R M →ₐc[R] A :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := A)).comp (MonoidAlgebra.mapDomainBialgHom R χ)

lemma bialgHomOfGroupLike_single (χ : M →* GroupLike R A) (m : M) : bialgHomOfGroupLike χ (MonoidAlgebra.single m 1) = (χ m).val := by
  change MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.mapDomainBialgHom R χ (MonoidAlgebra.single m 1)) = _
  rw [MonoidAlgebra.mapDomainBialgHom_single]
  simp [MonoidAlgebra.liftGroupLikeBialgHom]

/-- Homomorphisms of bialgebras from a group algebra `R[M]` to `A` are homomorphisms from `M` to the group-like elements of `A`. -/
noncomputable def bialgHomEquiv : (MonoidAlgebra R M →ₐc[R] A) ≃ (M →* GroupLike R A) where
  toFun f :=
    { toFun m := ⟨f (MonoidAlgebra.single m 1), (MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) m).map f⟩
      map_one' := GroupLike.val_injective (by
        change f (MonoidAlgebra.single 1 1) = 1
        rw [← MonoidAlgebra.one_def, map_one])
      map_mul' m n := GroupLike.val_injective (by
        change f (MonoidAlgebra.single (m * n) 1) = f (MonoidAlgebra.single m 1) * f (MonoidAlgebra.single n 1)
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]) }
  invFun := bialgHomOfGroupLike
  left_inv f := MonoidAlgebra.bialgHom_ext (fun m ↦ bialgHomOfGroupLike_single _ m) (by ext)
  right_inv χ := MonoidHom.ext fun m ↦ GroupLike.val_injective (bialgHomOfGroupLike_single χ m)

/-- VII_A 3.3: let `A` be a commutative Hopf algebra over `R`. The homomorphisms of group schemes from `Spec A` to `D(M) = Spec R[M]` are the
homomorphisms from `M` to the group of group-like elements of `A`. -/
noncomputable def homDiagonalizableEquiv : (specGrp R A ⟶ specGrp R (MonoidAlgebra R M)) ≃ (M →* GroupLike R A) :=
  ((hopfSpec.fullyFaithful (R := .of R)).homEquiv (X := op (CommHopfAlgCat.of R A)) (Y := op (CommHopfAlgCat.of R (MonoidAlgebra R M)))).symm.trans
    ((opEquiv _ _).trans ((ConcreteCategory.homEquiv (C := CommHopfAlgCat R)).trans bialgHomEquiv))

/-- The group `ℤ`, written multiplicatively, in the universe `u`. -/
abbrev MulInt : Type u := Multiplicative (ULift.{u} ℤ)

/-- Homomorphisms from `ℤ` to a group are its elements. -/
noncomputable def mulIntHomEquiv (H : Type u) [Group H] : (MulInt.{u} →* H) ≃ H where
  toFun f := f (Multiplicative.ofAdd ⟨1⟩)
  invFun h := (zpowersHom H h).comp (AddMonoidHom.toMultiplicative (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)
  left_inv f := MonoidHom.ext fun x ↦ by
    change f (Multiplicative.ofAdd ⟨1⟩) ^ (Multiplicative.toAdd x).down = f x
    rw [← map_zpow]
    congr 1
    refine Multiplicative.toAdd.injective (ULift.ext _ _ ?_)
    change (Multiplicative.toAdd x).down • 1 = (Multiplicative.toAdd x).down
    simp
  right_inv h := zpow_one h

/-- VII_A 3.3.0, for sections over the base: let `A` be a commutative Hopf algebra over `R`. The homomorphisms of group schemes from `Spec A` to the
multiplicative group `Spec R[ℤ]` are the group-like elements of `A`. (SGA: `A` is cocommutative. This is not used.) -/
noncomputable def homGmEquiv : (specGrp R A ⟶ specGrp R (MonoidAlgebra R MulInt.{u})) ≃ GroupLike R A :=
  homDiagonalizableEquiv.trans (by exact mulIntHomEquiv (GroupLike R A))

end Homs

section Cartier

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]

/-- VII_A 3.1.2.1, 3.3.0 and 3.3.1 (Cartier duality), for affine test schemes: let `A` be a commutative Hopf algebra, finite and projective over
`R`, and `G = Spec A`. For every commutative `R`-algebra `C`, the homomorphisms of groups `G_C ⟶ 𝔾_{m, C}` are the homomorphisms of algebras from
the dual Hopf algebra of `A` to `C`. (If `A` is cocommutative, i.e. `G` is commutative, the dual is commutative, and these are the points of its
spectrum, with values in `C`. SGA has any base and any test scheme.) -/
noncomputable def pointsDualEquiv (C : Type u) [CommRing C] [Algebra R C] :
    (specGrp C (C ⊗[R] A) ⟶ specGrp C (MonoidAlgebra C MulInt.{u})) ≃ (HopfDual R A →ₐ[R] C) :=
  homGmEquiv.trans HopfDual.pointsEquiv

/-- VII_A 3.3.1: if `A` is commutative and cocommutative, so is its dual. -/
lemma isCocomm_dual : IsCocomm R (HopfDual R A) := inferInstance

/-- VII_A 3.3.1: the double dual of a finite and projective Hopf algebra is the Hopf algebra. -/
noncomputable def doubleDualEquiv : A ≃ₐc[R] HopfDual R (HopfDual R A) := HopfDual.evalEquiv

/-- VII_A 3.3.1: the Cartier dual of a commutative, finite and locally free group scheme `Spec A` over `Spec R`. -/
noncomputable abbrev cartierDual (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    [IsCocomm R A] : Grp (Over (Spec (.of R))) := specGrp R (HopfDual R A)

instance [IsCocomm R A] : IsCommMonObj (cartierDual R A).X :=
  inferInstanceAs (IsCommMonObj ((Spec (.of (HopfDual R A))).asOver (Spec (.of R))))

end Cartier

end SGA.SGA3.ExposeVIIA
