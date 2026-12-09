/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableExamples
import SGA.Foundations.GroupScheme.LieCentralizer
import SGA.Foundations.GroupScheme.LieConstructions
import SGA.Foundations.GroupScheme.LieScheme
import SGA.Foundations.GroupScheme.LieUnits
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.GeneralLinear

/-!
# SGA 3, Exposé II, §5 and 4.8: the Lie algebras of `D_S(M)`, `GL_n`, centralizers, normalizers

5.1.1 is in `DiagonalizableLie`, 5.2.1 in `LieExactSequences`, `ConditionEExactSequences` and
`GoodExactSequences`, 5.2.2 in `InvariantProducts` and `GoodInvariants`, 5.1 and 5.1.1 for the sheaf
`𝓛ie` in `DiagonalizableLieSheaf`, 5.3.0 over `S` and 5.3.1 (i) (the centralizer is good) in
`LieStabilizersSheaf`, 5.3.1 (ii) (normalizers of good submodules) in `NormalizerLie`. Missing:
5.2.3 (iii)–(v).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry SquareZero

namespace SGA.SGA3.ExposeII

variable (S : Scheme.{u})

section Diagonalizable

variable (M : Type u) [CommGroup M]

/-- The functor of characters of `M` is the one of `SGA.Foundations.GroupScheme.Diagonalizable`. -/
noncomputable def characterFunctorIso : characterFunctor S M ≅ charFunctor (structureRing S) M :=
  Iso.refl _

/-- The functor of points of `D_S(M)`. -/
noncomputable def diagonalizablePointsIso :
    yonedaGrpObj (diagonalizableGroup S M) ≅ charFunctor (structureRing S) M :=
  yonedaGrpObjDiagonalizableGroupIso ≪≫ characterFunctorIso S M

instance : ConditionE (structureRing S) (charFunctor (structureRing S) M ⋙ forget GrpCat) :=
  ConditionE.of_iso (X := yonedaGrpObj (diagonalizableGroup S M) ⋙ forget GrpCat)
    (Functor.isoWhiskerRight (diagonalizablePointsIso S M) (forget GrpCat))

variable {S M}

/-- II.5.1: `Lie(D_S(M)/S)(T)` is the module of additive maps `M → Γ(T, 𝒪_T)` (with `M` written
additively). The second isomorphism of 5.1, for the sheaf `𝓛ie`, is
`lieDiagonalizableModuleIso` (`DiagonalizableLieSheaf`). -/
noncomputable def lieDiagonalizableEquiv (T : Over S) :
    Lie (structureRing S) (yonedaGrpObj (diagonalizableGroup S M)) T
      ((structureRing S).obj (op T)) ≃ₗ[(structureRing S).obj (op T)]
    (Additive M →+ (structureRing S).obj (op T)) :=
  (Lie.mapEquiv (diagonalizablePointsIso S M)).trans LieChar.equiv

/-- II.5.1: the bracket on `Lie(D_S(M)/S)` is zero. -/
theorem lieDiagonalizable_bracket (T : Over S)
    (x y : Lie (structureRing S) (yonedaGrpObj (diagonalizableGroup S M)) T
      ((structureRing S).obj (op T))) : ⁅x, y⁆ = 0 :=
  Lie.bracket_eq_zero_of_comm (fun U a b ↦ by
    have hi : Function.Injective ((diagonalizablePointsIso S M).hom.app U).hom :=
      Function.LeftInverse.injective (g := ((diagonalizablePointsIso S M).inv.app U).hom)
        fun z ↦ congr($((diagonalizablePointsIso S M).hom_inv_id_app U) z)
    refine hi ?_
    rw [_root_.map_mul, _root_.map_mul]
    exact mul_comm (G := M →* ((structureRing S).obj U)ˣ) _ _) x y

end Diagonalizable

section GeneralLinear

variable (n : ℕ)

/-- The functor of points of `GL_{n,S}` is the functor of invertible matrices. -/
noncomputable def generalLinearIso :
    yonedaGrpObj (generalLinearBaseChange n S) ≅
      unitsFunctor (matrixRing (structureRing S) (Fin n)) :=
  baseChangeGroupPointsIso n S ≪≫ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

variable {S n}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- II.4.5, 4.8, for `GL_{n,S}`: the Lie algebra of the group scheme `GL_{n,S}` at `T` is the Lie
algebra of `n × n` matrices over `Γ(T, 𝒪_T)`; the matrix `1 + t X` corresponds to `X`. -/
noncomputable def lieGeneralLinearEquiv (T : Over S) :
    Lie (structureRing S) (yonedaGrpObj (generalLinearBaseChange n S)) T
      ((structureRing S).obj (op T)) ≃ₗ⁅(structureRing S).obj (op T)⁆
    Matrix (Fin n) (Fin n) ((structureRing S).obj (op T)) :=
  ({ Lie.mapEquiv (generalLinearIso S n) with
      map_lie' := Lie.mapHom_bracket (generalLinearIso S n).hom _ _ } :
    Lie (structureRing S) (yonedaGrpObj (generalLinearBaseChange n S)) T
      ((structureRing S).obj (op T)) ≃ₗ⁅(structureRing S).obj (op T)⁆
    Lie (structureRing S) (unitsFunctor (matrixRing (structureRing S) (Fin n))) T
      ((structureRing S).obj (op T))).trans LieUnits.lieEquiv

end GeneralLinear

section Centralizers

/-- II.5.2.3 (ii), for `M = O`: an element of `Lie(G/S)(T)` is in the Lie algebra of the
centralizer of `K` if and only if it is fixed by `K`, after every base change. SGA assumes that
the group `Lie(G/S)` is commutative; this is not needed. -/
alias mem_lie_centralizer_iff := CategoryTheory.LieCentralizer.mem_centralizer_iff

/-- II.5.2.3 (i), for `M = O` and `G` satisfying (E): an element `X` of `Lie(G/S)(T)` is in the
Lie algebra of the normalizer of `K` if and only if `X - Ad(k) X` is in `Lie(K/S)` for all points
`k` of `K`, after every base change. -/
alias mem_lie_normalizer_iff := CategoryTheory.LieCentralizer.mem_normalizer_iff

/-- II.5.3.1 (i): for a linear action of `G` on a good module `F`, an element of `Lie(G/S)(T)` is
in the Lie algebra of the centralizer of `E` if and only if its derivative is zero on `E`, after
every base change. That the centralizer is good is `isGoodGroup_centralizer`. Here `E` is any family
of subsets stable under restriction. -/
alias mem_lie_centralizer_iff_derivative :=
  CategoryTheory.LinearAction.mem_centralizer_iff_derive

end Centralizers

end SGA.SGA3.ExposeII
