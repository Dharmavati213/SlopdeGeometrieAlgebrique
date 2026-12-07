/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineHigherDirectImageSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType

/-!
# SGA 4 XIV §3: cohomological dimension of affine schemes (Artin vanishing)

SGA 4 XIV 3.1: for an affine morphism `f : X ⟶ Y` of schemes of finite type over a field `k` and
a torsion sheaf `F` on `X` with `d(F) ≤ d`, one has `d(R^q f_* F) ≤ d - q`; here
`d(x) = dim \overline{\{x\}}` and `d(F) = sup {d(x) | F_x̄ ≠ 0}` (XIV 2.1). XIV 3.2 (the case
`Y = Spec k`, `k` separably closed): `cd X ≤ dim X` for `X` affine of finite type over `k`.

Formalized: both, from Stacks 0F0X and 0F0V. For `X` locally of finite type over `k`,
`d(x) = dim \overline{\{x\}}` is the transcendence degree of `κ(x)` over `k`
(`AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_trdeg`, SGA 4 XIV 2.3), and the
statements below are written with transcendence degrees: `d(F) ≤ d` is
`smallEtaleSupport F ⊆ Scheme.trdegLESet k gX d`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXIV

/-- XIV.3.1 (Stacks 0F0X): let `f : X ⟶ Y` be an affine morphism of schemes locally of finite
type over a field `K`, and `F` a torsion abelian sheaf on `X_ét` whose support consists of points
`x` with `trdeg_K κ(x) ≤ d` (that is, `d(F) ≤ d`). Then the support of `R^q f_* F` consists of
points `y` with `trdeg_K κ(y) + q ≤ d` (that is, `d(R^q f_* F) ≤ d - q`; in particular
`R^q f_* F = 0` for `q > d`). SGA assumes `X`, `Y` of finite type; locally of finite type
suffices. -/
theorem smallEtaleSupport_etaleHigherDirectImage_subset (K : Type u) [Field K] {X Y : Scheme.{u}}
    (gX : X ⟶ Spec (.of K)) (gY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType gX]
    [LocallyOfFiniteType gY] (f : X ⟶ Y) [IsAffineHom f] (hfg : f ≫ gY = gX) (d : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F)
    (hsupp : Stacks.EtaleCohomology.smallEtaleSupport F ⊆ Scheme.trdegLESet K gX d) (q : ℕ) :
    Stacks.EtaleCohomology.smallEtaleSupport ((Scheme.etaleHigherDirectImage f q).obj F) ⊆
      {y | letI : Algebra K (Y.residueField y) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ gY.appTop ≫ Y.Γevaluation y).hom.toAlgebra
        Algebra.trdeg K (Y.residueField y) + q ≤ d} :=
  smallEtaleSupport_rightDerived_etaleAbelianDirectImage_subset K gX gY f hfg d F hF hsupp q

/-- XIV.3.1, vanishing form (Stacks 0F0X): under the hypotheses of XIV 3.1, `R^q f_* F = 0` for
`q > d`. -/
theorem isZero_etaleHigherDirectImage_of_lt (K : Type u) [Field K] {X Y : Scheme.{u}}
    (gX : X ⟶ Spec (.of K)) (gY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType gX]
    [LocallyOfFiniteType gY] (f : X ⟶ Y) [IsAffineHom f] (hfg : f ≫ gY = gX) (d : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F)
    (hsupp : Stacks.EtaleCohomology.smallEtaleSupport F ⊆ Scheme.trdegLESet K gX d) (q : ℕ)
    (hq : d < q) : IsZero ((Scheme.etaleHigherDirectImage f q).obj F) :=
  isZero_rightDerived_etaleAbelianDirectImage_of_lt K gX gY f hfg d F hF hsupp q hq

/-- XIV.3.2 (Artin vanishing; Stacks 0F0V): let `X` be an affine scheme of finite type over a
separably closed field `k`, of dimension `≤ n`. Then `H^q(X, F) = 0` for every torsion abelian
sheaf `F` on `X_ét` and every `q > n`, that is, `cd X ≤ dim X`. SGA assumes `X` of finite type;
locally of finite type suffices. -/
theorem subsingleton_sheafH_of_isAffine_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine X] (n : ℕ)
    (hX : topologicalKrullDim X ≤ n) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : n < q) :
    Subsingleton (Sheaf.H.{u + 1} F q) :=
  isEtaleCohomologyBound_of_isAffine_of_isSepClosed k X p n hX F hF q (by exact_mod_cast hq)

/-- XIV.3.2 in the form `cd_ℓ X ≤ dim X`: for `X` affine and locally of finite type over a
separably closed field, of dimension `≤ n`, `cd_ℓ X ≤ n` for every `ℓ > 0`. -/
theorem etaleCohomologicalDimensionAt_le_of_isAffine_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine X]
    (n : ℕ) (hX : topologicalKrullDim X ≤ n) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤ n :=
  Scheme.etaleCohomologicalDimensionAt_le_of_isEtaleCohomologyBound hℓ
    (isEtaleCohomologyBound_of_isAffine_of_isSepClosed k X p n hX)

/-- XIV.3.2 over an arbitrary field (Stacks 0F0V), which SGA does not state: for `X` affine and
locally of finite type over a field `K` with `dim X ≤ n`, `cd X ≤ n + cd K`. -/
theorem etaleCohomologicalDimension_le_add (K : Type u) [Field K] (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsAffine X] (n : ℕ)
    (hX : topologicalKrullDim X ≤ n) :
    Scheme.etaleCohomologicalDimension X ≤
      n + Scheme.etaleCohomologicalDimension (Spec (.of K)) :=
  Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le K X f n hX

end SGA.SGA4.ExposeXIV
