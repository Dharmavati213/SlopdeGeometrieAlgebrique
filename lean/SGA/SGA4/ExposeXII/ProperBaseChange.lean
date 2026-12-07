/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import SGA.Foundations.Etale.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RightDerivedProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperGeometricFibreStalk

/-!
# SGA 4 XII §5: the proper base change theorem

SGA 4 XII 5.1 states the proper base change theorem: for a cartesian square

```
X' --g'--> X
|f'        |f
v          v
S' --g---> S
```

with `f` proper, the base change morphisms `φ^q : g^* R^q f_* F → R^q f'_* g'^* F` (XII 4.2) are
bijective (i) for `q = 0` and `F` a sheaf of sets, (ii) for `q = 1` and `F` a sheaf of groups
(injective; bijective for ind-finite groups), and (iii) for every `q` and `F` a torsion abelian
sheaf. Its corollaries 5.2–5.5 compute the stalks of `R^q f_*` and the change of base field.

This file records what is proved:

* XII 5.1 (i) for sheaves of sets with values in `Type u`
  (`isIso_etaleBaseChangeMap_of_isProper`, from Stacks 0A3U through
  `SGA.Foundations.Etale.ProperBaseChange`);
* XII 5.1 (iii) in the derived category (`isIso_etaleAbelianSheafDerivedBaseChange_of_isProper`,
  Stacks 095T), for torsion abelian sheaves with values in `AddCommGrpCat.{u + 1}`, and in each
  degree as an isomorphism `g^* R^q f_* F ≅ R^q f'_* g'^* F`
  (`etaleHigherDirectImageProperBaseChangeIso`);
* XII 5.2 (iii) (`etaleStalkHigherDirectImageIsoOfIsProper`, Stacks 0DDF (1));
* the first assertion of XII 5.3 bis (`isZero_etaleHigherDirectImage_of_isProper`, Stacks 095U);
* XII 5.4 (iii) for `X` of dimension `≤ 1`
  (`bijective_etaleCohomologyRestrictionMap_of_isProper_of_isSepClosed`, Stacks 0A5E).

Missing: XII 5.1 (ii) and the corresponding parts of 5.2–5.5 (non-abelian `H¹`); the
identification of the cohomology sheaves of the derived base change morphism with SGA's `φ^q`;
the `p`-torsion assertions of 5.3 and 5.3 bis (which need X 5.2); 5.4 (iii) in dimension `≥ 2`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXII

section Sets

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- XII.5.1 (i): for a cartesian square `X' = X ×_Y Y'` with `f : X ⟶ Y` proper, the base change
morphism `g^* f_* F ⟶ f'_* h^* F` is an isomorphism for every étale sheaf of sets `F` on `X`
(Stacks 0A3U). There is no hypothesis on `Y` or `g`. -/
theorem isIso_etaleBaseChangeMap_of_isProper (hsq : IsPullback h f' f g) [IsProper f]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F) :=
  Scheme.isIso_etaleBaseChangeMap_of_isProper hsq F

end Sets

section Abelian

/-- XII.5.1 (iii), in the derived category (Stacks 095T): for a cartesian square
`X' = Y' ×_Y X` with `f : X ⟶ Y` proper and a torsion abelian sheaf `F` on `X_ét`, the base
change morphism `g^* Rf_* F ⟶ Rf'_* g'^* F` of `D(Y'_ét)` is an isomorphism.

SGA states the bijectivity of the morphisms `φ^q` of XII 4.2 on the cohomology sheaves
`R^q`; this is the statement for all `q` at once, with the base change morphism of Stacks 0A4A.
The identification of the cohomology sheaves of this morphism with SGA's `φ^q` is not
formalized. -/
theorem isIso_etaleAbelianSheafDerivedBaseChange_of_isProper {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback g' f' f g) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) :
    IsIso (Stacks.EtaleCohomology.etaleAbelianSheafDerivedBaseChange.{u, 0} f g g' f' sq.w F) :=
  Stacks.EtaleCohomology.isIso_etaleAbelianSheafDerivedBaseChange_of_isProper f g g' f' sq F hF

/-- XII.5.1 (iii), in each degree: for a cartesian square `X' = Y' ×_Y X` with `f` proper and a
torsion abelian sheaf `F` on `X_ét`, `g^* R^q f_* F ≅ R^q f'_* g'^* F` (from Stacks 095T, by
taking cohomology sheaves of the derived base change isomorphism, `g^*` being exact). This
isomorphism is not shown to be SGA's base change morphism `φ^q` of XII 4.2. -/
noncomputable def etaleHigherDirectImageProperBaseChangeIso {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback g' f' f g) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    (Scheme.etalePullbackAb g).obj ((Scheme.etaleHigherDirectImage f q).obj F) ≅
      (Scheme.etaleHigherDirectImage f' q).obj ((Scheme.etalePullbackAb g').obj F) :=
  Stacks.EtaleCohomology.rightDerivedDirectImageProperBaseChangeIso f g g' f' sq F hF q

/-- XII.5.2 (iii) (Stacks 0DDF (1)): for `f : X ⟶ Y` proper, a geometric point
`ȳ : Spec Ω ⟶ Y` (`Ω` separably closed) and a torsion abelian sheaf `F` on `X_ét`, the stalk of
`R^n f_* F` at `ȳ` is `H^n(X_ȳ, F|X_ȳ)`, the cohomology of the restriction of `F` to the
geometric fibre `X_ȳ = X ×_Y Spec Ω`. The stalk is taken at the point `(pointSmallEtale ȳ).ulift`
of the site, as in Stacks. -/
noncomputable def etaleStalkHigherDirectImageIsoOfIsProper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (n : ℕ) :
    (((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
        ((Scheme.etaleHigherDirectImage f n).obj F) ≅
      AddCommGrpCat.of
        (Sheaf.H.{u + 1} ((Scheme.etalePullbackAb (pullback.fst f y)).obj F) n) :=
  Stacks.EtaleCohomology.etaleAbelianSheafFiberRightDerivedDirectImageIsoOfIsProper f y F hF n

/-- XII.5.3 bis, first assertion (Stacks 095U): if `f : X ⟶ Y` is proper and all its fibres have
dimension `≤ n`, then `R^q f_* F = 0` for every torsion abelian sheaf `F` on `X_ét` and every
`q > 2n`. (The assertion for `p`-torsion sheaves in characteristic `p`, `R^q f_* F = 0` for
`q > n`, is not formalized.) -/
theorem isZero_etaleHigherDirectImage_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (n : ℕ) (hfib : ∀ y : Y, topologicalKrullDim (f.fiber y) ≤ n)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : 2 * n < q) :
    IsZero ((Scheme.etaleHigherDirectImage f q).obj F) :=
  Stacks.EtaleCohomology.isZero_rightDerived_etaleAbelianDirectImage_of_isProper f n hfib F hF q hq

/-- XII.5.4 (iii), for `X` of dimension `≤ 1` (Stacks 0A5E): let `k ⊆ k'` be separably closed
fields, `X` proper over `k` with `dim X ≤ 1`, and `F` a torsion abelian sheaf on `X_ét`. Then
restriction `H^q(X, F) → H^q(X_{k'}, F|X_{k'})` is bijective for every `q`. SGA has no
hypothesis on the dimension of `X`. -/
theorem bijective_etaleCohomologyRestrictionMap_of_isProper_of_isSepClosed
    (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsSepClosed k] [IsSepClosed k']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    Function.Bijective (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1}
      (Stacks.EtaleCohomology.scalarExtensionFst k k' f) F q) :=
  Stacks.EtaleCohomology.etaleCohomologyBaseChangeMap_bijective_of_isSepClosed k k' f hdim F hF q

end Abelian

end SGA.SGA4.ExposeXII
