/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZeroBaseChange.ModuleTraceCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineCurve

/-!
# SGA 4 IX §5: the trace method; cohomological dimension of curves

* IX 5.1–5.2: for `f : X' ⟶ X` finite étale of constant degree `d` and a sheaf `F` on which
  multiplication by `d` is invertible (for instance `F` killed by `r` with `(r, d) = 1`), the
  restriction `H^q(X, F) → H^q(X', f^* F)` is injective, so `H^q(X', f^* F) = 0` implies
  `H^q(X, F) = 0` (`mono_etaleModuleCohomology_restriction_of_finiteEtale`,
  `isZero_etaleModuleCohomology_of_finiteEtale`, Stacks 03SH). Stated for sheaves of `Λ`-modules,
  `Λ : Type` any ring (`Λ = ℤ` gives SGA's abelian sheaves).
* IX 5.7: for a separated curve `X` of finite type over a separably closed field and a torsion
  sheaf `F`, `H^q(X, F) = 0` for `q > 2`, and for `q > 1` if `X` is affine
  (`subsingleton_sheafH_of_curve`, `subsingleton_sheafH_of_affineCurve`). More general than SGA:
  `F` is any torsion sheaf, `p`-torsion included (SGA: `ℓ`-torsion with `ℓ` invertible).

Missing: the trace morphism 5.1.2 as a morphism of sheaves in this vocabulary; the dévissage
statements 5.3–5.6 in SGA's general form.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

section Trace

variable (Λ : Type) [Ring Λ] {X X' : Scheme.{u}} (f : X' ⟶ X) [IsFinite f] [Etale f] (d : ℕ)
  [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (F : EtaleModules.{u, 0} Λ X)

/-- IX.5.1–5.2 (méthode de la trace; Stacks 03SH): for `f : X' ⟶ X` finite étale of constant
degree `d` and a sheaf of `Λ`-modules `F` on `X_ét` on which multiplication by `d` is an
isomorphism, the restriction map `H^q(X, F) → H^q(X', f^* F)` (induced by `F → f_* f^* F` and
`H^q(X, f_* f^* F) = H^q(X', f^* F)`) is injective: `tr ∘ res = d` (IX 5.1.4). -/
theorem mono_etaleModuleCohomology_restriction_of_finiteEtale [IsIso (d • 𝟙 F)] (q : ℕ) :
    Mono (((etaleModuleGlobalSections.{u, 0} Λ X).rightDerived q).map
        ((etaleModuleInverseImageAdj.{u, 0} Λ f).unit.app F) ≫
      (etaleModuleCohomologyDirectImageIsoOfIsIntegralHom.{u, 0} Λ f q
        ((etaleModuleInverseImage.{u, 0} Λ f).obj F)).hom) :=
  mono_etaleModuleCohomology_map_unit_of_finiteEtale.{u, 0} Λ f d F q

/-- IX.5.2 (Stacks 03SH): for `f : X' ⟶ X` finite étale of constant degree `d` and a sheaf of
`Λ`-modules `F` on which multiplication by `d` is an isomorphism (SGA: `F` killed by `r` with
`(r, d) = 1`), `H^q(X', f^* F) = 0` implies `H^q(X, F) = 0`. -/
theorem isZero_etaleModuleCohomology_of_finiteEtale [IsIso (d • 𝟙 F)] (q : ℕ)
    (h : IsZero (((etaleModuleGlobalSections.{u, 0} Λ X').rightDerived q).obj
      ((etaleModuleInverseImage.{u, 0} Λ f).obj F))) :
    IsZero (((etaleModuleGlobalSections.{u, 0} Λ X).rightDerived q).obj F) :=
  Stacks.EtaleCohomology.isZero_etaleModuleCohomology_of_finiteEtale.{u, 0} Λ f d F q h

end Trace

section Curves

/-- IX.5.7, first assertion (Stacks, `isEtaleCohomologyBound_two_mul_of_isSepClosed`): let `X` be
a separated quasi-compact scheme locally of finite type over a separably closed field `k`, of
dimension `≤ 1`. Then `H^q(X, F) = 0` for `q > 2` and every torsion abelian sheaf `F` on `X_ét`.
More general than SGA, which takes `F` `ℓ`-torsion with `ℓ` invertible in `k`. -/
theorem subsingleton_sheafH_of_curve (k : Type u) [Field k] [IsSepClosed k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p] [CompactSpace X]
    (hX : topologicalKrullDim X ≤ 1) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : 2 < q) :
    Subsingleton (Sheaf.H.{u + 1} F q) :=
  isEtaleCohomologyBound_two_mul_of_isSepClosed k 1 X p (by exact_mod_cast hX) F hF q
    (by exact_mod_cast hq)

/-- IX.5.7, affine case (Stacks, `etaleCohomologicalDimension_le_one_of_isSepClosed`): if moreover
`X` is affine, `H^q(X, F) = 0` for `q > 1` and every torsion abelian sheaf `F`. More general than
SGA as for `subsingleton_sheafH_of_curve`. -/
theorem subsingleton_sheafH_of_affineCurve (k : Type u) [Field k] [IsSepClosed k]
    (X : Scheme.{u}) [IsAffine X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hX : topologicalKrullDim X ≤ 1) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : 1 < q) :
    Subsingleton (Sheaf.H.{u + 1} F q) :=
  (Scheme.etaleCohomologicalDimension_le_iff X 1).1
    (Scheme.etaleCohomologicalDimension_le_one_of_isSepClosed p hX) F hF q (by exact_mod_cast hq)

end Curves

end SGA.SGA4.ExposeIX
