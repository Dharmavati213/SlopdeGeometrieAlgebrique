/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictHenselizationDirectImageStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.StrictHenselizationCohomologyIso

/-!
# SGA 4 VIII 4.8 and 5.2: stalks as cohomology of strict localizations

SGA 4 VIII 4.8: the stalk `F_ξ` of a sheaf at a geometric point `ξ` is `Γ(X̄, F̄)`, the sections of
its inverse image on the strict localization `X̄ = Spec 𝒪_{X,ξ}^{sh}`. VIII 5.2: for `f : X ⟶ Y`
quasi-compact and quasi-separated, an abelian sheaf `F` on `X` and a geometric point `ȳ` of `Y`,
`(R^q f_* F)_ȳ ≅ H^q(X ×_Y Ȳ, F̄)`, `Ȳ` the strict localization at `ȳ`.

Formalized: both, from Stacks 03Q9. The strict localization is Stacks'
`AlgebraicGeometry.strictHenselization B S hS s`, the spectrum of the colimit of the rings of
étale neighbourhoods of `s` in a big étale site `B` containing `S`. The comparison with the
repository's `Scheme.strictLocalization` (`SGA.Foundations.StrictLocalization`) is not
formalized. VIII 4.8 is stated for sheaves of sets with values in `Type (u + 1)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

attribute [local instance] HasDerivedCategory.standard

/-- VIII.4.8: for a geometric point `s` of `S`, the stalk functor at `s` on étale sheaves of sets
is isomorphic to `F ↦ Γ(S̄, π^* F)`, the global sections of the inverse image of `F` on the
strict localization `π : S̄ = Spec 𝒪^{sh}_{S,s} ⟶ S` (Stacks 03Q9). Stated for sheaves with
values in `Type (u + 1)`. -/
noncomputable def stalkIsoStrictHenselizationGamma (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (s : GeometricPoint S) :
    (Scheme.pointSmallEtale s.hom).sheafFiber (A := Type (u + 1)) ≅
      Stacks.EtaleCohomology.smallEtaleInverseImage.{u, 0}
          (strictHenselizationToBase B S hS s) ⋙
        Sheaf.Γ (strictHenselization B S hS s).smallEtaleTopology (Type (u + 1)) :=
  Stacks.EtaleCohomology.stalkIsoStrictHenselizationGamma B S hS s

/-- VIII.5.2 (Stacks 03Q9): let `f : X ⟶ S` be quasi-compact and quasi-separated, `F` an abelian
sheaf on `X_ét` and `s` a geometric point of `S`, with strict localization
`S̄ = Spec 𝒪^{sh}_{S,s}`, and let `p : X ×_S S̄ ⟶ X` be the projection. Then
`(R^q f_* F)_s ≅ H^q(X ×_S S̄, p^* F)`. -/
noncomputable def stalkEtaleHigherDirectImageIsoStrictHenselization (B : BigEtaleSite.{u})
    {X S : Scheme.{u}} (hS : B.Contains S) (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (s : GeometricPoint S) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    (Scheme.etaleStalkAb s).obj ((Scheme.etaleHigherDirectImage f q).obj F) ≅
      AddCommGrpCat.of (Sheaf.H.{u + 1}
        ((Scheme.etalePullbackAb
          (AlgebraicGeometry.strictHenselizationBaseChangeToSource B hS f s)).obj F) q) :=
  Stacks.EtaleCohomology.stalkRightDerivedPushforwardIsoStrictHenselization B hS f s F q ≪≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).mapIso
      ((Stacks.EtaleCohomology.smallEtaleDerivedGlobalSections _).mapIso
        (((Stacks.EtaleCohomology.smallEtalePullbackAb
          (AlgebraicGeometry.strictHenselizationBaseChangeToSource B hS f s)
            ).mapDerivedCategorySingleFunctor 0).app F ≪≫
          (DerivedCategory.singleFunctor _ 0).mapIso
            ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb _).symm.app F))) ≪≫
    Scheme.homologyDerivedGlobalSectionsSingleIso _ q

end SGA.SGA4.ExposeVIII
