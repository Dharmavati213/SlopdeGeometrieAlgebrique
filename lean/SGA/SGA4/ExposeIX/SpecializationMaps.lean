/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.ConstructibleSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SpecializationFiniteLocallyConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SpecializationFiniteTypeLocallyConstantModuleConverse
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# SGA 4, Exposé IX, 2.13 (i): local constancy and specialization maps

Let `X` be locally noetherian, and let `F` be a sheaf with finite stalks. Then `F` is locally constant
if and only if all specialization maps between its stalks are bijective. The same holds for sheaves of
modules of finite type over a noetherian ring.

The sheaves are on the bounded étale site, which has the same sheaves as the étale site.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

/-- On a locally noetherian scheme, a quasi-compact open set has finitely many irreducible
components. -/
theorem finite_irreducibleComponents_of_isCompact {X : Scheme.{u}} [IsLocallyNoetherian X]
    (V : X.Opens) (hV : IsCompact (V : Set X)) : (irreducibleComponents V).Finite := by
  have h₁ : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  have h₂ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have h₃ : IsNoetherian V.toScheme := {}
  have h₄ : TopologicalSpace.NoetherianSpace V.toScheme := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

variable (B : BigEtaleSite.{u}) {X : Scheme.{u}} (hX : B.Contains X) [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
/-- Sheaves of sets on a slice of the bounded étale site can be sheafified. -/
theorem hasSheafify_boundedSite_over (U : SmallEtale B X hX) :
    HasSheafify ((SmallEtale.topology B X hX).over U) (Type (u + 1)) :=
  instHasSheafifyType.{u, u + 1} _

attribute [local instance 10000] hasSheafify_boundedSite_over

/-- IX.2.13 (i) for sheaves of sets (Stacks 0GJ7): `F` is locally constant with finite values if and only
if its stalks are finite and all specialization maps between stalks are bijective. (SGA: `X` locally
arcwise connected. Here `X` is locally noetherian.) -/
theorem isFiniteLocallyConstant_iff (F : Sheaf (SmallEtale.topology B X hX) (Type (u + 1))) :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant (SmallEtale.topology B X hX) F ↔
      (∀ s : GeometricPoint X, Finite (etaleStalk B X hX s F.obj)) ∧
        ∀ (s : GeometricPoint X) (σ : GeometricSpecialization B X hX s),
          Function.Bijective (specializationMapOnStalks σ F.obj) :=
  isFiniteLocallyConstant_iff_finite_etaleStalk_and_bijective_specializationMap B X hX
    (fun V hV ↦ finite_irreducibleComponents_of_isCompact V hV) F

/-- IX.2.13 (i) for sheaves of modules over a commutative noetherian ring (Stacks 0GKC): `F` is locally constant of
finite type if and only if its stalks are of finite type and all specialization maps are bijective.
(SGA: `X` locally arcwise connected, stalks of finite presentation.) -/
theorem isFiniteTypeLocallyConstantModuleSheaf_iff (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ]
    (F : Sheaf (SmallEtale.topology B X hX) (ModuleCat.{u + 1} Λ)) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, u}
        (SmallEtale.topology B X hX) Λ F ↔
      (∀ s : GeometricPoint X, ModuleCat.isFG Λ (etaleStalk B X hX s F.obj)) ∧
        ∀ (s : GeometricPoint X) (σ : GeometricSpecialization B X hX s),
          Function.Bijective (specializationMapOnStalks σ F.obj) :=
  isFiniteTypeLocallyConstantModuleSheaf_iff_isFG_etaleStalk_and_bijective B X hX Λ
    (fun V hV ↦ finite_irreducibleComponents_of_isCompact V hV) F

end SGA.SGA4.ExposeIX
