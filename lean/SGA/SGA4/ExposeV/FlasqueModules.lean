/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.PresheafCoefficients.Basic
import StacksFrontier.Homology.Injectives.Sheaf.InternalHomExact
import SGA.SGA4.ExposeV.FlasqueCech

/-!
# SGA 4 V 4.4, 4.5, 4.10 (1): flasque modules

`X` is a small ringed site with a sheaf of commutative rings `A`. For a presheaf of sets `K` let
`A[K]` be the free sheaf of modules on `K`. The groups `Ext^q_A(A[K], M)` are the cohomology groups
`H^q(K, M)` computed with modules. By Stacks 079Y they are the cohomology groups of the abelian
sheaf of `M`. So "acyclic" and "flasque" depend only on the abelian sheaf (4.4), and 4.5 holds for
modules.
-/

universe w

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable (X : AlgebraicGeometry.RingedSite.{w, w, w})

/-- The category of sheaves of modules on a ringed site. -/
abbrev SiteModules := SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)

variable {X} [HasExt.{w} (SiteModules X)] [HasExt.{w} (Sheaf X.J AddCommGrpCat.{w})]

/-- V.4.1: let `S` be a class of sheaves of sets. A sheaf of modules `M` is `S`-acyclic if `H^q(K,
M) = 0` for all `K` in `S` and `q ≥ 1`. The cohomology is computed with modules: it is
`Ext^q_A(A[K], M)`. -/
def IsModuleAcyclicOn (S : ObjectProperty (Sheaf X.J (Type w))) (M : SiteModules X) : Prop :=
  ∀ K : Sheaf X.J (Type w), S K → ∀ q : ℕ, 1 ≤ q →
    Subsingleton ((PresheafCoefficients.modulePresheafCohomologyFunctor X K.obj q).obj M)

/-- V.4.4: a sheaf of modules `M` is `S`-acyclic if and only if its abelian sheaf is `S`-acyclic.
The
sheaf of rings is commutative. -/
theorem isModuleAcyclicOn_iff (S : ObjectProperty (Sheaf X.J (Type w))) (M : SiteModules X) :
    IsModuleAcyclicOn S M ↔ IsAcyclicOn.{w, w} X.J S ((SheafOfModules.toSheaf _).obj M) := by
  refine forall₂_congr fun K _ ↦ forall₂_congr fun q _ ↦ ?_
  have e := ((PresheafCoefficients.modulePresheafCohomologyFunctorIso X K.obj q).app
    M).addCommGroupIsoToAddEquiv
  exact e.toEquiv.subsingleton_congr

/-- V.4.4: a sheaf of modules is flasque if and only if its abelian sheaf is flasque. -/
theorem isModuleAcyclicOn_top_iff (M : SiteModules X) :
    IsModuleAcyclicOn ⊤ M ↔ IsTotallyAcyclic.{w} X.J ((SheafOfModules.toSheaf _).obj M) := by
  rw [isModuleAcyclicOn_iff, isTotallyAcyclic_iff_isAcyclicOn]

/-- V.4.5 for modules: `M` is flasque if and only if the Čech groups of all epimorphisms vanish in
degrees `≥ 1`. See `isTotallyAcyclic_iff_cechComplexExactPos` for families. -/
theorem isModuleAcyclicOn_top_iff_cech (M : SiteModules X) :
    IsModuleAcyclicOn ⊤ M ↔ CechComplexExactPos X.J ((SheafOfModules.toSheaf _).obj M) := by
  rw [isModuleAcyclicOn_top_iff, isTotallyAcyclic_iff_cechComplexExactPos]

omit [HasExt.{w} (SiteModules X)] [HasExt.{w} (Sheaf X.J AddCommGrpCat.{w})] in
/-- V.4.10 (1), for the constant ring `ℤ` (Stacks 01DR): if `G` is an injective abelian sheaf, the
functor `F ↦ ℋom(F, G)` is exact. -/
theorem internalHom_shortExact {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
    (G : Sheaf J Ab.{w}) [Injective G] (S : ShortComplex (Sheaf J Ab.{w})) (hS : S.ShortExact) :
    (S.op.map (internalHomFunctor J G)).ShortExact :=
  internalHom_exact_of_injective J G S hS

end SGA.SGA4.ExposeV
