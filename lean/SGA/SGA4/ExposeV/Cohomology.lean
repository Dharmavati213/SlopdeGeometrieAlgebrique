/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction
import StacksFrontier.Algebra.Homology.SpectralSequence.Grothendieck
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification
import StacksFrontier.CategoryTheory.Sites.CechToCohomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicSheaves
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.PushforwardOfAnInjective
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionPreservesInjectives
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.LeraySpectralSequence
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModulePushforwardComparison

/-!
# SGA 4 V §§0–5: cohomology in topoi

Cohomology of a topos `Sh(C)` (`C` a small site) with values in abelian sheaves is mathlib's
`Sheaf.H F q = Ext^q(ℤ, F)` and `Sheaf.H' F q U = Ext^q(ℤ_U, F)` (SGA's definition V 2.1); the
Stacks Project in Lean supplies the rest of §§0–5. Results are stated on small sites (as Stacks
does); a topos is reached through `CategoryTheory.IsGrothendieckTopos`.

* V 0.1: the category of abelian sheaves has enough injectives.
* V 0.2 (Stacks 015Z): an additive right adjoint preserves injectives iff its left adjoint is
  exact.
* V 0.3 (Stacks 015N): the Grothendieck spectral sequence of a composite (existence form; the
  functorial form is Stacks' `derivedTruncationSpectralSequenceNatFunctor`).
* V 3.1: the sheaf associated with a higher cohomology presheaf vanishes.
* V 3.3–3.6 (Stacks 03AZ): the Čech-to-cohomology (Cartan–Leray) spectral sequence of a covering.
* V 4.1, 4.6, 4.9 (Stacks 072Y, 0731, 072Z): flasque (totally acyclic) sheaves are acyclic for
  global sections; direct images of injective modules are flasque.
* V 4.11 (Stacks 03F3): restriction to `C/U` preserves injective modules.
* V 5.1 (Stacks 072W): `R^q u_* F` is the sheaf associated with `X' ↦ H^q(u^*X', F)`.
* V 5.3 (Stacks 0732): the Leray spectral sequence.

V 3.4 is in `SpectralSequences`; V 4.3 in `AcyclicSheaves`, 4.5 in `FlasqueCech`, 4.7 in
`FlasqueSheaves`. Missing: V 1 for non-commutative rings and bimodules; V 6 at topos level (local
`ℰxt`, cohomology with supports in a closed subtopos, families of supports; only étale and
topological analogues exist).
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

/-- V.0.1: the category of abelian sheaves on a small site has enough injectives (it is a
Grothendieck abelian category: AB5 with a generator). -/
theorem sheaf_enoughInjectives {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    EnoughInjectives (Sheaf J AddCommGrpCat.{w}) :=
  IsGrothendieckAbelian.enoughInjectives

/-- V.0.2 (Stacks 015Z): for an adjoint pair `v ⊣ u` of additive functors between abelian
categories, `A` with enough injectives, `v` is exact if and only if `u` preserves injectives
(and `v` is exact if and only if it preserves monomorphisms). -/
alias exact_iff_preservesInjectiveObjects := exact_iff_preservesInjectiveObjects_of_adjunction

/-- V.0.3 (Stacks 015N): if `u : A → B` sends injectives to `v`-acyclic objects, there is a
spectral sequence `E₂^{p,q} = R^p v (R^q u X) ⇒ R^{p+q}(v ∘ u) X` (existence form, for `X` in
`D⁺(A)`, more general than SGA's `X ∈ A`). -/
alias exists_grothendieckSpectralSequence :=
  Functor.exists_spectralSequence_rightDerivedFunctorPlus_comp

/-- V.3.1: for a sheaf `F` and `q > 0`, the sheaf associated with the presheaf
`U ↦ H^q(U, F)` (the `q`-th derived functor of the inclusion of sheaves in presheaves) is zero. -/
alias isZero_sheafify_cohomologyPresheaf :=
  Stacks.Cohomology.SheafifiedHigherDirectImage.isZero_sheafify_rightDerived_sheafToPresheaf

/-- V.3.3 / 3.6 (Stacks 03AZ, Cartan–Leray): for a covering `(U_i → U)` in a site with fibre
products, there is a spectral sequence `E₂^{p,q} = Ȟ^p((U_i), ℋ^q(F)) ⇒ H^{p+q}(U, F)` (existence
form; Stacks also has the functorial form `cechToCohomologySpectralSequenceFunctor`). -/
alias exists_cartanLeraySpectralSequence :=
  Stacks.CechSite.exists_cechToCohomology_spectralSequence_sheafCohomologyAbutment

/-- V.4.1 (Stacks 072Y): an abelian sheaf is flasque (SGA's cohomological notion; Stacks'
"totally acyclic") if `H^p(K, F) = 0` for every sheaf of sets `K` and `p ≥ 1`. -/
alias IsFlasque := Stacks.Cohomology.IsTotallyAcyclic

/-- V.4.6 (Stacks 0731 (3)): a flasque module is acyclic for the global sections functor. -/
alias isFlasque_rightAcyclic_globalSections :=
  Stacks.Cohomology.isTotallyAcyclic_rightAcyclic_globalSections

/-- V.4.9, for injectives (Stacks 072Z): the direct image of an injective module along a
morphism of ringed sites is flasque. -/
alias isFlasque_pushforward_of_injective :=
  Stacks.Cohomology.isTotallyAcyclic_pushforwardModules_of_injective

/-- V.4.11 (1), injective case (Stacks 03F3): the restriction functor `Mod(C) → Mod(C/U)`
preserves injective objects. -/
alias preservesInjectiveObjects_restriction :=
  Stacks.Cohomology.Localization.preservesInjectiveObjects_overFunctor

/-- V.5.1 (1) (Stacks 072W): for a continuous functor `u` between ringed sites, `R^q u_* F` is the
sheaf associated with the presheaf `X' ↦ H^q(u^*X', F)`. -/
alias higherDirectImage_iso_sheafify_cohomologyPresheaf :=
  _root_.higherDirectImage_iso_sheafify_cohomologyPresheaf

/-- V.5.1 (2), for the restriction of scalars from `A`-modules to abelian sheaves (Stacks 01F1 (2),
for sites): for a continuous functor `u` between small sites and a morphism of sheaves of rings,
`R^p u_*` on modules followed by the forgetful functor to abelian sheaves is the forgetful functor
followed by `R^p u_*` on abelian sheaves. A general change of rings `A → B` is not recorded. -/
alias rightDerivedPushforward_toSheafIso :=
  Stacks.Cohomology.SiteModulePushforward.rightDerivedPushforwardToSheafIso

/-- V.5.3 (Stacks 0732): the Leray spectral sequence `E₂^{p,q} = H^p(Y, R^q f_* K) ⇒ H^{p+q}(X, K)`
for a morphism of ringed topoi and `K` in `D⁺` (existence form; Stacks 0734 has the relative,
functorial form). -/
alias exists_leraySpectralSequence := Stacks.Cohomology.Leray.exists_leraySpectralSequence

end SGA.SGA4.ExposeV
