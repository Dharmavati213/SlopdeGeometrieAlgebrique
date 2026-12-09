/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.RelativeLeraySpectralSequenceFunctorial
import StacksFrontier.CategoryTheory.Sites.CechToCohomologyFunctorial
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroFlatFreeModuleUniverse
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.IntegralComplexIsAResolution
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardTensorMap

/-!
# SGA 4 V: functorial spectral sequences, flat modules, the Čech complex

These items are in Stacks. Each one is recorded with the difference from SGA.
-/

namespace SGA.SGA4.ExposeV

/-- V.1.3.1: extension by zero from `C/U` keeps flat modules flat. Commutative rings; `U` an object of
the site. -/
alias isFlat_extendByZero :=
  Stacks.SheafOfModules.FlatExtensionByZero.FreeModuleUniverse.isFlat_extendByZero

/-- V.1.3.2, the projection formula for a closed immersion `i`: the canonical map
`P ⊗ i_* M ⟶ i_*(i^* P ⊗ M)` is an isomorphism for every `P` and `M`. Stated for a closed immersion
of ringed topoi whose structure map `A ⟶ i_* A_{/F}` is locally surjective, which holds for SGA's
`A_{/F} = i^* A`. Commutative rings; SGA writes `i_*(M ⊗ i^* P) ≅ i_* M ⊗ P`, the same up to the
symmetry of `⊗`. -/
alias isIso_pushforwardTensorMap_of_isClosedImmersion :=
  Stacks.SheafOfModules.isIso_pushforwardTensorMap_of_isClosedImmersion

/-- V.1.10, 1.11, for the ring `ℤ` and presheaves: the Čech complex of a covering family has zero
homology in positive degrees. -/
alias integralCechComplex_homology_isZero :=
  Stacks.CechSite.integralCechComplex_homology_isZero

/-- V.3.3: the Čech spectral sequence of a covering family, functorial in the sheaf. Abelian sheaves on
a small site. -/
alias cechSpectralSequenceFunctor := Stacks.CechSite.cechToCohomologySpectralSequenceFunctor

/-- V.5.4: the Leray spectral sequence `R^p g_* R^q f_* M ⇒ R^{p+q} (gf)_* M` of a composite, functorial
in the module `M`. Commutative rings; `Mod(X)` and `Mod(Y)` have enough injectives (true on small
sites). -/
alias relativeLeraySpectralSequence := Stacks.Cohomology.Leray.relativeLeraySpectralSequence

end SGA.SGA4.ExposeV
