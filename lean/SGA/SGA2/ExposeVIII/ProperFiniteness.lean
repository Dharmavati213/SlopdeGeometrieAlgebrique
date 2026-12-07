/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.Applications
import SGA.Foundations.Cohomology.TruncatedLeray

/-!
# SGA 2, Exposé VIII, 3.1: finiteness of the direct images along a proper morphism

Let `f : X ⟶ S` be proper with `S` locally noetherian, `X` locally immersible in a regular
scheme, `U ⊆ X` open with inclusion `g` and `F` a coherent `𝒪_U`-module with `depth F_x ≥ n` at
the points `x ∈ U` with `c(x) = 1`. SGA 2 VIII.3.1 says that `Rᵖ (f ∘ g)_* F` is coherent for
`p < n`. SGA's proof: `R^q g_* F` is coherent for `q < n` by VIII.2.3, `R^p f_*` preserves
coherence (EGA III 3.2.1), and the Leray spectral sequence `R^p f_* R^q g_* F ⇒ R^{p+q}(f ∘ g)_* F`.
Here the first step is `forall_isCoherent_rightDerived_of_le_depth_of_opens` and the last two are
the truncated Leray argument `AlgebraicGeometry.isCoherent_rightDerived_comp_of_isProper`
(`SGA.Foundations.Cohomology.TruncatedLeray`, in the derived category, with
[Stacks, Tag 02O5]).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA2.ExposeVIII

/-- **SGA 2 VIII.3.1** (`ProperFinitenessStatement`): let `S` be locally noetherian,
`f : X ⟶ S` proper, `X` locally immersible in a regular scheme, `U ⊆ X` open with inclusion `g`,
`n ≥ 0` and `F` a coherent `𝒪_U`-module with `depth F_x ≥ n` at every `x ∈ U` with
`codim({x}‾ ∩ (X ∖ U), {x}‾) = 1`. Then `Rᵖ (f ∘ g)_* F` is coherent for every `p < n`. -/
theorem properFinitenessStatement : ProperFinitenessStatement.{u} := by
  intro X S _ f _ hX U F _ n h p hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact isCoherent_rightDerived_comp_of_isProper f U.ι F p
    (fun i hi => forall_isCoherent_rightDerived_of_le_depth_of_opens U F n hX h i
      (lt_of_le_of_lt hi hp)) p le_rfl

end SGA.SGA2.ExposeVIII
