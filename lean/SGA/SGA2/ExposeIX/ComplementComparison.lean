/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIX.ComparisonTheorem
import SGA.SGA2.ExposeIX.RegularQuotient
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import SGA.Foundations.Cohomology.ModulesRightDerived

/-!
# SGA 2, Exposé IX, 1.4: the comparison theorem on the complement of a closed set

Let `A` be a noetherian ring, `t`-adically complete and a quotient of a regular ring, `T ⊆ Spec A`
closed with complement `U`, and `M` a coherent `𝒪_U`-module such that `t` is `M`-regular and
`depth M_y ≥ n + 1` at the points `y ∈ U` with `codim({y}‾ ∩ T, {y}‾) = 1`. SGA 2 IX.1.4 says
that `Hⁱ(U, M) → lim_k Hⁱ(U, M/t^{k+1}M)` is bijective for `i < n` and injective for `i = n`.

SGA's proof: the finiteness theorem (Exposé VIII) shows that `Rⁱ j_* M` is coherent for `i ≤ n`,
and IX.1.2 and IX.1.3 conclude. Coherence of `Rⁱ j_* M` means that `Hⁱ(U, M)` is a finite
`A`-module, which is the form used here:

* VIII.2.3 (ii) ⇒ (iv) on `U` is
  `SGA.SGA2.ExposeVIII.forall_isCoherent_rightDerived_of_le_depth_of_opens` (in the Stacks
  Project's cohomology, `Rⁱ j_*` being the right derived functors of
  `Scheme.Modules.pushforward`); it applies since `Spec A` is locally immersible in a regular
  scheme (`isLocallyImmersibleInRegular_spec`);
* the passage to the repository's cohomology `Scheme.Modules.H` is
  `AlgebraicGeometry.Scheme.Modules.finite_H_of_isCoherent_rightDerived`
  (`SGA.Foundations.Cohomology.ModulesRightDerived`: [Stacks, Tags 03FD, 01XK]);
* IX.1.2, IX.1.3 are `reesFinitenessOfRegularStatement`, `completeBaseComparisonStatement`, and
  the injectivity in degree `n` is the injectivity half of IX.1.1
  (`CohomologyAux.exists_injective_adicCompletion_formalLimit`), which needs the Rees finiteness in
  degree `n` only.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.CohomologyAux IsLocalRing
  TopologicalSpace

namespace SGA.SGA2.ExposeIX

/-- **SGA 2 IX.1.4** (`ComplementComparisonStatement`). Let `A` be a noetherian ring, complete
and separated for the `t`-adic topology and a quotient of a regular ring, `U ⊆ Spec A` open (SGA's
`X`, complement of `T`) and `M` a coherent `𝒪_U`-module such that `t` is `M`-regular and
`depth M_y ≥ n + 1` at every `y ∈ U` with `codim({y}‾ ∩ T, {y}‾) = 1`. Then
`φ'_i : Hⁱ(U, M) → lim_k Hⁱ(U, M/t^{k+1}M)` is bijective for `i < n` and injective for `i = n`.

Compared with SGA: as in `ComplementComparisonStatement` (the maps `ρ'_i`, `ψ_i` through the
cohomology of the completion `Û`, and "`ψ_n` is an isomorphism", are not stated). -/
theorem complementComparisonStatement : ComplementComparisonStatement.{u} := by
  intro A _ _ t _ hreg U M _ n hmono hdepth
  obtain ⟨R, _, _, π, hπ⟩ := hreg
  have hX : (Spec (.of A)).IsLocallyImmersibleInRegular := isLocallyImmersibleInRegular_spec π hπ
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have : M.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  -- the Stacks Project's coherence of `M`
  have hM : SheafOfModules.IsCoherent M :=
    ((Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae _ M).out 2 1).mp
      (And.intro Scheme.Modules.IsCoherent.isQuasicoherent Scheme.Modules.IsCoherent.isFiniteType)
  -- VIII.2.3: `Rⁱ j_* M` is coherent for `i ≤ n`
  have hcoh : ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward U.ι).rightDerived i).obj M) := fun i hi =>
    @SGA.SGA2.ExposeVIII.forall_isCoherent_rightDerived_of_le_depth_of_opens _ _ U M hM (n + 1)
      hX hdepth i (Nat.lt_succ_of_le hi)
  -- hence `Hⁱ(U, M)` is a finite `A`-module for `i ≤ n`
  have hfin : ∀ i ≤ n,
      (letI := M.moduleOver U.ι i ⊤; Module.Finite (CommRingCat.of A) (M.H i)) := fun i hi =>
    Scheme.Modules.finite_H_of_isCoherent_rightDerived U.ι M i (hcoh i hi)
  -- IX.1.2: the Rees modules are finite in degrees `≤ n`
  have hrees : ∀ i ≤ n, ReesFinite (Ideal.span {t} : Ideal (CommRingCat.of A)) U.ι M i :=
    fun i hi =>
      reesFinitenessOfRegularStatement (CommRingCat.of A) t U.toScheme U.ι M i hmono (hfin i hi)
  refine ⟨fun i hi => ?_, ?_⟩
  · -- IX.1.3
    exact completeBaseComparisonStatement (CommRingCat.of A)
      (Ideal.span {t} : Ideal (CommRingCat.of A)) U.toScheme U.ι M i
      (hrees i hi.le) (hrees (i + 1) hi)
  · -- the injectivity half of IX.1.1 in degree `n`
    let _ := M.moduleOver U.ι n ⊤
    let _ := Module.compHom (M.formalLimit U.ι (Ideal.span {t} : Ideal (CommRingCat.of A)) n)
      U.ι.specStructureRingHom
    obtain ⟨φ, hinj, hφ, -⟩ := exists_injective_adicCompletion_formalLimit
      (Ideal.span {t} : Ideal (CommRingCat.of A)) U.ι M n
      (exists_range_ιPow_le_of_finite (Ideal.span {t} : Ideal (CommRingCat.of A)) U.ι M n
        (hrees n le_rfl))
    have : Module.Finite (CommRingCat.of A) (M.H n) := hfin n le_rfl
    have : IsAdicComplete (Ideal.span {t} : Ideal (CommRingCat.of A)) (M.H n) :=
      AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing _ (M.H n)
    have hfun : ⇑(M.toFormalLimit U.ι (Ideal.span {t} : Ideal (CommRingCat.of A)) n) =
        φ ∘ AdicCompletion.of (Ideal.span {t} : Ideal (CommRingCat.of A)) (M.H n) :=
      funext fun x ↦ (hφ x).symm
    rw [hfun]
    exact hinj.comp (AdicCompletion.of_bijective _ (M.H n)).injective

end SGA.SGA2.ExposeIX
