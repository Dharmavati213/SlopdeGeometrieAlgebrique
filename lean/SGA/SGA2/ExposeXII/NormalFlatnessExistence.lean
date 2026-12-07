/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.NormalFlatnessFiniteness
import SGA.SGA2.ExposeXII.NormalFlatnessFundamentalGroup
import SGA.SGA2.ExposeXII.NormalFlatnessSplitting
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.SpecialFibreLocallyFreeFiniteness
import StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientSystemNearVanishingTilde

/-!
# SGA 2, Exposé XII, 4.5: algebraization of formal vector bundles along a normally flat ideal

Let `A` be a noetherian local ring, `J`-adically complete and normally flat along the proper ideal
`J`, with `depth A/J ≥ 3`. Let `U` be the punctured spectrum of `A` and `Û` its formal completion
along `U₀ = V(J) ∩ U`.

* `essImage_completionFunctor_of_isNormallyFlat`: XII.4.5, existence: every locally free coherent
  module on `Û` is the completion of a coherent module on `U`;
* `normallyFlatAlgebraizationStatement`: XII.4.5 in full.

SGA deduces this from the existence theorem of Exposé IX and the finiteness theorem XII.4.1. Here
the general criterion is the one behind [Stacks, Tag 0EJS] and [Stacks, Tag 0EJU]: it is enough that
`Jⁿ F_n` be a direct sum of copies of `F_0` (`exists_isIso_idealPowerDesc_of_isNormallyFlat`) and
that `H⁰(U₀, F_0)` and `H¹(U₀, F_0)` be finite (`hasFiniteLowDegreeCohomology_of_le_depth`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization Stacks.LocalCohomology

section Situation

variable (S : AlgebraizationSituation.{u}) [IsLocalRing S.A]
  (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))

/-- Let `A` be a noetherian local ring, `J = S.I` a proper ideal with `depth A/J ≥ 3`, and
`F̂ = (F_n)` a locally free coherent module on the formal completion of the punctured spectrum of
`A` along `V(J)`. Then `H⁰(U, F_0)` and `H¹(U, F_0)` are finite `A`-modules. -/
theorem hasFiniteLowDegreeCohomology_of_le_depth (ha : S.a = maximalIdeal S.A) (hJ : S.I ≠ ⊤)
    (hdepth : 3 ≤ Module.depth S.A (maximalIdeal S.A) (S.A ⧸ S.I))
    (hF : IsFiniteLocallyFreeAdic _ F) : HasFiniteLowDegreeCohomology S F := by
  obtain ⟨N, hN, -, ⟨e⟩⟩ := exists_finite_smul_eq_bot_iso_restrict_tilde S F
  let e' : F.obj.obj (op 0) ≅ (complementTilde S.A S.a N : S.U.toScheme.Modules) := e
  have hfin : ∀ p : ℕ, p ≤ 1 → Module.Finite S.A ((openCohomologyFunctor S p).obj
      (systemObj S F 0)) := by
    intro p hp
    refine (finite_openCohomology_iff_finite_localCohomology S F N e' p).2 ?_
    rw [ha]
    refine finite_localCohomology_of_locally_free S.A S.I 2 hJ hdepth (N : Type u) (fun q hq ↦ ?_)
      ((p + 1 : ℕ) : ℤ) (by exact_mod_cast (show p + 1 ≤ 2 by omega))
    have hqU : q ∈ S.U := by
      intro hq'
      refine hq (PrimeSpectrum.ext (le_antisymm (le_maximalIdeal q.2.ne_top) ?_))
      rw [ha] at hq'
      exact hq'
    exact exists_factorization_of_iso S F hF N e' ⟨q, hqU⟩
  refine ⟨(finite_globalSections_iff_finite_openCohomology_zero S F).1 (hfin 0 (by norm_num)), ?_⟩
  have h1 := hfin 1 le_rfl
  have h : Stacks.LocalCohomology.cohomologyOverBase.{u, u} S.A S.U.ι (F.obj.obj (op 0)) 1 =
      (openCohomologyFunctor S 1).obj (F.obj.obj (op 0)) := by
    change (ModuleCat.restrictScalars (Stacks.LocalCohomology.baseScalars S.A S.U.ι)).obj _ = _
    rw [baseScalars_eq_scalarMap]
    rfl
  rw [h]
  exact h1

/-- **XII.4.5, existence**: let `A` be a noetherian local ring, `J`-adically complete and normally
flat along the proper ideal `J = S.I`, with `depth A/J ≥ 3`. Every locally free coherent module on
the formal completion along `V(J)` of the punctured spectrum `U = S.U` is the completion of a
coherent `𝒪_U`-module. As stated in SGA, the formal completion being read as the tower of
infinitesimal neighbourhoods. -/
theorem essImage_completionFunctor_of_isNormallyFlat [IsAdicComplete S.I S.A]
    (ha : S.a = maximalIdeal S.A) (hJ : S.I ≠ ⊤)
    (hdepth : 3 ≤ Module.depth S.A (maximalIdeal S.A) (S.A ⧸ S.I))
    (hflat : IsNormallyFlat S.A S.I) (hF : IsFiniteLocallyFreeAdic _ F) :
    (completionFunctor S.U.toScheme (idealOnOpen S)).essImage F := by
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian S.I)
  have hg' : Ideal.span (Set.range g) = S.I := hg
  refine essImage_completionFunctor_of_idealPowerDesc S F g
    (fun l ↦ hg' ▸ Ideal.subset_span ⟨l, rfl⟩) (fun n e he ↦ ?_)
    (hasFiniteLowDegreeCohomology_of_le_depth S F ha hJ hdepth hF)
  rw [hg']
  exact exists_isIso_idealPowerDesc_of_isNormallyFlat S F hJ hflat hF n e he

end Situation

section Statement

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (J : Ideal A)

/-- XII.4.5, full faithfulness, for any open equal to the punctured spectrum and any closed
immersion with the ideal of `V(J) ∩ U`. -/
theorem sectionsComplete_of_ker_eq [Nontrivial (A ⧸ J)] [IsAdicComplete J A]
    (hflat : IsNormallyFlat A J)
    (hdepth : 2 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J))
    (W : (Spec (.of A)).Opens) (hW : W = Stacks.puncturedSpectrum A) {Z : Scheme.{u}}
    (i : Z ⟶ W.toScheme) [IsClosedImmersion i] (hi : i.ker = (specQuotient A J ∣_ W).ker) :
    Stacks.FundamentalGroup.SectionsCompleteFiniteLocallyFree i := by
  subst hW
  have : IsNoetherian (Stacks.puncturedSpectrum A).toScheme :=
    AlgebraicGeometry.isNoetherian_opens_spec A _
  have h1 := (sectionsComplete_chain (puncturedι A J)).2.2.1
    (sectionsComplete_of_isNormallyFlat A J hflat hdepth)
  refine (sectionsComplete_chain i).2.2.2 ?_
  rw [hi]
  exact h1

/-- **XII.4.5**: let `A` be a noetherian local ring and `J ⊆ 𝔪` an ideal, with `depth A/J ≥ 3`,
`gr_J(A)` free over `A/J` (here: `IsNormallyFlat`, the same for these finite modules over a local
ring) and `A` `J`-adically complete. Then `F ↦ F̂` is fully faithful on locally free coherent
`𝒪_U`-modules, and every locally free coherent `𝒪_Û`-module is the completion of a coherent
`𝒪_U`-module. As stated in SGA, `𝒪_Û`-modules being read as coherent adic systems. -/
theorem normallyFlatAlgebraizationStatement : NormallyFlatAlgebraizationStatement.{u} := by
  intro A _ _ _ J _ hdepth hflat _
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hle : J ≤ maximalIdeal A := le_maximalIdeal hJ
  let S : AlgebraizationSituation.{u} := ⟨A, J, maximalIdeal A, hle⟩
  have hS : idealOnOpen S = idealSheafNearVanishing A J (maximalIdeal A) :=
    idealOnOpen_eq_baseIdealSheaf S
  refine ⟨?_, fun F hF ↦ ?_⟩
  · refine sectionsComplete_of_ker_eq A J hflat (le_trans (by norm_num) hdepth)
      (complementZeroLocus A (maximalIdeal A))
      (AlgebraicGeometry.puncturedSpectrum_eq_complementZeroLocus A).symm _ ?_
    rw [Scheme.IdealSheafData.ker_subschemeι, ← hS, idealOnOpen_eq_ker_comap]
    exact (Stacks.GenericFlatness.ker_eq_comap_of_isPullback_of_isOpenImmersion _ _ _ _
      (isPullback_morphismRestrict (specQuotient A J)
        (complementZeroLocus A (maximalIdeal A)))).symm
  · have : IsLocallyNoetherian S.U.toScheme := isLocallyNoetherian_of_isOpenImmersion S.U.ι
    rw [depth_quotient_eq] at hdepth
    have key : ∀ I : S.U.toScheme.IdealSheafData, idealOnOpen S = I →
        ∀ F : Stacks.Coherent.CoherentAdicSystems I, IsFiniteLocallyFreeAdic I F →
          IsCompletionOfCoherent I F := by
      rintro _ rfl F hF
      obtain ⟨G, ⟨e⟩⟩ := essImage_completionFunctor_of_isNormallyFlat S F rfl hJ hdepth hflat hF
      exact ⟨G, ⟨(ObjectProperty.ι _).mapIso e⟩⟩
    exact key _ hS F hF

end Statement

end SGA.SGA2.ExposeXII
