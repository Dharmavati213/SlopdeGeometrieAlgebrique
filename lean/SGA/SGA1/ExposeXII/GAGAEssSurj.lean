/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGASerre
import SGA.Foundations.Cohomology.ExistenceLocallyFree

/-!
# SGA 1, Exposé XII, 4.4: essential surjectivity of `F ↦ F^an` from Theorem A (formal part)

Let `X` be a `ℂ`-scheme H-projective over `ℂ` and `F ↦ F^an` the analytification of
`𝒪_X`-modules (`AnalyticGluing.analytification`). Full faithfulness on coherent modules is
`bijective_analytification_map_of_isHProjective` (`SGA.SGA1.ExposeXII.GAGASerre`). This file
contains the formal part of Serre's proof of essential surjectivity (GAGA, no. 16–17,
théorème 3; SGA 1 XII.4.4): if every coherent analytic sheaf `𝓜` is a quotient of some `E^an`
with `E` coherent ("Theorem A"), and kernels of morphisms of coherent analytic sheaves are
coherent (Oka), then every coherent analytic sheaf is isomorphic to some `F^an`: write
`E'^an → E^an → 𝓜 → 0`, algebraize `E'^an → E^an` by full faithfulness and take the cokernel.

* `exists_iso_analytification_cokernel`: cokernels of morphisms `E^an ⟶ F^an`, `E`, `F`
  coherent, are analytifications of coherent modules;
* `analytificationBiproductIso`: `(⨁ Eᵢ)^an ≅ ⨁ Eᵢ^an` (coherence of `⨁ Eᵢ` is
  `AlgebraicGeometry.CohomologyAux.isCoherent_biproduct`);
* `exists_iso_analytification_of_exists_epi`: essential surjectivity on the coherent analytic
  sheaves with a property `P` stable under subobjects, given Theorem A for them and Oka;
* `exists_iso_analytification_of_theoremA`, `coherentEquivalence_of_isHProjective`: the third
  clause of `CoherentEquivalenceStatement` (and all three clauses) for H-projective `X`, given
  Theorem A and Oka.

Theorem A for `𝓜` (`hA`) and the coherence of kernels (`hker`, Oka) are **hypotheses** here.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules

section Biproduct

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- `F ↦ F^an` commutes with finite biproducts: `(⨁ Eᵢ)^an ≅ ⨁ Eᵢ^an` (it is additive). -/
def analytificationBiproductIso {J : Type} [Finite J] (E : J → X.Modules) :
    (analytification X).obj (⨁ E) ≅ ⨁ fun j ↦ (analytification X).obj (E j) :=
  (analytification X).mapBiproduct E

/-- `F ↦ F^an` commutes with cokernels (it is a left adjoint). -/
def analytificationCokernelIso {E F : X.Modules} (g : E ⟶ F) :
    (analytification X).obj (cokernel g) ≅ cokernel ((analytification X).map g) :=
  PreservesCokernel.iso (analytification X) g

end Biproduct

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]

/-- For `X` H-projective over `ℂ` and coherent `E`, `F`, the cokernel of a morphism
`E^an ⟶ F^an` is the analytification of a coherent module: by full faithfulness
(`bijective_analytification_map_of_isHProjective`) the morphism is `g^an`, and
`cokernel (g^an) ≅ (cokernel g)^an`; cokernels of coherent modules are coherent. -/
theorem exists_iso_analytification_cokernel {E F : X.Modules} [E.IsCoherent] [F.IsCoherent]
    (f : (analytification X).obj E ⟶ (analytification X).obj F) :
    ∃ C : X.Modules, C.IsCoherent ∧ Nonempty ((analytification X).obj C ≅ Limits.cokernel f) := by
  obtain ⟨g, rfl⟩ := (bijective_analytification_map_of_isHProjective X E F).2 f
  have : E.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  exact ⟨cokernel g, CohomologyAux.isCoherent_cokernel' g, ⟨analytificationCokernelIso g⟩⟩

/-- XII.4.4, essential surjectivity, formal part (Serre, GAGA, no. 16–17, théorème 3), for `X`
H-projective over `ℂ` and a property `P` of `𝒪_{X^an}`-modules stable under subobjects (in
Serre's induction: "killed by some linear forms"). **Hypotheses**: `hA` is Theorem A for the
coherent (= finitely presented) analytic sheaves with `P`, in the form "`𝓜` is a quotient of
`E^an`, `E` coherent, with `P (E^an)`"; `hker` is Oka's theorem in the form "kernels of morphisms
of finitely presented `𝒪_{X^an}`-modules are finitely presented". Conclusion: every finitely
presented `𝓜` with `P` is isomorphic to `F^an` for a coherent `F`.

Proof: `π : E^an ↠ 𝓜`; its kernel `𝓚` is finitely presented (`hker`) with `P` (`hPmono`), so
`π' : E'^an ↠ 𝓚`; the composite `E'^an → E^an` is `g^an` (full faithfulness) and
`𝓜 ≅ cokernel (g^an) ≅ (cokernel g)^an`. -/
theorem exists_iso_analytification_of_exists_epi
    (P : (analyticSpace X).Modules → Prop)
    (hPmono : ∀ {M N : (analyticSpace X).Modules} (ι : M ⟶ N) [Mono ι], P N → P M)
    (hker : ∀ {M N : (analyticSpace X).Modules} (f : M ⟶ N),
      SheafOfModules.IsFinitePresentation.{0} M → SheafOfModules.IsFinitePresentation.{0} N →
      SheafOfModules.IsFinitePresentation.{0} (Limits.kernel f))
    (hA : ∀ 𝓜 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓜 → P 𝓜 →
      ∃ (E : X.Modules) (_ : E.IsCoherent) (π : (analytification X).obj E ⟶ 𝓜),
        Epi π ∧ P ((analytification X).obj E))
    (𝓜 : (analyticSpace X).Modules) (h𝓜 : SheafOfModules.IsFinitePresentation.{0} 𝓜)
    (hP : P 𝓜) :
    ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓜) := by
  obtain ⟨E, hE, π, hπ, hPE⟩ := hA 𝓜 h𝓜 hP
  have hK : SheafOfModules.IsFinitePresentation.{0} (kernel π) :=
    hker π (isFinitePresentation_analytification E) h𝓜
  obtain ⟨E', hE', π', hπ', -⟩ := hA (kernel π) hK (hPmono (kernel.ι π) hPE)
  obtain ⟨C, hC, ⟨e⟩⟩ := exists_iso_analytification_cokernel (π' ≫ kernel.ι π)
  refine ⟨C, hC, ⟨e ≪≫ cokernelEpiComp π' (kernel.ι π) ≪≫ ?_⟩⟩
  exact ((Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).coconePointUniqueUpToIso
    (colimit.isColimit _)).symm

/-- XII.4.4, essential surjectivity, for `X` H-projective over `ℂ` (Serre, GAGA, no. 16–17,
théorème 3), **conditional on Theorem A** (`hA`: every finitely presented `𝒪_{X^an}`-module is a
quotient of some `E^an`, `E` coherent) **and on Oka's theorem** (`hker`: kernels of morphisms of
finitely presented `𝒪_{X^an}`-modules are finitely presented): every coherent analytic sheaf on
`X^an` is isomorphic to `F^an` for a coherent `F`. This is the third clause of
`CoherentEquivalenceStatement`, for H-projective instead of proper `X`. -/
theorem exists_iso_analytification_of_theoremA
    (hker : ∀ {M N : (analyticSpace X).Modules} (f : M ⟶ N),
      SheafOfModules.IsFinitePresentation.{0} M → SheafOfModules.IsFinitePresentation.{0} N →
      SheafOfModules.IsFinitePresentation.{0} (Limits.kernel f))
    (hA : ∀ 𝓜 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓜 →
      ∃ (E : X.Modules) (_ : E.IsCoherent) (π : (analytification X).obj E ⟶ 𝓜), Epi π) :
    ∀ 𝓕 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓕 →
      ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓕) := fun 𝓕 h𝓕 ↦
  exists_iso_analytification_of_exists_epi (fun _ ↦ True) (by intros; trivial) hker
    (fun 𝓜 h𝓜 _ ↦
      let ⟨E, hE, π, hπ⟩ := hA 𝓜 h𝓜
      ⟨E, hE, π, hπ, trivial⟩) 𝓕 h𝓕 trivial

variable (X) in
/-- XII.4.4 for `X` H-projective over `ℂ` (Serre, GAGA, no. 12 and 16–17, théorèmes 2 and 3):
the three clauses of `CoherentEquivalenceStatement` (`F^an` is finitely presented for coherent
`F`; `F ↦ F^an` is fully faithful on coherent modules; every finitely presented
`𝒪_{X^an}`-module is some `F^an`), for H-projective instead of proper `X`, **conditional on
Theorem A** (`hA`) **and Oka's theorem** (`hker`) as in `exists_iso_analytification_of_theoremA`.
The first two clauses are unconditional. -/
theorem coherentEquivalence_of_isHProjective
    (hker : ∀ {M N : (analyticSpace X).Modules} (f : M ⟶ N),
      SheafOfModules.IsFinitePresentation.{0} M → SheafOfModules.IsFinitePresentation.{0} N →
      SheafOfModules.IsFinitePresentation.{0} (Limits.kernel f))
    (hA : ∀ 𝓜 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓜 →
      ∃ (E : X.Modules) (_ : E.IsCoherent) (π : (analytification X).obj E ⟶ 𝓜), Epi π) :
    (∀ F : X.Modules, F.IsCoherent →
      SheafOfModules.IsFinitePresentation.{0} ((analytification X).obj F)) ∧
    (∀ F G : X.Modules, F.IsCoherent → G.IsCoherent →
      Function.Bijective ((analytification X).map : (F ⟶ G) → _)) ∧
    ∀ 𝓕 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓕 →
      ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓕) :=
  ⟨fun F _ ↦ isFinitePresentation_analytification F,
    fun F G _ _ ↦ bijective_analytification_map_of_isHProjective X F G,
    exists_iso_analytification_of_theoremA hker hA⟩

end SGA.SGA1.ExposeXII.AnalyticGluing
