/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGASerreQuotient
import SGA.SGA1.ExposeXII.GAGASerreStep
import SGA.SGA1.ExposeXII.GAGACoherence
import SGA.Foundations.Analytic.CartanSerreOne

/-!
# SGA 1, Exposé XII, 4.4 for projective `X`: essential surjectivity (Serre's GAGA, théorème 3)

Let `X` be H-projective over `ℂ`. This file proves that every coherent (= finitely presented)
analytic sheaf on `X^an` is isomorphic to `F^an` for a coherent `𝒪_X`-module `F` (Serre, GAGA,
no. 16–17, théorème 3), using the Cartan–Serre finiteness theorem in degree one
(`AnalyticGeometry.CartanSerreFinitenessOneStatement`: `H¹` of a coherent analytic sheaf on a
compact analytic space is finite-dimensional), and assembles XII.4.4 for H-projective `X`
(`projectiveCoherentEquivalence_of_cartanSerreFinitenessOne`, the statement being
`ProjectiveCoherentEquivalenceStatement`; `projectiveCoherentEquivalence_of_cartanSerreFiniteness`
from the theorem in all degrees). The Cartan–Serre theorem in degree one is proved
(`AnalyticGeometry.cartanSerreFinitenessOneStatement`, `SGA.Foundations.Analytic.CartanSerreOne`),
so XII.4.4 holds for H-projective `X` (`projectiveCoherentEquivalenceStatement`).

Serre's argument: embed `X` in `ℙⁿ_ℂ` by `i`, let `𝓛` be the inverse image of `L_X = i^* 𝒪(1)` on
`X^an` and `ℓ_c` the section of `𝓛` defined by a linear form `c`. `S(k)`
(`AlgebraicOfKilledBy i k`) says that the finitely presented modules killed by `k` linearly
independent forms are algebraic.

* `algebraicOfKilledBy_self`: `S(n)` (the support is a point at most);
* `exists_epi_free_twist_of_algebraicOfKilledBy_succ`: for `k < n`, `S(k+1)` implies Theorem A
  for modules killed by `k` forms: `𝓜 ⊗ 𝓛^{⊗D}` is a quotient of some `𝒪_{X^an}^N` (Serre's
  hyperplane step `exists_generatedAt_twist_of_algebraic` at each point, monotonicity of the
  generation loci, compactness of `X^an`);
* `algebraicOfKilledBy_of_exists_epi`: Theorem A for modules killed by `k` forms implies `S(k)`
  (untwisting, largest quotient killed by the forms, Oka, full faithfulness;
  `SGA.SGA1.ExposeXII.GAGASerreQuotient`, `SGA.SGA1.ExposeXII.GAGAEssSurj`);
* `algebraicOfKilledBy_of_le`, `exists_iso_analytification_of_cartanSerreFiniteness`: downward
  induction down to `S(0)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [-simp] PresheafOfModules.presheaf_obj_coe

open CategoryTheory Limits AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] {n : ℕ}
  (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))

/-- `𝓜` is killed by the sections `ℓ_{C j}` of `L_X^an` defined by the linear forms `C j`
(Serre, GAGA, no. 16). -/
def IsKilledByLinearForms {k : ℕ} (C : Fin k → Fin (n + 1) → ℂ)
    (𝓜 : (analyticSpace X).Modules) : Prop :=
  ∀ j, (anCocycle i).IsKilledBy (anLinearSection i (C j)) 𝓜

/-- Serre's induction statement `S(k)` (GAGA, no. 16): every finitely presented
`𝒪_{X^an}`-module killed by `k` linearly independent linear forms is isomorphic to `F^an` for a
coherent `F`. -/
def AlgebraicOfKilledBy (k : ℕ) : Prop :=
  ∀ C : Fin k → Fin (n + 1) → ℂ, LinearIndependent ℂ C → ∀ 𝓜 : (analyticSpace X).Modules,
    SheafOfModules.IsFinitePresentation.{0} 𝓜 → IsKilledByLinearForms i C 𝓜 →
      ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓜)

/-- Theorem A for modules killed by `k` independent linear forms, in its twisted form
(`𝓜 ⊗ 𝓛^{⊗D}` is a quotient of some `𝒪_{X^an}^N`), implies `S(k)`: untwist
(`exists_epi_analytification_of_epi_twist`), pass to the largest quotient killed by the forms
(`exists_epi_analytification_isKilledBy`), and conclude with Oka and full faithfulness
(`exists_iso_analytification_of_exists_epi`). -/
theorem algebraicOfKilledBy_of_exists_epi {k : ℕ}
    (hA : ∀ C : Fin k → Fin (n + 1) → ℂ, LinearIndependent ℂ C →
      ∀ 𝓜 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓜 →
        IsKilledByLinearForms i C 𝓜 →
          ∃ (D : ℤ) (N : ℕ) (π : SheafOfModules.free (Fin N) ⟶ (anCocycle i).twist 𝓜 D), Epi π) :
    AlgebraicOfKilledBy i k := by
  intro C hC 𝓜 h𝓜 hk
  refine exists_iso_analytification_of_exists_epi (IsKilledByLinearForms i C)
    (fun ι _ hN j ↦ (hN j).of_mono ι) (fun f hM hN ↦ isFinitePresentation_kernel f)
    (fun 𝓜' h𝓜' hk' ↦ ?_) 𝓜 h𝓜 hk
  obtain ⟨D, N, π, hπ⟩ := hA C hC 𝓜' h𝓜' hk'
  obtain ⟨E, hE, π', hπ'⟩ := exists_epi_analytification_of_epi_twist i π hπ
  obtain ⟨E', hE', q, hq, hkE', hfac⟩ := exists_epi_analytification_isKilledBy i E C
  obtain ⟨g, hg⟩ := hfac 𝓜' π' hk'
  exact ⟨E', hE', g, epi_of_epi_fac hg, hkE'⟩

/-- The base case `S(n)` of Serre's induction: a module killed by `n` independent linear forms is
supported at one point at most (`exists_epi_free_of_isKilledBy_of_linearIndependent`). -/
theorem algebraicOfKilledBy_self [IsClosedImmersion i] [i.IsOver (Spec (.of ℂ))] :
    AlgebraicOfKilledBy i n :=
  algebraicOfKilledBy_of_exists_epi i fun C hC 𝓜 h𝓜 hk ↦ by
    obtain ⟨N, π, hπ⟩ := exists_epi_free_of_isKilledBy_of_linearIndependent i C hC 𝓜 h𝓜 hk
    exact ⟨0, N, π ≫ ((anCocycle i).twistZeroIso 𝓜).inv, epi_comp' hπ inferInstance⟩

/-- If `𝓜` is killed by `ℓ_c` and `c` does not vanish at `x`, every twist of `𝓜` is generated by
its global sections at `x` (its stalk at `x` is zero). -/
lemma generatedAt_twist_of_isKilledBy [i.IsOver (Spec (.of ℂ))] {c : Fin (n + 1) → ℂ}
    {𝓜 : (analyticSpace X).Modules} (h𝓜 : (anCocycle i).IsKilledBy (anLinearSection i c) 𝓜)
    {x : analyticSpace X} (hx : c ∉ linearVanishing i x) (d : ℤ) :
    ((anCocycle i).twist 𝓜 d).GeneratedAt x := by
  have hz := ModuleCat.isZero_iff_subsingleton.mp (isZero_stalk_of_isKilledBy i h𝓜 hx)
  obtain ⟨k, hk⟩ := (anCocycle i).exists_mem_cover x
  refine Modules.generatedAt_of_isZero_stalk x (ModuleCat.isZero_iff_subsingleton.mpr ?_)
  exact ((anCocycle i).twistStalkLinearEquiv k hk 𝓜 d).toEquiv.subsingleton

/-- The generation loci of the twists `𝓜 ⊗ 𝓛^{⊗d}` increase with `d`
(`generatedAt_twist_add_one`). -/
lemma monotone_generatedAt_twist [i.IsOver (Spec (.of ℂ))] (𝓜 : (analyticSpace X).Modules) :
    Monotone fun d : ℤ ↦ {x | ((anCocycle i).twist 𝓜 d).GeneratedAt x} := by
  intro a b hab x hx
  induction b, hab using Int.leInduction with
  | base => exact hx
  | succ b _ ih => exact generatedAt_twist_add_one i 𝓜 x b ih

/-- **Theorem A for modules killed by `k < n` independent linear forms**, from `S(k+1)` and
Serre's hyperplane step `exists_generatedAt_twist_of_algebraic` (GAGA, no. 16; it uses the
Cartan–Serre finiteness theorem `hCS`): `𝓜 ⊗ 𝓛^{⊗D}` is a quotient of some
`𝒪_{X^an}^N`. At a point `x` where some `ℓ_{C j}` does not vanish the stalks are zero; otherwise
pick a form `c` vanishing at `x`, independent of the `C j`; the kernel and the cokernel of
multiplication by `ℓ_c` are killed by `k + 1` independent forms, hence algebraic by `S(k+1)`, and
the hyperplane step gives generation at `x` for `d ≫ 0`. The generation loci are open and
increase with `d`, and `X^an` is compact. -/
theorem exists_epi_free_twist_of_algebraicOfKilledBy_succ [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℂ))]
    (hCS : CartanSerreFinitenessOneStatement)
    {k : ℕ} (hk : k < n) (hS : AlgebraicOfKilledBy i (k + 1)) (C : Fin k → Fin (n + 1) → ℂ)
    (hC : LinearIndependent ℂ C) (𝓜 : (analyticSpace X).Modules)
    (h𝓜 : SheafOfModules.IsFinitePresentation.{0} 𝓜) (hkC : IsKilledByLinearForms i C 𝓜) :
    ∃ (D : ℤ) (N : ℕ) (π : SheafOfModules.free (Fin N) ⟶ (anCocycle i).twist 𝓜 D), Epi π := by
  have hgen : ∀ x, ∃ d₀ : ℤ, ∀ d ≥ d₀, ((anCocycle i).twist 𝓜 d).GeneratedAt x := by
    intro x
    by_cases hx : ∀ j, C j ∈ linearVanishing i x
    · have hV : Submodule.span ℂ (Set.range C) ≤ linearVanishing i x :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hx)
      have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range C)) < n := by
        rw [finrank_span_eq_card hC, Fintype.card_fin]
        exact hk
      obtain ⟨c, hcx, hcC⟩ := exists_mem_linearVanishing_notMem i x hfin
      let μ := (anCocycle i).mulSection (anLinearSection i c) 𝓜
      have : 𝓜.IsFinitePresentation := h𝓜
      have : ((anCocycle i).twist 𝓜 ((1 : ℕ) : ℤ)).IsFinitePresentation :=
        (anCocycle i).isFinitePresentation_twist 𝓜 _
      have hC' : LinearIndependent ℂ (Fin.cons c C : Fin (k + 1) → Fin (n + 1) → ℂ) :=
        hC.finCons hcC
      have hkK : IsKilledByLinearForms i (Fin.cons c C) (kernel μ) := by
        intro j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · rw [Fin.cons_zero]
          exact (anCocycle i).isKilledBy_kernel_mulSection _
        · rw [Fin.cons_succ]
          exact (hkC j).kernel_mulSection _
      have hkQ : IsKilledByLinearForms i (Fin.cons c C) (cokernel μ) := by
        intro j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · rw [Fin.cons_zero]
          exact (anCocycle i).isKilledBy_cokernel_mulSection _
        · rw [Fin.cons_succ]
          exact (hkC j).cokernel_mulSection _
      obtain ⟨d₁, hd₁⟩ := exists_generatedAt_twist_of_algebraic i hCS 𝓜 h𝓜 c
        (hS _ hC' (kernel μ) (isFinitePresentation_kernel μ) hkK)
        (hS _ hC' (cokernel μ) (isFinitePresentation_cokernel μ) hkQ)
      exact ⟨d₁, fun d hd ↦ hd₁ d hd x hcx⟩
    · obtain ⟨j, hj⟩ := not_forall.mp hx
      exact ⟨0, fun d _ ↦ generatedAt_twist_of_isKilledBy i (hkC j) hj d⟩
  have : 𝓜.IsFiniteType := Modules.isFiniteType_of_isFinitePresentation 𝓜
  have hft : ∀ d, ((anCocycle i).twist 𝓜 d).IsFiniteType := fun d ↦
    (anCocycle i).isFiniteType_twist 𝓜 d
  obtain ⟨D, hD⟩ := isCompact_univ.elim_directed_cover
    (fun d : ℤ ↦ {x | ((anCocycle i).twist 𝓜 d).GeneratedAt x})
    (fun d ↦ have := hft d; Modules.isOpen_setOf_generatedAt _)
    (fun x _ ↦ Set.mem_iUnion.mpr (let ⟨d₀, h⟩ := hgen x; ⟨d₀, h d₀ le_rfl⟩))
    (monotone_generatedAt_twist i 𝓜).directed_le
  have := hft D
  obtain ⟨N, π, hπ⟩ := Modules.exists_epi_free_fin_of_forall_generatedAt
    (M := (anCocycle i).twist 𝓜 D) fun x ↦ hD (Set.mem_univ x)
  exact ⟨D, N, π, hπ⟩


/-- **Serre's downward induction** (GAGA, no. 16), given Cartan–Serre for `H¹` (`hCS`): `S(k)` holds
for every `k ≤ n`. -/
theorem algebraicOfKilledBy_of_le [IsClosedImmersion i] [i.IsOver (Spec (.of ℂ))]
    (hCS : CartanSerreFinitenessOneStatement)
    {k : ℕ} (hk : k ≤ n) : AlgebraicOfKilledBy i k :=
  Nat.decreasingInduction (motive := fun k _ ↦ AlgebraicOfKilledBy i k)
    (fun _ hk ih ↦ algebraicOfKilledBy_of_exists_epi i fun C hC 𝓜 h𝓜 hkC ↦
      exists_epi_free_twist_of_algebraicOfKilledBy_succ i hCS hk ih C hC 𝓜 h𝓜 hkC)
    (algebraicOfKilledBy_self i) hk

/-- `S(0)`, given Cartan–Serre for `H¹` (`hCS`): every finitely presented `𝒪_{X^an}`-module is
isomorphic to `F^an` for a coherent `F`. -/
theorem exists_iso_analytification_of_closedImmersion [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℂ))]
    (hCS : CartanSerreFinitenessOneStatement)
    (𝓜 : (analyticSpace X).Modules) (h𝓜 : SheafOfModules.IsFinitePresentation.{0} 𝓜) :
    ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓜) :=
  algebraicOfKilledBy_of_le i hCS (Nat.zero_le n) Fin.elim0 linearIndependent_empty_type 𝓜 h𝓜
    fun j ↦ j.elim0

omit [IsHProjective (X ↘ Spec (.of ℂ))] in
/-- On the analytic space of an empty scheme, every `𝒪_{X^an}`-module is `F^an` for any `F`. -/
theorem exists_iso_analytification_of_isEmpty [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [IsSeparated (X ↘ Spec (.of ℂ))] [IsEmpty X] (F : X.Modules)
    (𝓜 : (analyticSpace X).Modules) : Nonempty ((analytification X).obj F ≅ 𝓜) := by
  have : IsEmpty (analyticSpace X) := ⟨fun x ↦ isEmptyElim ((toScheme X).base x)⟩
  have : IsIso (0 : (analytification X).obj F ⟶ 𝓜) :=
    Modules.isIso_of_forall_isIso_stalkFunctor_map _ fun x ↦ isEmptyElim x
  exact ⟨asIso 0⟩

/-- **XII.4.4, essential surjectivity, for H-projective `X`** (Serre, GAGA, no. 16–17,
théorème 3), **conditional only on the Cartan–Serre finiteness theorem in degree one** `hCS`
(`H¹` of a coherent analytic sheaf on a compact analytic space is finite-dimensional): every
finitely presented `𝒪_{X^an}`-module is isomorphic to `F^an` for a coherent `F`. Embed `X` in `ℙⁿ_ℂ`
(`exists_closedImmersion_projectiveSpace`) and run Serre's induction
(`exists_iso_analytification_of_closedImmersion`); an empty `X` is trivial. -/
theorem exists_iso_analytification_of_cartanSerreFiniteness
    (hCS : CartanSerreFinitenessOneStatement) (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsHProjective (X ↘ Spec (.of ℂ))] (𝓕 : (analyticSpace X).Modules)
    (h𝓕 : SheafOfModules.IsFinitePresentation.{0} 𝓕) :
    ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓕) := by
  rcases exists_closedImmersion_projectiveSpace X with hX | ⟨n, i, hi, hio⟩
  · exact ⟨CohomologyAux.unitModule X, inferInstance, exists_iso_analytification_of_isEmpty _ 𝓕⟩
  · exact exists_iso_analytification_of_closedImmersion i hCS 𝓕 h𝓕

end AnalyticGluing

open AnalyticGluing

/-- XII.4.4 for projective `X` (statement; Serre, GAGA, no. 12–17, théorèmes 2 and 3): for `X`
H-projective over `ℂ`, (1) `F^an` is a finitely presented (= coherent, by Oka)
`𝒪_{X^an}`-module for every coherent `𝒪_X`-module `F`; (2) `F ↦ F^an` is fully faithful on
coherent modules; (3) every finitely presented `𝒪_{X^an}`-module is isomorphic to `F^an` for a
coherent `F`. This is `CoherentEquivalenceStatement` (XII.4.4, stated there for proper `X`)
restricted to H-projective `X`. Stated in universe `0`. -/
def ProjectiveCoherentEquivalenceStatement : Prop :=
  ∀ (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))],
    (∀ F : X.Modules, F.IsCoherent →
      SheafOfModules.IsFinitePresentation.{0} ((analytification X).obj F)) ∧
    (∀ F G : X.Modules, F.IsCoherent → G.IsCoherent →
      Function.Bijective ((analytification X).map : (F ⟶ G) → _)) ∧
    ∀ 𝓕 : (analyticSpace X).Modules, SheafOfModules.IsFinitePresentation.{0} 𝓕 →
      ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓕)

/-- XII.4.4 for proper `X` implies XII.4.4 for H-projective `X` (H-projective morphisms are
proper, `IsHProjective.isProper`). -/
theorem projectiveCoherentEquivalence_of_coherentEquivalence
    (h : CoherentEquivalenceStatement) : ProjectiveCoherentEquivalenceStatement :=
  fun X _ _ ↦ h X

/-- **XII.4.4 for projective `X`** (Serre, GAGA, no. 12–17, théorèmes 1–3; SGA 1 XII.4.4 for
H-projective instead of proper `X`), **conditional only on the Cartan–Serre finiteness theorem in
degree one** (`AnalyticGeometry.CartanSerreFinitenessOneStatement`: `H¹` of a coherent analytic
sheaf on a compact complex analytic space is finite-dimensional), which is proved as
`AnalyticGeometry.cartanSerreFinitenessOneStatement` (see `projectiveCoherentEquivalenceStatement`).
Everything else is proved: (1) `isFinitePresentation_analytification`; (2) full
faithfulness, `bijective_analytification_map_of_isHProjective` (from théorème 1, XII.4.3 for
H-projective `X`); (3) essential surjectivity by Serre's induction on the number of linear forms
killing a coherent analytic sheaf (`exists_iso_analytification_of_cartanSerreFiniteness`), which
uses Oka's coherence theorem (`isCoherent_unit_analyticSpace`), Serre vanishing and global
generation on `X` and the compactness of `X^an`. -/
theorem projectiveCoherentEquivalence_of_cartanSerreFinitenessOne
    (hCS : CartanSerreFinitenessOneStatement) : ProjectiveCoherentEquivalenceStatement :=
  fun X _ _ ↦ ⟨fun F _ ↦ isFinitePresentation_analytification F,
    fun F G _ _ ↦ bijective_analytification_map_of_isHProjective X F G,
    exists_iso_analytification_of_cartanSerreFiniteness hCS X⟩

/-- XII.4.4 for projective `X`, conditional on the Cartan–Serre finiteness theorem in all degrees
(`AnalyticGeometry.CartanSerreFinitenessStatement`); only its case `q = 1` is used
(`projectiveCoherentEquivalence_of_cartanSerreFinitenessOne`). -/
theorem projectiveCoherentEquivalence_of_cartanSerreFiniteness
    (hCS : CartanSerreFinitenessStatement) : ProjectiveCoherentEquivalenceStatement :=
  projectiveCoherentEquivalence_of_cartanSerreFinitenessOne hCS.one

/-- **XII.4.4 for projective `X`** (Serre, GAGA, no. 12–17, théorèmes 1–3; SGA 1 XII.4.4 for
H-projective instead of proper `X`): for `X` H-projective over `ℂ`, `F ↦ F^an` is an equivalence
between coherent `𝒪_X`-modules and finitely presented `𝒪_{X^an}`-modules. This is
`projectiveCoherentEquivalence_of_cartanSerreFinitenessOne` with the Cartan–Serre finiteness
theorem in degree one, `AnalyticGeometry.cartanSerreFinitenessOneStatement`. -/
theorem projectiveCoherentEquivalenceStatement : ProjectiveCoherentEquivalenceStatement :=
  projectiveCoherentEquivalence_of_cartanSerreFinitenessOne cartanSerreFinitenessOneStatement

end SGA.SGA1.ExposeXII
