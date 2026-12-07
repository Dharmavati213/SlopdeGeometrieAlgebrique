/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FrechetSheafSections
import SGA.Foundations.Analytic.FrechetCompactPerturbation
import SGA.Foundations.Analytic.FrechetQuotient
import SGA.Foundations.Cohomology.CechOne

/-!
# Finiteness of `H¹` from Fréchet structures on sections (Cartan–Serre)

Let `F` be a sheaf of complex vector spaces on a compact space `X` with a family of section
functionals `J` (`TopCat.Sheaf.SectionFunctionals`) such that every `F(W)` has an admissible
(Fréchet) topology, the restriction maps are continuous, and the restriction `F(U) → F(V)` is a
compact operator whenever `closure V ⊆ U`. If every point has open neighbourhoods
`P' ⊆ closure P' ⊆ P` with `H¹(P, F) = H¹(P', F) = 0`, then `H¹(X, F)` is finite-dimensional
(`TopCat.Sheaf.SectionFunctionals.module_finite_H'_one`).

This is the argument of Cartan and Serre through L. Schwartz's theorem: choose finitely many
such pairs `Vᵢ = P'ᵢ ⊆ Uᵢ = Pᵢ` covering `X`. The Čech cochain spaces
`∏ J.Sec (U_{x₀} ∩ … ∩ U_{xₙ})` (`SectionFunctionals.SecCochain`, definitionally
`TopCat.Presheaf.CechCochain`) are Fréchet spaces, the Čech differentials
(`SectionFunctionals.cechDCLM`) and the restriction from `U` to `V`
(`SectionFunctionals.cechRefineCLM`) are continuous and linear, and the latter is compact
(`SectionFunctionals.isCompactOperator_cechRefineCLM`). The map
`Ž¹(U) × Č⁰(V) → Ž¹(V)`, `(c, b) ↦ c|_V + d b` is onto because the `Uᵢ` are `H¹`-acyclic
(`TopCat.Sheaf.exists_eq_cechRefine_add_cechD`), so by Schwartz's theorem
(`ContinuousLinearMap.finiteDimensional_quotient_range_of_surjective_coprod`) the space
`Ž¹(V) / B¹(V)` is finite-dimensional; it maps onto `H¹(X, F)` (`TopCat.Sheaf.cechOneToH'`, onto
because the `Vᵢ` are `H¹`-acyclic), `ℂ`-linearly when the `ℂ`-structure of `H¹` is the one
induced by the endomorphisms `c • -` of `F`.

The continuity and compactness of the restriction maps are hypotheses here; see
`SGA.Foundations.Analytic.FrechetSheafGluing` for their proofs from local data.

Reference: H. Cartan, J.-P. Serre, *Un théorème de finitude concernant les variétés analytiques
compactes*, C. R. Acad. Sci. Paris 237 (1953); R. Gunning, H. Rossi, *Analytic functions of
several complex variables*, VIII.A.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology TopCat.Presheaf

universe w' w u

namespace TopCat.Sheaf.SectionFunctionals

variable {X : TopCat.{u}}
  {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  [∀ W : Opens X, Module ℂ (F.obj.obj (op W))] (J : SectionFunctionals F)

section Cochains

variable {ι : Type w} (U : ι → Opens X)

/-- The Čech `n`-cochains of `F` for a family of opens `U`, as the product of the topological
vector spaces `J.Sec (U_{x₀} ∩ … ∩ U_{xₙ})`. It is definitionally `CechCochain U F.obj n`. -/
abbrev SecCochain (n : ℕ) : Type (max w u) :=
  ∀ x : Fin (n + 1) → ι, J.Sec (cechOpen U x)

include J in
/-- The Čech differential is `ℂ`-linear. -/
lemma cechD_smul_apply (n : ℕ) (c : ℂ) (s : CechCochain U F.obj n) (x : Fin (n + 2) → ι) :
    cechD U F.obj n (c • s) x = c • cechD U F.obj n s x := by
  rw [cechD_apply, cechD_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm c]
  exact congrArg _ (J.map_smul _ c _)

/-- The Čech differential `Čⁿ(U, F) → Čⁿ⁺¹(U, F)` as a continuous `ℂ`-linear map, when the
restriction maps of `F` are continuous for the topologies of `J`. -/
def cechDCLM (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h)) (n : ℕ) :
    J.SecCochain U n →L[ℂ] J.SecCochain U (n + 1) where
  toFun s := (cechD U F.obj n s : J.SecCochain U (n + 1))
  map_add' := map_add _
  map_smul' c s := funext (J.cechD_smul_apply U n c s)
  cont := by
    refine continuous_pi (A := fun x : Fin (n + 1 + 1) → ι ↦ J.Sec (cechOpen U x)) fun x ↦ ?_
    have h : Continuous fun s : J.SecCochain U n ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        J.resSec (cechOpen_le_comp U x (Fin.succAbove i)) (s (x ∘ Fin.succAbove i)) :=
      continuous_finsetSum _ fun i _ ↦
        (continuous_zsmul ((-1 : ℤ) ^ (i : ℕ))).comp ((hcont _).comp (continuous_apply _))
    exact h.congr fun s ↦ (cechD_apply U F.obj s x).symm

lemma cechDCLM_apply (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    (n : ℕ) (s : J.SecCochain U n) :
    J.cechDCLM U hcont n s = cechD U F.obj n s :=
  rfl

variable {U}

lemma cechOpen_le_cechOpen_of_le {V : ι → Opens X} (hVU : ∀ i, V i ≤ U i) {α : Type*}
    (x : α → ι) : cechOpen V x ≤ cechOpen U x :=
  le_iInf fun a ↦ (iInf_le _ a).trans (hVU (x a))

/-- The restriction of Čech cochains from `U` to a family `V` with `V i ≤ U i`, as a continuous
`ℂ`-linear map. It is `cechRefine F.obj id hVU n` (`cechRefineCLM_apply`). -/
def cechRefineCLM (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    {V : ι → Opens X} (hVU : ∀ i, V i ≤ U i) (n : ℕ) :
    J.SecCochain U n →L[ℂ] J.SecCochain V n where
  toFun s x := J.resSec (cechOpen_le_cechOpen_of_le hVU x) (s x)
  map_add' s t := funext fun x ↦ map_add _ (s x) (t x)
  map_smul' c s := funext fun x ↦ _root_.map_smul _ c (s x)
  cont := continuous_pi (A := fun x : Fin (n + 1) → ι ↦ J.Sec (cechOpen V x)) fun x ↦
    (hcont _).comp (continuous_apply x)

lemma cechRefineCLM_apply (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    {V : ι → Opens X} (hVU : ∀ i, V i ≤ U i) (n : ℕ) (s : J.SecCochain U n) :
    J.cechRefineCLM hcont hVU n s = cechRefine F.obj id hVU n s :=
  rfl

/-- If `closure (V i) ⊆ U i` for all `i` (finitely many) and the restriction `F(W) → F(W')` is a
compact operator whenever `closure W' ⊆ W`, the restriction of Čech cochains from `U` to `V` is a
compact operator. -/
lemma isCompactOperator_cechRefineCLM [Finite ι]
    (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    (hcpt : ∀ {U V : Opens X} (h : V ≤ U), closure (V : Set X) ⊆ U →
      IsCompactOperator (J.resSec h))
    {V : ι → Opens X} (hVU : ∀ i, V i ≤ U i) (hcl : ∀ i, closure (V i : Set X) ⊆ U i) (n : ℕ) :
    IsCompactOperator (J.cechRefineCLM hcont hVU n) := by
  refine IsCompactOperator.piMap (E := fun x : Fin (n + 1) → ι ↦ J.Sec (cechOpen U x))
    (F := fun x : Fin (n + 1) → ι ↦ J.Sec (cechOpen V x)) fun x ↦ hcpt _ ?_
  change closure _ ⊆ ((⨅ a, U (x a) : Opens X) : Set X)
  rw [Opens.coe_iInf]
  exact Set.subset_iInter fun a ↦
    (closure_mono (SetLike.coe_subset_coe.2 (cechOpen_le V x a))).trans (hcl _)

end Cochains

variable [HasExt.{w'} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **Cartan–Serre finiteness in degree one**, abstract form. Let `F` be a sheaf of complex
vector spaces on a compact space `X` with a family of section functionals `J` such that every
`F(W)` has an admissible (Fréchet) topology, the restriction maps are continuous, and
`F(U) → F(V)` is a compact operator whenever `closure V ⊆ U`. Assume that every point `x` has
open neighbourhoods `P' ⊆ closure P' ⊆ P` with `H¹(P, F) = H¹(P', F) = 0`. Then `H¹(X, F)` is a
finitely generated (i.e. finite-dimensional) `ℂ`-vector space, for any `ℂ`-structure on `H¹`
induced by a family `θ c` of endomorphisms of `F` acting on sections as `c • -`. -/
theorem module_finite_H'_one [CompactSpace X]
    (hall : ∀ W : Opens X, J.HasAdmissible W)
    (hcont : ∀ {W W' : Opens X} (h : W' ≤ W), Continuous (J.resSec h))
    (hcpt : ∀ {U V : Opens X} (h : V ≤ U), closure (V : Set X) ⊆ U →
      IsCompactOperator (J.resSec h))
    (hpair : ∀ x : X, ∃ P P' : Opens X, x ∈ P' ∧ P' ≤ P ∧ closure (P' : Set X) ⊆ P ∧
      Subsingleton (F.H' 1 P) ∧ Subsingleton (F.H' 1 P'))
    (θ : ℂ → (F ⟶ F))
    (hθ : ∀ (c : ℂ) (W : Opens X) (x : F.obj.obj (op W)), (θ c).hom.app (op W) x = c • x)
    [Module ℂ (F.H' 1 ⊤)]
    (hmod : ∀ (c : ℂ) (y : F.H' 1 ⊤), c • y = CategoryTheory.Sheaf.H'.map (θ c) 1 ⊤ y) :
    Module.Finite ℂ (F.H' 1 ⊤) := by
  classical
  choose P P' hxP' hP'P hcl hP hP' using hpair
  -- a finite subcover by the `P' x`
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (P' x : Set X))
    (fun x ↦ (P' x).isOpen) fun y _ ↦ Set.mem_iUnion.2 ⟨y, hxP' y⟩
  let U : t → Opens X := fun i ↦ P i.1
  let V : t → Opens X := fun i ↦ P' i.1
  have hVU : ∀ i, V i ≤ U i := fun i ↦ hP'P i.1
  have hV : ⨆ i, V i = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ ?_
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hy⟩
  have hU : ⨆ i, U i = ⊤ := eq_top_iff.2 (hV.symm.le.trans (iSup_mono hVU))
  have hT2 : ∀ W : Opens X, T2Space (J.Sec W) := fun W ↦ J.t2Space (hall W)
  -- the spaces of cocycles
  let A := LinearMap.ker (J.cechDCLM U hcont 1 : J.SecCochain U 1 →ₗ[ℂ] J.SecCochain U 2)
  let Z := LinearMap.ker (J.cechDCLM V hcont 1 : J.SecCochain V 1 →ₗ[ℂ] J.SecCochain V 2)
  have hA : IsClosed (A : Set (J.SecCochain U 1)) := (J.cechDCLM U hcont 1).isClosed_ker
  have hZ : IsClosed (Z : Set (J.SecCochain V 1)) := (J.cechDCLM V hcont 1).isClosed_ker
  have : CompleteSpace A := hA.completeSpace_coe
  have : CompleteSpace Z := hZ.completeSpace_coe
  -- restriction of cocycles and coboundaries
  have hrZ : ∀ a : A, J.cechRefineCLM hcont hVU 1 (A.subtypeL a) ∈ Z := fun a ↦ by
    have ha : cechD U F.obj 1 a.1 = 0 := LinearMap.mem_ker.1 a.2
    exact LinearMap.mem_ker.2 ((cechD_cechRefine F.obj id hVU a.1).trans
      ((congrArg (cechRefine F.obj id hVU 2) ha).trans (map_zero _)))
  let r : A →L[ℂ] Z := ((J.cechRefineCLM hcont hVU 1).comp A.subtypeL).codRestrict Z hrZ
  let d : J.SecCochain V 0 →L[ℂ] Z := (J.cechDCLM V hcont 0).codRestrict Z fun b ↦
    LinearMap.mem_ker.2 (cechD_cechD V F.obj 0 b)
  have hr : IsCompactOperator r :=
    ((J.isCompactOperator_cechRefineCLM hcont hcpt hVU (fun i ↦ hcl i.1) 1).comp_clm
      A.subtypeL).codRestrict hrZ hZ
  have hrd : Function.Surjective (r.coprod d) := by
    intro z
    obtain ⟨c, hc, b, hb⟩ := exists_eq_cechRefine_add_cechD F U hU id hVU hV
      (fun i ↦ hP i.1) z.1 (LinearMap.mem_ker.1 z.2)
    exact ⟨(⟨c, LinearMap.mem_ker.2 hc⟩, b), Subtype.ext hb.symm⟩
  have hfin := ContinuousLinearMap.finiteDimensional_quotient_range_of_surjective_coprod hr hrd
  -- the map from cocycles to `H¹`
  let Φ : Z →ₗ[ℂ] F.H' 1 ⊤ :=
    { toFun := fun z ↦ cechOneToH' F V hV ⟨z.1, mem_cechCocycles_iff.2 (LinearMap.mem_ker.1 z.2)⟩
      map_add' := fun z z' ↦ by
        rw [← map_add]
        rfl
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply, hmod, ← cechOneToH'_naturality]
        congr 1
        exact Subtype.ext (funext fun x ↦ (hθ c _ (z.1 x)).symm) }
  have hΦ : LinearMap.range (d : J.SecCochain V 0 →ₗ[ℂ] Z) ≤ LinearMap.ker Φ := by
    rintro _ ⟨b, rfl⟩
    exact LinearMap.mem_ker.2 ((cechOneToH'_eq_zero_iff F V hV _).2
      (mem_cechCoboundaries_iff.2 ⟨b, rfl⟩))
  refine Module.Finite.of_surjective ((LinearMap.range (d : J.SecCochain V 0 →ₗ[ℂ] Z)).liftQ Φ hΦ)
    fun y ↦ ?_
  obtain ⟨c, hc⟩ := cechOneToH'_surjective F V hV (fun i ↦ hP' i.1) y
  exact ⟨Submodule.Quotient.mk ⟨c.1, LinearMap.mem_ker.2 (mem_cechCocycles_iff.1 c.2)⟩, hc⟩

end TopCat.Sheaf.SectionFunctionals
