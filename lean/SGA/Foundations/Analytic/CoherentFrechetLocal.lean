/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentFrechet
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Local presentations of sections and continuity of jet functionals

Two inputs for the Fréchet topologies on sections of coherent analytic sheaves used in the
Cartan–Serre finiteness theorem.

* `AnalyticGeometry.exists_nhds_forall_openBox_sectionPresentation_of_isFinitePresentation`:
  for a module `M` of finite presentation over the structure sheaf of an open `Ω ⊆ ℂ^σ`, every
  `x ∈ Ω` has an open neighbourhood `N ⊆ Ω` such that the sections `M(P)` over every open box
  `P ⊆ N` have a presentation (`AnalyticGeometry.SectionPresentation`), hence a Fréchet
  topology. Unlike `AnalyticGeometry.exists_nhds_forall_openBox_sectionPresentation`, no global
  epimorphism `𝒪^r ↠ M` on `Ω` is needed: a finite presentation of `M` on an open subspace
  `W ∋ x` of `Ω` (`LocallyRingedSpace.Modules.exists_finitePresentation_restrictOpen`) gives an
  epimorphism `𝒪^I ↠ M|_W`, onto on sections over the boxes near `x` by Theorem B on small boxes
  (`LocallyRingedSpace.Modules.exists_surjective_app_of_epi` on `W`, with Oka's theorem and
  Hilbert's syzygy theorem).
* `AnalyticGeometry.continuous_of_holomorphicTaylorSeries_mem_pow`: a `ℂ`-linear functional on
  the Fréchet space `𝒪(W)` which vanishes on the functions whose Taylor series at a point `z`
  lies in `𝔪ᵐ` is continuous: it is a linear combination of the finitely many Taylor coefficients
  of order `< m` at `z` (`mem_span_of_iInf_ker_le_ker`), which are continuous
  (`AnalyticGeometry.continuous_coeff_holomorphicTaylorSeries`, Cauchy's estimates).

References: Grauert–Remmert, *Theory of Stein spaces*, Chapter V, §6; Gunning–Rossi, *Analytic
functions of several complex variables*, VIII.A; J.-P. Serre, *Un théorème de dualité*, §2.
-/

noncomputable section

-- as in `SGA.Foundations.Analytic.CoherentFrechet`: the sections of restricted module sheaves are
-- only defeq to the sections over the image open after unfolding
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry Topology Filter Set
  MvPowerSeries

namespace AnalyticGeometry

open LocallyRingedSpace Modules

variable {σ : Type} [Fintype σ]

/-! ### Taylor coefficients as linear functionals -/

/-- The Taylor series at `z` of a sum is the sum of the Taylor series. -/
lemma holomorphicTaylorSeries_add {W : Opens (σ → ℂ)} (z : W) (f g : holomorphicFunctions W) :
    holomorphicTaylorSeries z (f + g) =
      holomorphicTaylorSeries z f + holomorphicTaylorSeries z g := by
  have h : extendByZero ⇑((f + g : holomorphicFunctions W) : C(W, ℂ)) =
      extendByZero ⇑(f : C(W, ℂ)) + extendByZero ⇑(g : C(W, ℂ)) := by
    funext y
    by_cases hy : y ∈ (W : Set (σ → ℂ)) <;> simp [extendByZero, hy]
  simp only [holomorphicTaylorSeries]
  rw [← map_add, ← germOf_add]
  exact congrArg _ (germOf_congr _ (Filter.EventuallyEq.of_eq h))

/-- The Taylor series at `z` of `c • f` is `c` times the Taylor series of `f`. -/
lemma coe_holomorphicTaylorSeries_smul {W : Opens (σ → ℂ)} (z : W) (c : ℂ)
    (f : holomorphicFunctions W) :
    (holomorphicTaylorSeries z (c • f) : MvPowerSeries σ ℂ) =
      c • (holomorphicTaylorSeries z f : MvPowerSeries σ ℂ) := by
  have hb : c • (holomorphicTaylorSeries z f : MvPowerSeries σ ℂ) ∈ convergent σ ℂ :=
    Subalgebra.smul_mem _ (holomorphicTaylorSeries z f).2 c
  refine coe_convergentStalkEquiv_symm_germOf_eq ((c • f).2 z) hb ?_
  have h1 := convergentStalkEquiv_holomorphicTaylorSeries z f
  rw [convergentStalkEquiv_apply, convergentToStalk_apply, germOf_eq_germOf_iff] at h1
  filter_upwards [h1] with y hy
  rw [tsumEval_smul, hy]
  by_cases hy' : y ∈ (W : Set (σ → ℂ)) <;> simp [extendByZero, hy']

/-- The Taylor coefficient of index `α` at `z ∈ W`, as a `ℂ`-linear functional on `𝒪(W)`; it is
continuous (`continuous_holomorphicTaylorCoeff`). -/
def holomorphicTaylorCoeff {W : Opens (σ → ℂ)} (z : W) (α : σ →₀ ℕ) :
    holomorphicFunctions W →ₗ[ℂ] ℂ where
  toFun f := coeff α (holomorphicTaylorSeries z f : MvPowerSeries σ ℂ)
  map_add' f g := by rw [holomorphicTaylorSeries_add, Subalgebra.coe_add, map_add]
  map_smul' c f := by
    rw [coe_holomorphicTaylorSeries_smul, (coeff α).map_smul]
    rfl

@[simp] lemma holomorphicTaylorCoeff_apply {W : Opens (σ → ℂ)} (z : W) (α : σ →₀ ℕ)
    (f : holomorphicFunctions W) :
    holomorphicTaylorCoeff z α f = coeff α (holomorphicTaylorSeries z f : MvPowerSeries σ ℂ) :=
  rfl

/-- The Taylor coefficients at a point are continuous on the Fréchet space `𝒪(W)`. -/
lemma continuous_holomorphicTaylorCoeff {W : Opens (σ → ℂ)} (z : W) (α : σ →₀ ℕ) :
    Continuous (holomorphicTaylorCoeff z α) :=
  continuous_coeff_holomorphicTaylorSeries z α

/-- **Functionals seeing only finitely many Taylor coefficients are continuous**: a `ℂ`-linear
functional `L` on the Fréchet space `𝒪(W)` vanishing on every function whose Taylor series at
`z` lies in `𝔪ᵐ` (i.e. has order `≥ m`) is continuous. Indeed `L` is a linear combination of the
Taylor coefficients at `z` of index `α` with all `αᵢ < m`. -/
theorem continuous_of_holomorphicTaylorSeries_mem_pow {W : Opens (σ → ℂ)} (z : W) (m : ℕ)
    (L : holomorphicFunctions W →ₗ[ℂ] ℂ)
    (hL : ∀ f, holomorphicTaylorSeries z f ∈ IsLocalRing.maximalIdeal (convergent σ ℂ) ^ m →
      L f = 0) :
    Continuous L := by
  classical
  let e : (σ → Fin m) → (σ →₀ ℕ) := fun a ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)
  let c : (σ → Fin m) → holomorphicFunctions W →ₗ[ℂ] ℂ := fun a ↦ holomorphicTaylorCoeff z (e a)
  have hspan : L ∈ Submodule.span ℂ (Set.range c) := by
    refine mem_span_of_iInf_ker_le_ker fun f hf ↦ ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf
    rw [LinearMap.mem_ker]
    refine hL f (mem_maximalIdeal_pow_convergent_iff.mpr (nat_le_order fun d hd ↦ ?_))
    have hdi : ∀ i, d i < m := fun i ↦ (Finsupp.le_degree i d).trans_lt hd
    have hed : e (fun i ↦ ⟨d i, hdi i⟩) = d := by
      ext i
      simp [e]
    have := hf (fun i ↦ ⟨d i, hdi i⟩)
    rwa [holomorphicTaylorCoeff_apply, hed] at this
  clear hL
  induction hspan using Submodule.span_induction with
  | mem L hL' =>
    obtain ⟨a, rfl⟩ := hL'
    exact continuous_holomorphicTaylorCoeff z (e a)
  | zero => exact continuous_zero
  | add L₁ L₂ _ _ h₁ h₂ => exact h₁.add h₂
  | smul k L₁ _ h₁ => exact h₁.const_smul k

/-! ### Presentations of sections over small boxes -/

/-- Let `φ : 𝒪^I ⟶ M|_U` be a morphism of modules on the open subspace `U` of `X`, onto on
sections over an open `V` of `U`. Then the images of the basis sections generate the sections of
`M` over the image of `V` in `X`, over the ring of sections of `𝒪_X`. -/
lemma exists_eq_sum_smul_of_surjective_app_restrictOpen {X : LocallyRingedSpace.{0}}
    {M : X.Modules} {U : Opens X} {I : Type} [Fintype I]
    (φ : freeModule (X.restrict U.isOpenEmbedding) I ⟶ (restrictOpenFunctor U).obj M)
    (V : Opens (X.restrict U.isOpenEmbedding)) (hφ : Function.Surjective (φ.val.app (op V)))
    (s : M.presheaf.obj (op (TopCat.Sheaf.openImage V))) :
    ∃ a : I → X.presheaf.obj (op (TopCat.Sheaf.openImage V)),
      s = ∑ i, a i • (show M.presheaf.obj (op (TopCat.Sheaf.openImage V)) from
        φ.val.app (op V) (freeBasis i V)) := by
  obtain ⟨f, hf⟩ := hφ s
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeBasis V f
  refine ⟨a, ?_⟩
  rw [← hf, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ app_smul φ V (a i) _

/-- Finitely many generators of the sections of `M` over `U₁ = U₂` give generators of the
sections over `U₂` indexed by some `Fin r`. -/
lemma exists_fin_generators_of_eq {X : LocallyRingedSpace.{0}} {M : X.Modules} {I : Type}
    [Fintype I] {U₁ U₂ : Opens X} (h : U₁ = U₂) (g : I → M.presheaf.obj (op U₁))
    (hg : ∀ s, ∃ a : I → X.presheaf.obj (op U₁), s = ∑ i, a i • g i) :
    ∃ (r : ℕ) (g' : Fin r → M.presheaf.obj (op U₂)),
      ∀ s, ∃ a : Fin r → X.presheaf.obj (op U₂), s = ∑ i, a i • g' i := by
  subst h
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i ↦ g (e.symm i), fun s ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hg s
  exact ⟨fun i ↦ a (e.symm i), (e.symm.sum_comp fun i ↦ a i • g i).symm⟩

/-- **Presentations of sections of a coherent sheaf over small boxes**, without a global
epimorphism: for a module `M` of finite presentation over the structure sheaf of an open
`Ω ⊆ ℂ^σ`, every `x ∈ Ω` has an open neighbourhood `N ⊆ Ω` such that the sections of `M` over
every open box `P ⊆ N` have a presentation (`SectionPresentation`), so `M(P)` is a Fréchet
space. The generators are the images of the basis sections under an epimorphism `𝒪^I ↠ M|_W`
on an open subspace `W ∋ x` of `Ω` (a local finite presentation), which is onto on sections over
the boxes near `x` by Theorem B on small boxes. -/
theorem exists_nhds_forall_openBox_sectionPresentation_of_isFinitePresentation
    (Ω : Opens (TopCat.of (σ → ℂ)))
    (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] (x : Ω) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x.1 ∈ N ∧ N ≤ Ω ∧ ∀ a b : σ → ℂ, openBox a b ⊆ N →
      Nonempty (SectionPresentation M ⟨openBox a b, isOpen_openBox a b⟩) := by
  classical
  obtain ⟨W, hxW, P, hP⟩ := exists_finitePresentation_restrictOpen M x
  let M' := (restrictOpenFunctor W).obj M
  have hY' := ((hasLocallyFiniteRelations_modelSpace (𝕜 := ℂ) (σ := σ)).restrict Ω).restrict W
  let y' : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).restrict W.isOpenEmbedding :=
    (⟨x, hxW⟩ : W)
  have := isCoherent_unit_of_hasLocallyFiniteRelations hY'
  have : M'.IsFinitePresentation := isFinitePresentation_restrictOpen W M
  have : Finite P.generators.I := hP.isFiniteType_generators.finite
  have := Fintype.ofFinite P.generators.I
  let φ : freeModule _ P.generators.I ⟶ M' := P.generators.π
  have : Epi φ := P.generators.epi
  have := isFinitePresentation_free
    (Y := ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).restrict W.isOpenEmbedding)
    P.generators.I
  have hd : HasProjectiveDimensionLE ((stalkFunctor y').obj (kernel φ)) (Fintype.card σ) :=
    hasProjectiveDimensionLE_of_ringEquiv
      (((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).restrictStalkIso W.isOpenEmbedding
        y').commRingCatIsoToRingEquiv.symm
      (hasProjectiveDimensionLE_stalk_restrict Ω x) _
  obtain ⟨N', hxN', hN'⟩ := exists_surjective_app_of_epi hY'
    (subsingleton_H'_restrictOpens
      (subsingleton_H'_restrictOpens subsingleton_H'_structureModule_openBoxes Ω) W) φ y' hd
  have hN'W : TopCat.Sheaf.openImage N' ≤ W := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  refine ⟨TopCat.Sheaf.openImage (TopCat.Sheaf.openImage N'), ⟨x, ⟨y', hxN', rfl⟩, rfl⟩,
    openImage_le Ω _, fun a b hab ↦ ?_⟩
  obtain ⟨hbox, hboxN⟩ := openPreimage_openBox_mem_restrictOpens Ω hab
  have hBΩ : (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ))) ≤ Ω :=
    hab.trans (openImage_le Ω _)
  let V : Opens W := TopCat.Sheaf.openPreimage W (TopCat.Sheaf.openPreimage Ω
    (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ))))
  have hV : TopCat.Sheaf.openImage V = TopCat.Sheaf.openPreimage Ω
      (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ))) :=
    TopCat.Sheaf.openImage_openPreimage (hboxN.trans hN'W)
  have hVmem : V ∈ restrictOpens W (restrictOpens (Y := modelSpace ℂ (σ → ℂ)) Ω (openBoxes σ)) := by
    have : TopCat.Sheaf.openImage V ∈
        restrictOpens (Y := modelSpace ℂ (σ → ℂ)) Ω (openBoxes σ) := hV ▸ hbox
    exact this
  have hVN : V ≤ N' := fun z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := hboxN hz
    rwa [show w = z from Subtype.ext hwz] at hw
  obtain ⟨r, g, hg⟩ := exists_fin_generators_of_eq hV _
    (exists_eq_sum_smul_of_surjective_app_restrictOpen φ V (hN' V hVmem hVN))
  exact ⟨SectionPresentation.ofGenerators hBΩ g hg⟩

end AnalyticGeometry
