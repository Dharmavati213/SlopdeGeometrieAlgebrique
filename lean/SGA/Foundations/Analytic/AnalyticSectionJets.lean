/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.AnalyticSpace
import SGA.Foundations.Analytic.CoherentSectionsComplex
import SGA.Foundations.Analytic.FrechetSheafSections
import SGA.Foundations.Analytic.ModulesGeneration
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Geometry.RingedSpace.OpenImmersion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Filtration

/-!
# Jets of sections of a module of finite type on an analytic space

Let `X` be a complex analytic space with its `ℂ`-structure `s : X ⟶ Spec ℂ` and `M` an
`𝒪_X`-module. The *jets* of sections of `M` over an open `W` are the `ℂ`-linear functionals
`x ↦ μ(x_y)` on `M(W)`, where `y ∈ W`, `x_y ∈ M_y` is the germ of `x` at `y` and `μ` is a
`ℂ`-linear form on the stalk `M_y` vanishing on `𝔪_yᵐ M_y` for some `m` (`jetSet`). When `M` is
of finite presentation these functionals form a family of section functionals in the sense of
`TopCat.Sheaf.SectionFunctionals` (`jetFunctionals`): they separate sections by Krull's
intersection theorem in the noetherian local rings `𝒪_{X,y}`
(`isNoetherianRing_stalk_of_isAnalyticSpace`), applied to the finitely generated stalks `M_y`;
they are stable under restriction and local because germs commute with restriction.

The admissible (Fréchet) topologies on the sections of `M` defined by these functionals are the
chart-free Fréchet topologies used in the proof of the Cartan–Serre finiteness theorem.

References: H. Cartan, J.-P. Serre, *Un théorème de finitude concernant les variétés analytiques
compactes* (1953); Grauert–Remmert, *Coherent analytic sheaves*, Chapter V.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace AnalyticGeometry

open AlgebraicGeometry.LocallyRingedSpace.Modules

/-- The local rings of a `𝕜`-analytic space are noetherian: they are isomorphic to the local
rings `𝒪_{𝕜ⁿ,x}/(f)` of local models (`LocalModelData.stalkIso`), which are noetherian
(`LocalModelData.isNoetherianRing_fiber`). -/
theorem isNoetherianRing_stalk_of_isAnalyticSpace {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {X : LocallyRingedSpace.{0}} (hX : IsAnalyticSpace 𝕜 X) (y : X) :
    IsNoetherianRing (X.presheaf.stalk y) := by
  obtain ⟨U, hyU, n, D, ⟨e⟩⟩ := hX y
  let y' : U := ⟨y, hyU⟩
  have h₁ : IsNoetherianRing (D.presheaf.stalk (e.hom.base y')) :=
    isNoetherianRing_of_ringEquiv _ (D.stalkIso _).symm
  have := LocallyRingedSpace.IsOpenImmersion.stalk_iso e.hom y'
  have h₂ : IsNoetherianRing ((X.restrict U.isOpenEmbedding).presheaf.stalk y') :=
    isNoetherianRing_of_ringEquiv _ (asIso (e.hom.stalkMap y')).commRingCatIsoToRingEquiv
  exact isNoetherianRing_of_ringEquiv _
    (X.restrictStalkIso U.isOpenEmbedding y').commRingCatIsoToRingEquiv

variable {X : LocallyRingedSpace.{0}} (s : X ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of ℂ))

/-- The germ map `M(W) → M_y` at a point `y ∈ W`, as a `ℂ`-linear map for the complex
structures defined by `s` (`sectionsComplexModule`, `stalkComplexModule`). -/
def germComplexLinearMap (M : X.Modules) {W : Opens X} (y : X) (hy : y ∈ W) :
    letI := sectionsComplexModule s M W
    letI := stalkComplexModule s M y
    M.toAbSheaf.obj.obj (op W) →ₗ[ℂ] M.presheaf.stalk y :=
  letI := sectionsComplexModule s M W
  letI := stalkComplexModule s M y
  { toFun := fun x ↦ M.presheaf.germ W y hy x
    map_add' := map_add _
    map_smul' := germ_complex_smul s M y hy }

@[simp] lemma germComplexLinearMap_apply (M : X.Modules) {W : Opens X} (y : X) (hy : y ∈ W)
    (x : M.toAbSheaf.obj.obj (op W)) :
    germComplexLinearMap s M y hy x = M.presheaf.germ W y hy x :=
  rfl

/-- The **jets** of sections of `M` over `W`: the `ℂ`-linear functionals `x ↦ μ(x_y)` on `M(W)`,
where `y ∈ W` and `μ` is a `ℂ`-linear form on the stalk `M_y` vanishing on `𝔪_yᵐ M_y` for some
`m`. -/
def jetSet (M : X.Modules) (W : Opens X) :
    letI := sectionsComplexModule s M W
    Set (M.toAbSheaf.obj.obj (op W) →ₗ[ℂ] ℂ) :=
  letI := sectionsComplexModule s M W
  {l | ∃ (y : X) (hy : y ∈ W) (m : ℕ),
    letI := stalkComplexModule s M y
    ∃ μ : M.presheaf.stalk y →ₗ[ℂ] ℂ,
      (∀ v ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ m) •
          (⊤ : Submodule (X.presheaf.stalk y) (M.presheaf.stalk y)), μ v = 0) ∧
      ∀ x, l x = μ (M.presheaf.germ W y hy x)}

/-- The functional `x ↦ μ(x_y)` on `M(W)` defined by a point `y ∈ W` and a `ℂ`-linear form `μ`
on `M_y` vanishing on `𝔪_yᵐ M_y` is a jet. -/
lemma jet_mem_jetSet (M : X.Modules) {W : Opens X} (y : X) (hy : y ∈ W) (m : ℕ)
    (μ : letI := stalkComplexModule s M y
      M.presheaf.stalk y →ₗ[ℂ] ℂ)
    (hμ : ∀ v ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ m) •
      (⊤ : Submodule (X.presheaf.stalk y) (M.presheaf.stalk y)), μ v = 0) :
    letI := sectionsComplexModule s M W
    letI := stalkComplexModule s M y
    μ ∘ₗ germComplexLinearMap s M y hy ∈ jetSet s M W :=
  ⟨y, hy, m, μ, hμ, fun _ ↦ rfl⟩

/-- A nonzero element `v` of the stalk `M_y` outside `𝔪_yᵐ M_y` is detected by a `ℂ`-linear form
on `M_y` vanishing on `𝔪_yᵐ M_y`. -/
lemma exists_linearForm_stalk_ne_zero (M : X.Modules) (y : X) (m : ℕ) (v : M.presheaf.stalk y)
    (hv : v ∉ (IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ m) •
      (⊤ : Submodule (X.presheaf.stalk y) (M.presheaf.stalk y))) :
    letI := stalkComplexModule s M y
    ∃ μ : M.presheaf.stalk y →ₗ[ℂ] ℂ,
      (∀ v ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ m) •
          (⊤ : Submodule (X.presheaf.stalk y) (M.presheaf.stalk y)), μ v = 0) ∧ μ v ≠ 0 := by
  let := stalkComplexModule s M y
  let N : Submodule (X.presheaf.stalk y) (M.presheaf.stalk y) :=
    (IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ m) • ⊤
  let N' : Submodule ℂ (M.presheaf.stalk y) :=
    { carrier := N
      add_mem' := fun ha hb ↦ N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun c _ hv ↦ N.smul_mem (complexToStalk s y c) hv }
  have hv' : N'.mkQ v ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv
  obtain ⟨φ, hφ⟩ := not_forall.mp
    (mt (Module.forall_dual_apply_eq_zero_iff ℂ (N'.mkQ v)).mp hv')
  refine ⟨φ ∘ₗ N'.mkQ, fun w hw ↦ ?_, hφ⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N').mpr hw,
    map_zero]

/-- **Jets of sections** of a module of finite presentation `M` on a complex analytic space form a
family of section functionals (`TopCat.Sheaf.SectionFunctionals`) on the sheaf of complex vector
spaces `M`: the functionals on `M(W)` are the jets `x ↦ μ(x_y)` of `jetSet`. They separate
sections by Krull's intersection theorem `⋂ₘ 𝔪_yᵐ M_y = 0` for the finitely generated module
`M_y` over the noetherian local ring `𝒪_{X,y}`. Only the finite type of `M` is used. -/
def jetFunctionals (hX : IsAnalyticSpace ℂ X) (M : X.Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] :
    @TopCat.Sheaf.SectionFunctionals _ M.toAbSheaf (sectionsComplexModule s M) :=
  letI := sectionsComplexModule s M
  { map_smul := map_complex_smul s M
    S := jetSet s M
    eq_zero_of_forall := by
      intro W x hx
      refine TopCat.Presheaf.section_ext M.toAbSheaf W x 0 fun y hy ↦ ?_
      rw [map_zero]
      change M.presheaf.germ W y hy x = 0
      have := isNoetherianRing_stalk_of_isAnalyticSpace hX y
      have := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
      have : Module.Finite (X.presheaf.stalk y) (M.presheaf.stalk y) := module_finite_stalk M y
      have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := X.presheaf.stalk y)
        (M := M.presheaf.stalk y) (IsLocalRing.maximalIdeal _)
        (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      rw [← Submodule.mem_bot (X.presheaf.stalk y), ← hK, Submodule.mem_iInf]
      intro m
      by_contra hv
      obtain ⟨μ, hμ, hμv⟩ := exists_linearForm_stalk_ne_zero s M y m _ hv
      exact hμv (hx _ (jet_mem_jetSet s M y hy m μ hμ))
    comp_mem := by
      rintro W W' h l ⟨y, hy, m, μ, hμ, hl⟩
      refine ⟨_, jet_mem_jetSet s M y (h hy) m μ hμ, fun x ↦ ?_⟩
      rw [hl]
      exact congrArg μ (M.presheaf.germ_res_apply (homOfLE h) y hy x).symm
    exists_mem_forall := by
      rintro W l ⟨y, hy, m, μ, hμ, hl⟩
      refine ⟨y, hy, fun W' h hy' ↦ ⟨_, jet_mem_jetSet s M y hy' m μ hμ, fun x ↦ ?_⟩⟩
      rw [hl]
      exact congrArg μ (M.presheaf.germ_res_apply (homOfLE h) y hy' x).symm }

@[simp] lemma jetFunctionals_S (hX : IsAnalyticSpace ℂ X) (M : X.Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] :
    letI := sectionsComplexModule s M
    (jetFunctionals s hX M).S = jetSet s M :=
  rfl

end AnalyticGeometry
