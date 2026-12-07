/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassModel
import SGA.Foundations.Analytic.FiniteMapStalk
import SGA.Foundations.Analytic.CoherentFree
import SGA.Foundations.Analytic.ModulesGeneration
import SGA.Foundations.Analytic.Morphisms
import StacksFrontier.AlgebraicGeometry.FiniteColimits.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleTypesUnderEquivalence
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Weierstrass maps are finite, with free direct image

Let `D` be a local model in `𝕜^σ` and `ω(z, t) = tᵇ + ∑_{k < b} c_k(z) tᵏ` with `c_k` analytic on
the ambient open set of `D`, and let `π : Z(ω) → Z(D)` be the projection of the Weierstrass model
(`LocalModelData.weierstrassProjection`). For `𝕜` algebraically closed and locally compact
(e.g. `ℂ`):

* `LocalModelData.isProperMap_weierstrassProjection`: `π` is proper (the roots of `ω(z, ·)` are
  bounded locally uniformly in `z`), with finite fibres
  (`LocalModelData.finite_weierstrassProjection_fiber`): `π` is a finite map;
* `LocalModelData.isIso_weierstrassBasisHom`: the morphism `𝒪_{Z(D)}ᵇ → π_* 𝒪_{Z(ω)}` sending the
  `k`-th basis vector to `tᵏ` is an isomorphism of `𝒪_{Z(D)}`-modules: `π_* 𝒪_{Z(ω)}` is free of
  rank `b` with basis `1, t, …, t^{b-1}`; hence `LocalModelData.isFiniteMap_weierstrassProjection`
  and `LocalModelData.isFinitePresentation_weierstrassDirectImage` (Grauert's finite mapping
  theorem for Weierstrass maps, `AnalyticGeometry.FiniteMappingStatement`).

This is the Weierstrass isomorphism `π_* 𝒪_{Z(ω)} ≅ 𝒪[t]/(ω)` of [Grauert–Remmert, *Coherent
analytic sheaves*, 2.3] (finite mapping theorem for Weierstrass maps), the first step of Grauert's
finite mapping theorem and of the construction of analytic spectra of finite algebras
(SGA 1 XII.4.6). The stalks are computed by `LocalModelData.bijective_weierstrassFiberMap`; that
germs at the finitely many points over `a` determine germs at `a` of sections of `π_* 𝒪` uses only
that `π` is closed (`IsClosedMap.exists_isOpen_preimage_subset`).
-/

universe u

open MvPowerSeries Filter CategoryTheory TopologicalSpace Opposite
open scoped Polynomial Topology

noncomputable section

namespace AnalyticGeometry

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type u} [Fintype σ]

omit [CompleteSpace 𝕜] in
/-- **Cauchy's bound**: a root `t` of `tᵇ + ∑_{k < b} a_k tᵏ` has `‖t‖ ≤ max 1 (∑ ‖a_k‖)`. -/
lemma norm_le_of_monic_eval_eq_zero {b : ℕ} (a : Fin b → 𝕜) {t : 𝕜}
    (h : t ^ b + ∑ k, a k * t ^ (k : ℕ) = 0) : ‖t‖ ≤ max 1 (∑ k, ‖a k‖) := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have h1 : 1 < ‖t‖ := (le_max_left _ _).trans_lt hlt
  have hA : ∑ k, ‖a k‖ < ‖t‖ := (le_max_right _ _).trans_lt hlt
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at h
  have heq : t ^ b = -∑ k, a k * t ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
  have hle : ‖t‖ ^ b ≤ (∑ k, ‖a k‖) * ‖t‖ ^ (b - 1) := by
    rw [← norm_pow, heq, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
  have hlt' : (∑ k, ‖a k‖) * ‖t‖ ^ (b - 1) < ‖t‖ ^ b := by
    rw [show ‖t‖ ^ b = ‖t‖ * ‖t‖ ^ (b - 1) by rw [← pow_succ']; congr 1; omega]
    exact mul_lt_mul_of_pos_right hA (pow_pos (zero_lt_one.trans h1) _)
  exact (hle.trans_lt hlt').false

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype σ] in
lemma fiberPoint_baseCoordinates (x : Option σ → 𝕜) :
    fiberPoint (baseCoordinates x) (x none) = x := by
  funext o
  cases o <;> rfl

omit [CompleteSpace 𝕜] [Fintype σ] in
lemma continuous_fiberPoint : Continuous fun p : (σ → 𝕜) × 𝕜 ↦ fiberPoint p.1 p.2 :=
  continuous_pi fun o ↦ by
    cases o with
    | none => exact continuous_snd
    | some i => exact (continuous_apply i).comp continuous_fst

omit [CompleteSpace 𝕜] [Fintype σ] in
lemma weierstrassFun_fiberPoint {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜) (z : σ → 𝕜) (t : 𝕜) :
    weierstrassFun c (fiberPoint z t) = t ^ b + ∑ k, c k z * t ^ (k : ℕ) :=
  rfl

namespace LocalModelData

variable {D : LocalModelData 𝕜 (σ → 𝕜)} {b : ℕ} {c : Fin b → (σ → 𝕜) → 𝕜}
  {hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z}

/-! ### The fibres of the projection -/

/-- Every point of the Weierstrass model over `a` is `(a, t)` for a root `t` of `ω(a, ·)`. -/
lemma exists_eq_rootPoint (a : D.zeroSet) (y : (D.weierstrassModel c hc).zeroSet)
    (hy : (D.weierstrassProjection c hc).pointMap y = a) :
    ∃ t, y = rootPoint (c := c) (hc := hc) a t := by
  have hbase : baseCoordinates (y : Option σ → 𝕜) = a.1 := congrArg Subtype.val hy
  have hmem : (y : Option σ → 𝕜) none ∈
      residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a) := by
    rw [mem_residueRoots (monic_germPolynomial _ _ _), eval_map_germPolynomial, ← hbase,
      fiberPoint_baseCoordinates]
    exact (mem_weierstrassModel_zeroSet.mp y.2).2
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  change (y : Option σ → 𝕜) = fiberPoint a.1 ((y : Option σ → 𝕜) none)
  rw [← hbase, fiberPoint_baseCoordinates]

/-- The fibres of the projection of a Weierstrass model are finite. -/
theorem finite_weierstrassProjection_fiber (a : D.zeroSet) :
    ((D.weierstrassProjection c hc).pointMap ⁻¹' {a}).Finite := by
  refine (Set.finite_range (rootPoint (c := c) (hc := hc) a)).subset fun y hy ↦ ?_
  obtain ⟨t, rfl⟩ := exists_eq_rootPoint a y hy
  exact ⟨t, rfl⟩

/-- **Weierstrass maps are proper**: the projection of a Weierstrass model is a proper map. -/
theorem isProperMap_weierstrassProjection [ProperSpace 𝕜] :
    IsProperMap (D.weierstrassProjection c hc).pointMap := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(D.weierstrassProjection c hc).continuous_pointMap, fun K hK ↦ ?_⟩
  set K₀ : Set (σ → 𝕜) := Subtype.val '' K
  have hK₀ : IsCompact K₀ := hK.image continuous_subtype_val
  have hK₀U : K₀ ⊆ D.U := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2.1
  have hcont : ∀ k, ∀ z ∈ K₀, ContinuousAt (c k) z := fun k z hz ↦ (hc k z (hK₀U hz)).continuousAt
  choose C hC using fun k ↦ hK₀.exists_bound_of_continuousOn fun z hz ↦
    (hcont k z hz).continuousWithinAt
  set M : ℝ := max 1 (∑ k, C k)
  have hroot : ∀ z ∈ K₀, ∀ t : 𝕜, weierstrassFun c (fiberPoint z t) = 0 → ‖t‖ ≤ M := by
    intro z hz t ht
    refine (norm_le_of_monic_eval_eq_zero (fun k ↦ c k z) ht).trans ?_
    exact max_le_max le_rfl (Finset.sum_le_sum fun k _ ↦ hC k z hz)
  set S : Set ((σ → 𝕜) × 𝕜) := (K₀ ×ˢ Metric.closedBall 0 M) ∩
    (fun p ↦ weierstrassFun c (fiberPoint p.1 p.2)) ⁻¹' {0}
  have hS : IsCompact S := by
    have hP : IsCompact (K₀ ×ˢ Metric.closedBall (0 : 𝕜) M) :=
      hK₀.prod (isCompact_closedBall _ _)
    refine hP.of_isClosed_subset ?_ Set.inter_subset_left
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hP.isClosed isClosed_singleton
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    simp only [weierstrassFun_fiberPoint]
    refine ((continuous_snd.pow b).continuousAt).add ?_
    exact tendsto_finsetSum _ fun k _ ↦ ((hcont k p.1 hp.1).comp continuousAt_fst).mul
      (continuous_snd.pow _).continuousAt
  rw [Subtype.isCompact_iff]
  convert hS.image continuous_fiberPoint using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hz : baseCoordinates (y : Option σ → 𝕜) ∈ K₀ := ⟨_, hy, rfl⟩
    have hω := (mem_weierstrassModel_zeroSet.mp y.2).2
    rw [← fiberPoint_baseCoordinates (y : Option σ → 𝕜)] at hω
    refine ⟨(baseCoordinates (y : Option σ → 𝕜), (y : Option σ → 𝕜) none),
      ⟨⟨hz, ?_⟩, hω⟩, fiberPoint_baseCoordinates _⟩
    exact mem_closedBall_zero_iff.mpr (hroot _ hz _ hω)
  · rintro ⟨⟨z, t⟩, ⟨⟨⟨w, hwK, rfl⟩, -⟩, hω⟩, rfl⟩
    have hmem : fiberPoint w.1 t ∈ (D.weierstrassModel c hc).zeroSet :=
      mem_weierstrassModel_zeroSet.mpr ⟨w.2, hω⟩
    exact ⟨⟨_, hmem⟩, show (⟨w.1, _⟩ : D.zeroSet) ∈ K from hwK, rfl⟩

theorem isClosedMap_weierstrassProjection [ProperSpace 𝕜] :
    IsClosedMap (D.weierstrassProjection c hc).pointMap :=
  isProperMap_weierstrassProjection.isClosedMap

end LocalModelData

/-! ### The direct image of the structure sheaf -/

section Sheaf

-- as in `SGA.Foundations.Analytic.ModulesStalk`: needed for the module structure on sections
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry LocallyRingedSpace Modules

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type} [Fintype σ]

namespace LocalModelData

/-- The module structure of the sections of an `𝒪_{Z(D)}`-module over those of `𝒪_{Z(D)}`, with
the scalars written as sections of the local model (instance search does not see through the
abbreviation `LocalModelData.toLocallyRingedSpace`). -/
local instance {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)
    (M : D.toLocallyRingedSpace.Modules) (V : Opens D.toLocallyRingedSpace) :
    Module (D.toLocallyRingedSpace.presheaf.obj (op V)) (M.presheaf.obj (op V)) :=
  Modules.modulePresheafSections M V

/-- The module structure of the stalks of an `𝒪_{Z(D)}`-module (as above). -/
local instance {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)
    (M : D.toLocallyRingedSpace.Modules) (x : D.toLocallyRingedSpace) :
    Module (D.toLocallyRingedSpace.presheaf.stalk x) (M.presheaf.stalk x) :=
  Modules.moduleStalk M x

section DirectImage

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {D : LocalModelData 𝕜 E} {D' : LocalModelData 𝕜 E'}

/-- The direct image `Φ_* 𝒪_{Z(D')}` of the structure sheaf along a morphism of local models,
an `𝒪_{Z(D)}`-module. -/
abbrev AnalyticMap.directImage (Φ : AnalyticMap D' D) : D.toLocallyRingedSpace.Modules :=
  (Modules.pushforward Φ.toHom).obj (SheafOfModules.unit _)

variable {Φ : AnalyticMap D' D}

/-- The value at a point `y` of `Z(D')` of a section of `Φ_* 𝒪_{Z(D')}` over an open
`V ∋ π(y)`. -/
def directImageEval {V : Opens D.toLocallyRingedSpace}
    (s : Φ.directImage.presheaf.obj (op V))
    (y : D'.zeroSet)
    (hy : Φ.pointMap y ∈ V) : D'.Fiber y :=
  (show D'.presheaf.obj
    (op ((Opens.map Φ.toHom.base).obj V)) from s).1 ⟨y, hy⟩

lemma directImage_ext {V : Opens D.toLocallyRingedSpace}
    {s t : Φ.directImage.presheaf.obj (op V)}
    (h : ∀ y hy, directImageEval s y hy = directImageEval t y hy) : s = t := by
  change (show D'.presheaf.obj
    (op ((Opens.map Φ.toHom.base).obj V)) from s) = t
  exact Subtype.ext (funext fun y ↦ h y.1 y.2)

lemma directImageEval_add {V : Opens D.toLocallyRingedSpace}
    (s t : Φ.directImage.presheaf.obj (op V)) (y hy) :
    directImageEval (s + t) y hy = directImageEval s y hy + directImageEval t y hy :=
  rfl

lemma directImageEval_sub {V : Opens D.toLocallyRingedSpace}
    (s t : Φ.directImage.presheaf.obj (op V)) (y hy) :
    directImageEval (s - t) y hy = directImageEval s y hy - directImageEval t y hy :=
  rfl

lemma directImageEval_zero {V : Opens D.toLocallyRingedSpace} (y hy) :
    directImageEval (0 : Φ.directImage.presheaf.obj (op V)) y hy = 0 :=
  rfl

lemma directImageEval_sum {V : Opens D.toLocallyRingedSpace} {ι : Type*} (S : Finset ι)
    (s : ι → Φ.directImage.presheaf.obj (op V)) (y hy) :
    directImageEval (∑ i ∈ S, s i) y hy = ∑ i ∈ S, directImageEval (s i) y hy := by
  classical
  induction S using Finset.induction_on with
  | empty => exact directImageEval_zero y hy
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, directImageEval_add, ih]

lemma directImageEval_smul {V : Opens D.toLocallyRingedSpace}
    (a : D.toLocallyRingedSpace.ringCatSheaf.obj.obj (op V))
    (s : Φ.directImage.presheaf.obj (op V)) (y hy) :
    directImageEval (a • s) y hy =
      Φ.fiberMap y
        ((show D.presheaf.obj (op V) from a).1 ⟨_, hy⟩) * directImageEval s y hy :=
  rfl

lemma directImageEval_res {V W : Opens D.toLocallyRingedSpace} (i : W ⟶ V)
    (s : Φ.directImage.presheaf.obj (op V)) (y hy) :
    directImageEval (Φ.directImage.presheaf.map i.op s) y hy =
      directImageEval s y (leOfHom i hy) :=
  rfl

/-- A section of `Φ_* 𝒪_{Z(D')}` vanishing at a point `y` of `Z(D')` vanishes near
`y`. -/
lemma exists_nhds_directImageEval_eq_zero {V : Opens D.toLocallyRingedSpace}
    (s : Φ.directImage.presheaf.obj (op V))
    (y : D'.zeroSet) (hy : Φ.pointMap y ∈ V)
    (h : directImageEval s y hy = 0) :
    ∃ N : Set D'.zeroSet, IsOpen N ∧ y ∈ N ∧
      ∀ z (hz : Φ.pointMap z ∈ V), z ∈ N →
        directImageEval s z hz = 0 := by
  set e : D'.presheaf.obj
      (op ((Opens.map Φ.toHom.base).obj V)) := s
  have hgerm : D'.presheaf.germ _ y hy e = 0 := by
    refine D'.stalkToFiber_injective y ?_
    rw [map_zero, stalkToFiber_germ]
    exact h
  have hy' : y ∈ (Opens.map Φ.toHom.base).obj V := hy
  obtain ⟨N, hyN, iN, _, hN⟩ := TopCat.Presheaf.germ_eq _ y hy' hy' e 0
    (hgerm.trans (map_zero _).symm)
  refine ⟨N, N.2, hyN, fun z hz hzN ↦ ?_⟩
  have := congrArg (fun s ↦ s.1 ⟨z, hzN⟩) hN
  simp only [map_zero] at this
  exact this

end DirectImage

variable (D : LocalModelData 𝕜 (σ → 𝕜)) {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜)
  (hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z)

/-- The direct image `π_* 𝒪_{Z(ω)}` of the structure sheaf of the Weierstrass model, an
`𝒪_{Z(D)}`-module. -/
abbrev weierstrassDirectImage : D.toLocallyRingedSpace.Modules :=
  (D.weierstrassProjection c hc).directImage

/-- The global section `tᵏ` of `π_* 𝒪_{Z(ω)}`. -/
def weierstrassPowerSection (k : ℕ) : (D.weierstrassDirectImage c hc).sections :=
  sectionOfTop (show (D.weierstrassDirectImage c hc).presheaf.obj (op ⊤) from
    (D.weierstrassModel c hc).globalSection (fun x ↦ x none ^ k)
      fun x _ ↦ analyticAt_lastCoordinate_pow k x)

/-- The morphism `𝒪_{Z(D)}ᵇ → π_* 𝒪_{Z(ω)}` sending the `k`-th basis vector to `tᵏ`. -/
def weierstrassBasisHom :
    freeModule D.toLocallyRingedSpace (Fin b) ⟶ D.weierstrassDirectImage c hc :=
  (SheafOfModules.freeHomEquiv _).symm fun k ↦ D.weierstrassPowerSection c hc k

variable {D c hc}

lemma directImageEval_powerSection (k : ℕ) (V : Opens D.toLocallyRingedSpace) (y hy) :
    directImageEval ((D.weierstrassDirectImage c hc).sectionAt (D.weierstrassPowerSection c hc k)
      V) y hy =
      (D.weierstrassModel c hc).classOf y (fun x ↦ x none ^ k)
        (analyticAt_lastCoordinate_pow k _) :=
  rfl

/-- The value of `∑ a_k e_k ↦ ∑ a_k tᵏ` at a point of the Weierstrass model. -/
lemma directImageEval_weierstrassBasisHom (V : Opens D.toLocallyRingedSpace)
    (a : Fin b → D.toLocallyRingedSpace.presheaf.obj (op V)) (y hy) :
    directImageEval ((D.weierstrassBasisHom c hc).val.app (op V) (∑ k, a k • freeBasis k V)) y hy =
      ∑ k, (D.weierstrassProjection c hc).fiberMap y
          ((show D.presheaf.obj (op V) from a k).1 ⟨_, hy⟩) *
        (D.weierstrassModel c hc).classOf y (fun x ↦ x none ^ (k : ℕ))
          (analyticAt_lastCoordinate_pow _ _) := by
  rw [weierstrassBasisHom, freeHomEquiv_symm_app_sum_smul_freeBasis, directImageEval_sum]
  rfl

lemma weierstrassFiberMap_zero (a : D.zeroSet) :
    weierstrassFiberMap (c := c) (hc := hc) a 0 = 0 := by
  funext t
  simp [weierstrassFiberMap]

lemma mono_weierstrassBasisHom [IsAlgClosed 𝕜] : Mono (D.weierstrassBasisHom c hc) := by
  rw [mono_iff_stalkFunctor_map_mono]
  intro a₀
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (stalkMap (D.weierstrassBasisHom c hc) a₀)
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨V, ha₀, s, rfl⟩ := (freeModule D.toLocallyRingedSpace (Fin b)).presheaf.exists_germ_eq m
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeBasis V s
  rw [Modules.stalkMap_germ] at hm
  obtain ⟨W, haW, iV, _, hW⟩ := TopCat.Presheaf.germ_eq _ a₀ ha₀ ha₀ _ 0
    (hm.trans (map_zero _).symm)
  have hval : weierstrassFiberMap (c := c) (hc := hc) a₀
      (fun k ↦ (show D.presheaf.obj (op V) from a k).1 ⟨a₀, ha₀⟩) = 0 := by
    funext t
    have := congrArg (fun s ↦ directImageEval s (rootPoint (c := c) (hc := hc) a₀ t) haW) hW
    simp only [directImageEval_res, map_zero, directImageEval_zero] at this
    rw [directImageEval_weierstrassBasisHom] at this
    exact this
  have hzero := (bijective_weierstrassFiberMap a₀).1 (hval.trans (weierstrassFiberMap_zero a₀).symm)
  have hgerm (k : Fin b) : D.toLocallyRingedSpace.presheaf.germ V a₀ ha₀ (a k) = 0 := by
    refine D.stalkToFiber_injective a₀ ?_
    rw [map_zero]
    exact (D.stalkToFiber_germ V a₀ ha₀ (a k)).trans (congrFun hzero k)
  rw [germ_sum_smul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hgerm k]
  exact zero_smul _ _

lemma epi_weierstrassBasisHom [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    Epi (D.weierstrassBasisHom c hc) := by
  rw [epi_iff_stalkFunctor_map_epi]
  intro a₀
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (stalkMap (D.weierstrassBasisHom c hc) a₀)
  intro n
  obtain ⟨V, ha₀, u, rfl⟩ := (D.weierstrassDirectImage c hc).presheaf.exists_germ_eq n
  obtain ⟨r, hr⟩ := (bijective_weierstrassFiberMap (c := c) (hc := hc) a₀).2
    fun t ↦ directImageEval u (rootPoint a₀ t) ha₀
  have hlift (k : Fin b) : ∃ (V' : Opens D.toLocallyRingedSpace) (h : a₀ ∈ V')
      (g : D.toLocallyRingedSpace.presheaf.obj (op V')),
        (show D.presheaf.obj (op V') from g).1 ⟨a₀, h⟩ = r k := by
    obtain ⟨g, hg⟩ := D.stalkToFiber_surjective a₀ (r k)
    obtain ⟨V', h, g, rfl⟩ := D.presheaf.exists_germ_eq g
    exact ⟨V', h, g, (D.stalkToFiber_germ V' a₀ h g).symm.trans hg⟩
  choose Vk hVk g hg using hlift
  obtain ⟨V₁, ha₁, hV₁V, hV₁k⟩ : ∃ V₁ : Opens D.toLocallyRingedSpace, a₀ ∈ V₁ ∧ V₁ ≤ V ∧
      ∀ k, V₁ ≤ Vk k :=
    ⟨⟨SetLike.coe V ∩ ⋂ k, SetLike.coe (Vk k),
      V.2.inter (isOpen_iInter_of_finite fun k ↦ (Vk k).2)⟩,
      ⟨ha₀, Set.mem_iInter.mpr hVk⟩, fun _ hx ↦ hx.1,
      fun k _ hx ↦ Set.mem_iInter.mp hx.2 k⟩
  set a : Fin b → D.toLocallyRingedSpace.presheaf.obj (op V₁) :=
    fun k ↦ D.toLocallyRingedSpace.presheaf.map (homOfLE (hV₁k k)).op (g k)
  set w : (D.weierstrassDirectImage c hc).presheaf.obj (op V₁) :=
    (D.weierstrassBasisHom c hc).val.app (op V₁) (∑ k, a k • freeBasis k V₁)
  set u₁ := (D.weierstrassDirectImage c hc).presheaf.map (homOfLE hV₁V).op u
  have hfib (y : (D.weierstrassModel c hc).zeroSet)
      (hy : (D.weierstrassProjection c hc).pointMap y = a₀) :
      directImageEval (u₁ - w) y (hy ▸ ha₁) = 0 := by
    obtain ⟨t, rfl⟩ := exists_eq_rootPoint a₀ y hy
    rw [directImageEval_sub, sub_eq_zero, directImageEval_res, directImageEval_weierstrassBasisHom]
    have ha : (fun k ↦ (show D.presheaf.obj (op V₁) from a k).1 ⟨a₀, ha₁⟩) = r :=
      funext fun k ↦ hg k
    exact (congrFun hr t).symm.trans (congrArg (fun r ↦ weierstrassFiberMap a₀ r t) ha.symm)
  choose N hNo hyN hN using fun y (hy : (D.weierstrassProjection c hc).pointMap y = a₀) ↦
    exists_nhds_directImageEval_eq_zero (u₁ - w) y (hy ▸ ha₁) (hfib y hy)
  obtain ⟨W, hWo, ha₀W, hWsub⟩ :=
    (isClosedMap_weierstrassProjection (D := D) (c := c) (hc := hc)).exists_isOpen_preimage_subset
      (isOpen_iUnion fun y ↦ isOpen_iUnion fun hy ↦ hNo y hy)
      fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, hyN y hy⟩
  let W₁ : Opens D.toLocallyRingedSpace := ⟨W ∩ SetLike.coe V₁, hWo.inter V₁.2⟩
  have hW₁ : W₁ ≤ V₁ := fun _ hx ↦ hx.2
  have hres : (D.weierstrassDirectImage c hc).presheaf.map (homOfLE hW₁).op u₁ =
      (D.weierstrassDirectImage c hc).presheaf.map (homOfLE hW₁).op w := by
    refine directImage_ext fun z hz ↦ ?_
    obtain ⟨y, hy, hzN⟩ := Set.mem_iUnion₂.mp (hWsub hz.1)
    exact sub_eq_zero.mp (hN y hy z hz.2 hzN)
  refine ⟨(freeModule D.toLocallyRingedSpace (Fin b)).presheaf.germ V₁ a₀ ha₁
    (∑ k, a k • freeBasis k V₁), ?_⟩
  rw [Modules.stalkMap_germ, ← TopCat.Presheaf.germ_res_apply _ (homOfLE hV₁V) a₀ ha₁ u,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE hW₁) a₀ ⟨ha₀W, ha₁⟩,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE hW₁) a₀ ⟨ha₀W, ha₁⟩]
  exact congrArg _ hres.symm

/-- **The Weierstrass isomorphism** (Grauert–Remmert, *Coherent analytic sheaves*, 2.3): for `𝕜`
algebraically closed and locally compact, the morphism `𝒪_{Z(D)}ᵇ → π_* 𝒪_{Z(ω)}`,
`e_k ↦ tᵏ`, is an isomorphism; `π_* 𝒪_{Z(ω)}` is free of rank `b`. -/
theorem isIso_weierstrassBasisHom [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    IsIso (D.weierstrassBasisHom c hc) := by
  have := mono_weierstrassBasisHom (D := D) (c := c) (hc := hc)
  have := epi_weierstrassBasisHom (D := D) (c := c) (hc := hc)
  exact isIso_of_mono_of_epi _

/-- The projection of a Weierstrass model is a finite morphism of analytic spaces (proper with
finite fibres). -/
theorem isFiniteMap_weierstrassProjection [ProperSpace 𝕜] :
    IsFiniteMap (D.weierstrassProjection c hc).toHom :=
  ⟨isProperMap_weierstrassProjection, finite_weierstrassProjection_fiber⟩

/-- **Grauert's finite mapping theorem for Weierstrass maps** (for the structure sheaf): the
direct image `π_* 𝒪_{Z(ω)}` is an `𝒪_{Z(D)}`-module of finite presentation (it is free of rank
`b`, `isIso_weierstrassBasisHom`). -/
theorem isFinitePresentation_weierstrassDirectImage [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    SheafOfModules.IsFinitePresentation.{0} (D.weierstrassDirectImage c hc) := by
  have := isIso_weierstrassBasisHom (D := D) (c := c) (hc := hc)
  exact Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{0, 0, 0}
    (asIso (D.weierstrassBasisHom c hc)) inferInstance

end LocalModelData

end Sheaf

end AnalyticGeometry
