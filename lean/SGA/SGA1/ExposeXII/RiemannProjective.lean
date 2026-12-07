/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGACoveringAlgebra
import SGA.SGA1.ExposeXII.GAGACoveringStalk
import SGA.SGA1.ExposeXII.GAGAValuesContinuous
import SGA.SGA1.ExposeXII.RiemannLocalChart
import SGA.SGA1.ExposeXII.LocalTopologySLSC
import SGA.SGA1.ExposeXII.LocalTopologyLPC
import SGA.SGA1.ExposeXII.Connected
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic

/-!
# SGA 1, Exposé XII, 5.1 and 5.2 for projective `X`

SGA proves the Riemann existence theorem XII.5.1 for `X` projective through XII.4.6: a finite
étale covering `E` of `X^an` is the analytic spectrum of the coherent `𝒪_{X^an}`-algebra
`p_* 𝒪_E`, which is algebraic by GAGA (XII.4.4). We prove it for `X` H-projective over `ℂ` (a
closed subscheme of some `ℙⁿ_ℂ`) without analytic or relative spectra, through the local models of
`SGA.SGA1.ExposeXII.RiemannLocal`:

* `𝒜 = p_* p⁻¹ 𝒪_{X^an}` (`coveringAlgebra E`) is finitely presented
  (`LocallyRingedSpace.isFinitePresentation_coveringModule`), so `𝒜 ≅ F^an` for a coherent `F`
  (`projectiveCoherentEquivalenceStatement`);
* for `U = Spec A ⊆ X` affine, the image `S_U` of `Γ(U, F) → 𝒜(φ⁻¹(U))` is a subalgebra
  (`coveringImage`; GAGA for the multiplication, `GAGACoveringAlgebra.lean`), which is finite étale
  over `A` (`LinearMap.LocalSplitting.etale`; the local splitting `𝒪_{X^an,x} ⊗_A Γ(U, F) ≅
  𝒪_{X^an,x}^{p⁻¹(x)}` of `GAGACoveringStalk.lean`);
* evaluation at the points of `E` over `U(ℂ)` is a homeomorphism `E|_U ≃ S_U(ℂ)` over `U(ℂ)`
  (`coveringImagePointsHomeomorph`): a continuous bijection over `U(ℂ)` between finite coverings;
* gluing (`RiemannLocal.mem_essImage_schemePointsFunctor`) gives XII.5.1 for `X`
  (`isEquivalence_schemePointsFunctor_of_isHProjective`), and XII.5.2 follows
  (`nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isHProjective`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology CommAlgCat

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

attribute [local instance] SchemePoints.sectionsAlgebra Scheme.Modules.IsCoherent.isQuasicoherent

/-- `LinearMap.LocalSplitting.bijective_algHom` in terms of ring maps: if `G t` is a ring map
`S → K` extending `c = res ∘ (A → B)` with `G t = res ∘ γ_t` on `S`, then `G` is a bijection onto
the ring maps `S → K` extending `c`. -/
theorem _root_.LinearMap.LocalSplitting.bijective_of_eq_residue {A R M : Type} [CommRing A]
    [CommRing R] [Algebra A R] [AddCommGroup M] [Module A M] {ι : M →ₗ[A] R} {𝔪 : Ideal A}
    (hone : (1 : R) ∈ LinearMap.range ι)
    (hmul : ∀ x y, x ∈ LinearMap.range ι → y ∈ LinearMap.range ι → x * y ∈ LinearMap.range ι)
    (D : LinearMap.LocalSplitting ι 𝔪) (hinj : Function.Injective ι) {K : Type} [Field K]
    (res : D.B →+* K) (c : A →+* K) (hc : res.comp (algebraMap A D.B) = c)
    (G : D.T → {ψ : (LinearMap.range ι).toSubalgebra hone hmul →+* K //
      ψ.comp (algebraMap A ((LinearMap.range ι).toSubalgebra hone hmul)) = c})
    (hG : ∀ t s, (G t).1 s = res (D.γ t s.1)) : Function.Bijective G := by
  let _ : Algebra A K := (res.comp (algebraMap A D.B)).toAlgebra
  have hb := LinearMap.LocalSplitting.bijective_algHom hone hmul D hinj res
  constructor
  · intro t t' h
    apply hb.1
    refine AlgHom.ext fun s ↦ ?_
    change res (D.γ t s.1) = res (D.γ t' s.1)
    rw [← hG, ← hG, h]
  · rintro ⟨ψ, hψ⟩
    let φ : (LinearMap.range ι).toSubalgebra hone hmul →ₐ[A] K :=
      { ψ with
        commutes' := fun a ↦ by
          change ψ (algebraMap A _ a) = res (algebraMap A D.B a)
          rw [← RingHom.comp_apply, hψ, ← hc]
          rfl }
    obtain ⟨t, ht⟩ := hb.2 φ
    refine ⟨t, Subtype.ext (RingHom.ext fun s ↦ ?_)⟩
    rw [hG]
    exact congrArg (fun φ' : (LinearMap.range ι).toSubalgebra hone hmul →ₐ[A] K ↦ φ' s) ht

section Points

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

lemma value_congr {W : Opens (analyticSpace X).carrier} (s : (analyticSpace X).presheaf.obj (op W))
    {x y : analyticSpace X} (h : x = y) (hx : x ∈ W) (hy : y ∈ W) :
    value s x hx = value s y hy := by
  subst h
  rfl

lemma stalkValue_stalkCast {x y : analyticSpace X} (h : x = y)
    (g : (analyticSpace X).presheaf.stalk x) :
    stalkValue y ((stalkCast h).hom g) = stalkValue x g := by
  subst h
  rfl

lemma pointsHomeomorph_chartPoint (U : X.affineOpens) (χ : Points ℂ Γ(X, U.1)) :
    pointsHomeomorph X (chartPoint U χ) = SchemePoints.chart (U.2 : IsAffineOpen U.1) χ :=
  toPoints_chartPoint U χ

lemma chartPoint_mem (U : X.affineOpens) (χ : Points ℂ Γ(X, U.1)) :
    chartPoint U χ ∈ analyticOpen U.1 :=
  toScheme_chartPoint_mem U χ

/-- XII.1.1: the value at the point `χ ∈ U(ℂ)` of `φ^♯ a` is `χ(a)`. -/
lemma value_toScheme_chartPoint_self (U : X.affineOpens) (χ : Points ℂ Γ(X, U.1))
    (a : Γ(X, U.1)) :
    value ((toScheme X).c.app (op U.1) a) (chartPoint U χ) (chartPoint_mem U χ) = χ a := by
  rw [value_toScheme_chartPoint U le_rfl a χ]
  congr 1
  exact congrArg (fun f ↦ f a) (X.presheaf.map_id (op U.1))

/-- Every maximal ideal of `Γ(X, U)`, `U` affine, is the prime of `φ(x)` for some `x ∈ φ⁻¹(U)`. -/
lemma exists_mem_analyticOpen_primeIdealOf_eq {U : X.Opens} (hU : IsAffineOpen U)
    (𝔪 : Ideal Γ(X, U)) (h𝔪 : 𝔪.IsMaximal) :
    ∃ (x : analyticSpace X) (hx : x ∈ analyticOpen U),
      (hU.primeIdealOf ⟨(toScheme X).base x, hx⟩).asIdeal = 𝔪 := by
  let q : PrimeSpectrum Γ(X, U) := ⟨𝔪, h𝔪.isPrime⟩
  have hq : IsClosed ({q} : Set (PrimeSpectrum Γ(X, U))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr h𝔪
  have := SchemePoints.jacobsonSpace (K := ℂ) (X := X)
  have hy : hU.fromSpec.base q ∈ closedPoints X := by
    have h := hU.fromSpec.isOpenEmbedding.preimage_closedPoints
    have : q ∈ hU.fromSpec.base ⁻¹' closedPoints X := by
      rw [h]
      exact hq
    exact this
  have hyU : hU.fromSpec.base q ∈ U := by
    have : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rwa [hU.range_fromSpec] at this
  rw [← range_toScheme_base] at hy
  obtain ⟨x, hx⟩ := hy
  have hxU : x ∈ analyticOpen U := by
    change (toScheme X).base x ∈ U
    rw [hx]
    exact hyU
  refine ⟨x, hxU, ?_⟩
  have : hU.primeIdealOf ⟨(toScheme X).base x, hxU⟩ = q := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf]
    exact hx
  rw [this]

end Points

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))]
  {E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X))}

section Image

variable (F : X.Modules) [F.IsCoherent] (θ : (analytification X).obj F ≅ coveringAlgebra E)

/-- XII.4.6: the image `S_U` of `Γ(U, F) → 𝒜(φ⁻¹(U))`, a `Γ(X, U)`-subalgebra of the sections of
the algebra `𝒜` of the covering over `φ⁻¹(U)`. -/
abbrev coveringImage (U : X.Opens) :
    Subalgebra Γ(X, U) (coveringSections (coveringMap E) (analyticOpen U)) :=
  (LinearMap.range (coveringSectionMap θ.hom U)).toSubalgebra
    (one_mem_range_coveringSectionMap F θ U) (mul_mem_range_coveringSectionMap F θ U)

lemma nonempty_localSplitting {U : X.Opens} (hU : IsAffineOpen U) (𝔪 : Ideal Γ(X, U))
    (h𝔪 : 𝔪.IsMaximal) : Nonempty (LinearMap.LocalSplitting (coveringSectionMap θ.hom U) 𝔪) := by
  obtain ⟨x, hx, h⟩ := exists_mem_analyticOpen_primeIdealOf_eq hU 𝔪 h𝔪
  have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  exact h ▸ ⟨coveringLocalSplitting F θ hU hx⟩

lemma injective_coveringSectionMap {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (coveringSectionMap θ.hom U) :=
  LinearMap.LocalSplitting.injective fun 𝔪 h𝔪 ↦ nonempty_localSplitting F θ hU 𝔪 h𝔪

instance (U : X.affineOpens) : Module.Finite Γ(X, U.1) Γ(F, U.1) :=
  have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : F.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  Stacks.AlgebraicGeometry.CoherentFinite.finite_sections F U.2

instance (U : X.affineOpens) : Module.Finite Γ(X, U.1) (coveringImage F θ U.1) :=
  LinearMap.LocalSplitting.finite _ _

instance (U : X.affineOpens) : Algebra.Etale Γ(X, U.1) (coveringImage F θ U.1) :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  LinearMap.LocalSplitting.etale _ _ fun 𝔪 h𝔪 ↦ nonempty_localSplitting F θ U.2 𝔪 h𝔪

/-- XII.5.1: the finite étale `Γ(X, U)`-algebra `S_U` attached to the covering `E` over an affine
open `U`. -/
abbrev coveringFiniteEtale (U : X.affineOpens) : FiniteEtale Γ(X, U.1) :=
  FiniteEtale.of Γ(X, U.1) (coveringImage F θ U.1)

end Image


section PointsOfImage

variable (F : X.Modules) [F.IsCoherent] (θ : (analytification X).obj F ≅ coveringAlgebra E)
  (U : X.affineOpens)

/-- The value at a point `e ∈ E` over `U(ℂ)` of the elements of `S_U`: `s ↦ s(e)(p(e)) ∈ ℂ`. -/
def coveringImageEval {e : E.obj.left} (he : coveringMap E e ∈ analyticOpen U.1) :
    coveringImage F θ U.1 →+* ℂ :=
  (stalkValue (coveringMap E e)).comp
    ((coveringEvalFibre (coveringMap E) he ⟨e, rfl⟩).comp (coveringImage F θ U.1).val.toRingHom)

lemma coveringImageEval_apply {e : E.obj.left} (he : coveringMap E e ∈ analyticOpen U.1)
    (s : coveringImage F θ U.1) :
    coveringImageEval F θ U he s =
      stalkValue (coveringMap E e) (coveringEvalFibre (coveringMap E) he ⟨e, rfl⟩ s.1) :=
  rfl

variable {U} in
/-- The value at `x = χ ∈ U(ℂ)` of the germ of `φ^♯ a` is `χ(a)`. -/
lemma stalkValue_germ_toScheme {x : analyticSpace X} (hx : x ∈ analyticOpen U.1)
    (χ : Points ℂ Γ(X, U.1)) (hχ : chartPoint U χ = x) (a : Γ(X, U.1)) :
    stalkValue x ((analyticSpace X).presheaf.germ (analyticOpen U.1) x hx
      ((toScheme X).c.app (op U.1) a)) = χ a := by
  rw [stalkValue_germ, value_congr _ hχ.symm hx (chartPoint_mem U χ),
    value_toScheme_chartPoint_self]

variable {U} in
lemma coveringImageEval_algebraMap {e : E.obj.left} (he : coveringMap E e ∈ analyticOpen U.1)
    (χ : Points ℂ Γ(X, U.1)) (hχ : chartPoint U χ = coveringMap E e) (a : Γ(X, U.1)) :
    coveringImageEval F θ U he (algebraMap Γ(X, U.1) (coveringImage F θ U.1) a) = χ a := by
  rw [coveringImageEval_apply]
  change stalkValue _ (coveringEvalFibre (coveringMap E) he ⟨e, rfl⟩
    (algebraMap ((analyticSpace X).presheaf.obj (op (analyticOpen U.1))) _
      ((toScheme X).c.app (op U.1) a))) = _
  rw [coveringEvalFibre_algebraMap, stalkValue_germ_toScheme he χ hχ]


variable {U} in
lemma mem_analyticOpen_of_mem_fibre (χ : Points ℂ Γ(X, U.1))
    (t : coveringMap E ⁻¹' {chartPoint U χ}) : coveringMap E t.1 ∈ analyticOpen U.1 := by
  have h : coveringMap E t.1 = chartPoint U χ := t.2
  rw [h]
  exact chartPoint_mem U χ

variable {U} in
lemma coveringImageEval_comp_algebraMap {e : E.obj.left}
    (he : coveringMap E e ∈ analyticOpen U.1) (χ : Points ℂ Γ(X, U.1))
    (hχ : chartPoint U χ = coveringMap E e) :
    (coveringImageEval F θ U he).comp (algebraMap Γ(X, U.1) (coveringImage F θ U.1)) =
      χ.toRingHom :=
  RingHom.ext fun a ↦ coveringImageEval_algebraMap F θ he χ hχ a

variable {U} in
lemma coveringMap_eq_of_mem_fibre (χ : Points ℂ Γ(X, U.1))
    (t : coveringMap E ⁻¹' {chartPoint U χ}) : coveringMap E t.1 = chartPoint U χ :=
  t.2

variable {U} in
/-- The evaluation at the points of the fibre of `E` over `χ ∈ U(ℂ)`, as ring maps `S_U → ℂ`
extending `χ`. -/
def fibreEval (χ : Points ℂ Γ(X, U.1)) (t : coveringMap E ⁻¹' {chartPoint U χ}) :
    {ψ : coveringImage F θ U.1 →+* ℂ //
      ψ.comp (algebraMap Γ(X, U.1) (coveringImage F θ U.1)) = χ.toRingHom} :=
  ⟨coveringImageEval F θ U (mem_analyticOpen_of_mem_fibre χ t),
    coveringImageEval_comp_algebraMap F θ _ χ (coveringMap_eq_of_mem_fibre χ t).symm⟩

variable {U} in
/-- The local splitting of `Γ(U, F) → 𝒜(φ⁻¹(U))` at the point `χ ∈ U(ℂ)`. -/
abbrev fibreSplitting (χ : Points ℂ Γ(X, U.1)) :
    LinearMap.LocalSplitting (coveringSectionMap θ.hom U.1)
      ((U.2 : IsAffineOpen U.1).primeIdealOf
        ⟨(toScheme X).base (chartPoint U χ), chartPoint_mem U χ⟩).asIdeal :=
  coveringLocalSplitting F θ U.2 (chartPoint_mem U χ)

variable {U} in
lemma fibreEval_apply_eq (χ : Points ℂ Γ(X, U.1))
    (t : coveringMap E ⁻¹' {chartPoint U χ}) (s : coveringImage F θ U.1) :
    (fibreEval F θ χ t).1 s = stalkValue (chartPoint U χ) ((fibreSplitting F θ χ).γ t s.1) := by
  change coveringImageEval F θ U (mem_analyticOpen_of_mem_fibre χ t) s =
    stalkValue (chartPoint U χ) (coveringGermAt E U.1 (chartPoint_mem U χ) t s.1)
  rw [coveringGermAt_apply, coveringEvalFibre_apply, GermFun.evalFibre_apply,
    stalkValue_stalkCast]
  rfl

variable {U} in
lemma stalkValue_comp_algebraMap_fibreSplitting (χ : Points ℂ Γ(X, U.1)) :
    (stalkValue (chartPoint U χ)).comp (algebraMap Γ(X, U.1) (fibreSplitting F θ χ).B) =
      χ.toRingHom :=
  RingHom.ext fun a ↦ stalkValue_germ_toScheme (chartPoint_mem U χ) χ rfl a

set_option maxHeartbeats 400000 in
-- the final check of the instance paths of `𝒪_{X^an,x}` through the local splitting is slow
/-- XII.5.1, the fibres: over `χ ∈ U(ℂ)`, the ring maps `S_U → ℂ` extending `χ` are the
evaluations at the points of `E` over `χ`, each exactly once. -/
theorem bijective_fibreEval {U : X.affineOpens} (χ : Points ℂ Γ(X, U.1)) :
    Function.Bijective (fibreEval F θ χ) := by
  have h := LinearMap.LocalSplitting.bijective_of_eq_residue
    (one_mem_range_coveringSectionMap F θ U.1)
    (mul_mem_range_coveringSectionMap F θ U.1) (fibreSplitting F θ χ)
    (injective_coveringSectionMap F θ U.2) (stalkValue (chartPoint U χ)) χ.toRingHom
    (stalkValue_comp_algebraMap_fibreSplitting F θ χ)
  refine h (fibreEval F θ χ) fun t s ↦ ?_
  have := fibreEval_apply_eq F θ χ t s
  exact this

end PointsOfImage


section Covering

/-- A function which near `y₀` is `y ↦ f(π(y))` for a section `f` of `𝒪_{X^an}` over `W` is
continuous at `y₀`. -/
lemma continuousAt_of_eventually_eq_value {Y : Type*} [TopologicalSpace Y]
    {π : Y → analyticSpace X} (hπ : Continuous π) {W : Opens (analyticSpace X).carrier}
    (f : (analyticSpace X).presheaf.obj (op W)) {y₀ : Y} (hy₀ : π y₀ ∈ W) (g : Y → ℂ)
    (hg : ∀ᶠ y in 𝓝 y₀, ∃ h : π y ∈ W, g y = value f (π y) h) : ContinuousAt g y₀ := by
  classical
  let G : Y → ℂ := fun y ↦ if h : π y ∈ W then value f (π y) h else 0
  have hopen : IsOpen (π ⁻¹' (W : Set (analyticSpace X).carrier)) := W.isOpen.preimage hπ
  have hG : ContinuousAt G y₀ := by
    have hc : Continuous fun y : π ⁻¹' (W : Set (analyticSpace X).carrier) ↦
        value f (π y.1) y.2 :=
      (continuous_value f).comp (f := fun y : π ⁻¹' (W : Set (analyticSpace X).carrier) ↦
        (⟨π y.1, y.2⟩ : W)) ((hπ.comp continuous_subtype_val).subtype_mk fun y ↦ y.2)
    have hc' : ContinuousAt (G ∘ Subtype.val) (⟨y₀, hy₀⟩ :
        π ⁻¹' (W : Set (analyticSpace X).carrier)) := by
      refine (hc.continuousAt).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      exact (dite_eq_left_iff.mpr fun h ↦ absurd y.2 h).symm
    exact (hopen.isOpenEmbedding_subtypeVal.continuousAt_iff).mp hc'
  refine hG.congr ?_
  filter_upwards [hg] with y ⟨h, hy⟩
  rw [hy]
  simp only [G, h, ↓reduceDIte]

variable (F : X.Modules) [F.IsCoherent] (θ : (analytification X).obj F ≅ coveringAlgebra E)
  (U : X.affineOpens)

variable {U} in
lemma coveringMap_mem_analyticOpen (e : (RiemannLocal.chartCovering E U).obj.left) :
    coveringMap E e.1 ∈ analyticOpen U.1 := by
  change (toScheme X).base (coveringMap E e.1) ∈ U.1
  rw [← pt_pointsHomeomorph, pointsHomeomorph_coveringMap]
  exact e.2

variable {U} in
lemma chartPoint_chartCovering_hom (e : (RiemannLocal.chartCovering E U).obj.left) :
    chartPoint U ((RiemannLocal.chartCovering E U).obj.hom e) = coveringMap E e.1 := by
  apply (pointsHomeomorph X).injective
  rw [pointsHomeomorph_chartPoint, pointsHomeomorph_coveringMap]
  exact RiemannLocal.chart_chartCovering_hom E U e

/-- XII.5.1: the point of `S_U(ℂ)` attached to a point `e` of `E` over `U(ℂ)`: evaluation at `e`. -/
def coveringImagePoint (e : (RiemannLocal.chartCovering E U).obj.left) :
    letI := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
    haveI := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
    Points ℂ (coveringFiniteEtale F θ U) :=
  letI := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  haveI := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  Points.ofRingHomOver ((RiemannLocal.chartCovering E U).obj.hom e)
    (coveringImageEval F θ U (coveringMap_mem_analyticOpen e))
    (coveringImageEval_comp_algebraMap F θ _ _ (chartPoint_chartCovering_hom e))

lemma coveringImagePoint_apply (e : (RiemannLocal.chartCovering E U).obj.left)
    (s : coveringImage F θ U.1) :
    coveringImagePoint F θ U e s = coveringImageEval F θ U (coveringMap_mem_analyticOpen e) s :=
  rfl

lemma proj_coveringImagePoint (e : (RiemannLocal.chartCovering E U).obj.left) :
    letI := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
    haveI := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
    Points.proj Γ(X, U.1) (coveringFiniteEtale F θ U) (coveringImagePoint F θ U e) =
      (RiemannLocal.chartCovering E U).obj.hom e :=
  letI := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  haveI := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  Points.proj_ofRingHomOver _ _ _

lemma continuous_coveringImagePoint : Continuous (coveringImagePoint F θ U) := by
  let _ := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  refine Points.continuous_iff.mpr fun s ↦ continuous_iff_continuousAt.mpr fun e₀ ↦ ?_
  have hπ : Continuous fun e : (RiemannLocal.chartCovering E U).obj.left ↦ coveringMap E e.1 :=
    (coveringMap E).continuous.comp continuous_subtype_val
  obtain ⟨W, f, O, hO, hf⟩ := s.1.2 ⟨e₀.1, coveringMap_mem_analyticOpen e₀⟩
  obtain ⟨hW₀, -⟩ := hf ⟨e₀.1, coveringMap_mem_analyticOpen e₀⟩ (mem_of_mem_nhds hO)
  refine continuousAt_of_eventually_eq_value hπ f hW₀ _ ?_
  have hO' : (fun e : (RiemannLocal.chartCovering E U).obj.left ↦ e.1) ⁻¹' O ∈ 𝓝 e₀ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hO
  filter_upwards [hO'] with e he
  obtain ⟨hW, hfe⟩ := hf ⟨e.1, coveringMap_mem_analyticOpen e⟩ he
  refine ⟨hW, ?_⟩
  change stalkValue (coveringMap E e.1)
    ((stalkCast (rfl : coveringMap E e.1 = coveringMap E e.1)).hom
      (s.1.1 ⟨e.1, coveringMap_mem_analyticOpen e⟩)) = _
  rw [stalkCast_rfl, hfe]
  exact stalkValue_germ (coveringMap E e.1) hW f

lemma bijective_coveringImagePoint : Function.Bijective (coveringImagePoint F θ U) := by
  let _ := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  have _ := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  constructor
  · intro e e' h
    have hχ : (RiemannLocal.chartCovering E U).obj.hom e =
        (RiemannLocal.chartCovering E U).obj.hom e' := by
      rw [← proj_coveringImagePoint F θ U e, ← proj_coveringImagePoint F θ U e', h]
    set χ := (RiemannLocal.chartCovering E U).obj.hom e
    let t : coveringMap E ⁻¹' {chartPoint U χ} :=
      ⟨e.1, (chartPoint_chartCovering_hom e).symm⟩
    let t' : coveringMap E ⁻¹' {chartPoint U χ} :=
      ⟨e'.1, by rw [hχ]; exact (chartPoint_chartCovering_hom e').symm⟩
    have htt' : t = t' := by
      refine (bijective_fibreEval F θ χ).1 (Subtype.ext (RingHom.ext fun s ↦ ?_))
      exact congrArg (fun ψ : Points ℂ (coveringFiniteEtale F θ U) ↦ ψ s) h
    have h1 : t.1 = t'.1 := congrArg Subtype.val htt'
    exact Subtype.ext h1
  · intro ψ
    set χ := Points.proj Γ(X, U.1) (coveringFiniteEtale F θ U) ψ
    obtain ⟨t, ht⟩ := (bijective_fibreEval F θ χ).2 ⟨ψ.toRingHom, RingHom.ext fun a ↦ rfl⟩
    have hmem : E.obj.hom t.1 ∈ {x : SchemePoints ℂ X | x.pt ∈ U.1} := by
      rw [← pointsHomeomorph_coveringMap, coveringMap_eq_of_mem_fibre χ t,
        pointsHomeomorph_chartPoint]
      exact SchemePoints.pt_chart _ χ
    refine ⟨⟨t.1, hmem⟩, Points.ext fun s ↦ ?_⟩
    exact congrArg (fun ψ' : coveringImage F θ U.1 →+* ℂ ↦ ψ' s) (congrArg Subtype.val ht)

/-- XII.5.1: `E|_U ≃ S_U(ℂ)` over `U(ℂ)`, by evaluation at the points of `E`. -/
def coveringImagePointsHomeomorph :
    (RiemannLocal.chartCovering E U).obj.left ≃ₜ
      ((pointsFunctor ℂ Γ(X, U.1)).obj (op (coveringFiniteEtale F θ U))).obj.left :=
  letI := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  haveI := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
  have hloc : IsLocalHomeomorph (coveringImagePoint F θ U) := by
    refine IsLocalHomeomorph.of_comp
      (g := Points.proj Γ(X, U.1) (coveringFiniteEtale F θ U)) ?_
      (((pointsFunctor ℂ Γ(X, U.1)).obj
        (op (coveringFiniteEtale F θ U))).isCoveringMap.isLocalHomeomorph)
      (continuous_coveringImagePoint F θ U)
    have : Points.proj Γ(X, U.1) (coveringFiniteEtale F θ U) ∘ coveringImagePoint F θ U =
        (RiemannLocal.chartCovering E U).obj.hom := funext (proj_coveringImagePoint F θ U)
    rw [this]
    exact (RiemannLocal.chartCovering E U).isCoveringMap.isLocalHomeomorph
  (Equiv.ofBijective _ (bijective_coveringImagePoint F θ U)).toHomeomorphOfContinuousOpen
    (continuous_coveringImagePoint F θ U) hloc.isOpenMap

/-- XII.5.1: `S_U(ℂ) ≅ E|_U` as finite coverings of `U(ℂ)`. -/
def coveringFiniteEtaleIso :
    (pointsFunctor ℂ Γ(X, U.1)).obj (op (coveringFiniteEtale F θ U)) ≅
      RiemannLocal.chartCovering E U :=
  ObjectProperty.isoMk _ (Over.isoMk (TopCat.isoOfHomeo
    (coveringImagePointsHomeomorph F θ U).symm) (by
      let _ := algebraOfFiniteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
      have _ := isScalarTower_of_finiteEtale ℂ Γ(X, U.1) (coveringFiniteEtale F θ U)
      refine TopCat.hom_ext (ContinuousMap.ext fun ψ ↦ ?_)
      obtain ⟨e, rfl⟩ := (coveringImagePointsHomeomorph F θ U).surjective ψ
      change (RiemannLocal.chartCovering E U).obj.hom
        ((coveringImagePointsHomeomorph F θ U).symm (coveringImagePointsHomeomorph F θ U e)) =
        Points.proj Γ(X, U.1) (coveringFiniteEtale F θ U) (coveringImagePoint F θ U e)
      rw [Homeomorph.symm_apply_apply, proj_coveringImagePoint]))

end Covering


section RiemannExistence

variable (E) in
/-- **XII.5.1 for projective `X`**, for one covering: every finite covering `E` of `X(ℂ)`, `X`
H-projective over `ℂ`, is `Y(ℂ)` for a finite étale `X`-scheme `Y`. Its restriction to an affine
open `U = Spec A` is `S_U(ℂ)` for the finite étale `A`-algebra `S_U = Γ(U, F)` with its
multiplication from GAGA, where `F^an ≅ p_* 𝒪_E` (`coveringFiniteEtaleIso`); these glue. -/
theorem mem_essImage_schemePointsFunctor_of_isHProjective :
    (schemePointsFunctor ℂ X).essImage E := by
  have hfp : SheafOfModules.IsFinitePresentation.{0} (coveringAlgebra E) :=
    isFinitePresentation_coveringModule _ (isCoveringMap_coveringMap E)
      (finite_coveringMap_preimage E)
  obtain ⟨F, hF, ⟨θ⟩⟩ := (projectiveCoherentEquivalenceStatement X).2.2 (coveringAlgebra E) hfp
  refine RiemannLocal.mem_essImage_schemePointsFunctor E (RiemannLocal.AffineOpenBasis.top X)
    fun U ↦ ?_
  exact ⟨op (coveringFiniteEtale F θ ⟨U.1, U.2⟩), ⟨coveringFiniteEtaleIso F θ ⟨U.1, U.2⟩⟩⟩

variable (X) in
/-- **XII.5.1 for projective `X`** (SGA 1 XII.5.1 for `X` H-projective over `ℂ`, i.e. a closed
subscheme of some `ℙⁿ_ℂ`; SGA states it for every `X` locally of finite type over `ℂ`): the
functor `Ψ : Y ↦ Y(ℂ)` from finite étale `X`-schemes to finite coverings of `X(ℂ)` is an
equivalence of categories. Full faithfulness holds for every `X`
(`schemePointsFunctorFullyFaithful`);
essential surjectivity is `mem_essImage_schemePointsFunctor_of_isHProjective`, by GAGA (XII.4.4 for
H-projective `X`, `projectiveCoherentEquivalenceStatement`) applied to the algebra
`p_* p⁻¹ 𝒪_{X^an}` of the covering, as in SGA's proof through XII.4.6. -/
theorem isEquivalence_schemePointsFunctor_of_isHProjective :
    (schemePointsFunctor ℂ X).IsEquivalence where
  essSurj := ⟨mem_essImage_schemePointsFunctor_of_isHProjective⟩

variable (X) in
/-- **XII.5.2 for projective `X`** (SGA 1 XII.5.2 for `X` H-projective over `ℂ`): for `X` connected
and `x ∈ X(ℂ)`, the étale fundamental group `π₁(X, x)` of V.7 is isomorphic, as a topological
group, to the profinite completion of the topological fundamental group `π₁(X(ℂ), x)`. As in
`SchemeFundamentalGroupComparisonStatement`, only the existence of the isomorphism is stated. From
XII.5.1 for `X` (`isEquivalence_schemePointsFunctor_of_isHProjective`), XII.2.4
(`SchemePoints.connectedComparison`) and the local path-connectedness and semilocal simple
connectedness of `X(ℂ)`. -/
theorem nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isHProjective
    (hX : ConnectedSpace X) (x : SchemePoints ℂ X) :
    Nonempty (ExposeV.etaleFundamentalGroup ℂ x.1 ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion
        (GrpCat.of (FundamentalGroup (SchemePoints ℂ X) x))) := by
  have := isEquivalence_schemePointsFunctor_of_isHProjective X
  have := SchemePoints.connectedComparison X hX
  have := locallyPathConnectedStatement X
  have := semilocallySimplyConnectedStatement X
  exact nonempty_etaleFundamentalGroup_continuousMulEquiv ℂ x

end RiemannExistence

end AnalyticGluing

end SGA.SGA1.ExposeXII
