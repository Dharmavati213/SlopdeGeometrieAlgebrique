/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopInertiaSide
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopEnds
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoop
import SGA.SGA1.ExposeXII.LocalTopologyLPC
import SGA.SGA1.ExposeXII.RiemannExtension

/-!
# The orbits of a loop and the points of the normalization

For XIII.2.12 over `ℂ` (inertia groups and loops). Let `X` be a scheme locally of finite type over
`ℂ`, `V` an affine open of `X`, `U` an open with `U ∩ V = D(h)`, and `E` an étale covering of `U`.
Let `C` be the algebra of `E` over `D(h)`, and `S` the integral closure of `Γ(X, V)` in `C`. Suppose
that `S` is a Dedekind domain, finite over `Γ(X, V)`. Let `a` be a point of `V(ℂ)`, with a chart
`W ≅ D(0, r)` such that `W ∩ U(ℂ) = W ∖ {a}`, and `σ` a loop around `a`.

* `exists_point_forall_monodromy_iff`: for a point `e` of the fibre of `E(ℂ)` there is a point `y`
  of `S(ℂ)` over `a` such that `g ∈ Aut E` sends `e` into its orbit under `σ` if and only if
  `g y = y`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Topology Set
open scoped Pointwise

namespace SGA.SGA1.ExposeXIII

open ExposeXII

namespace LoopPoints

section Action

variable (G : Type*) [Group G] (A : Type*) [CommRing A] [Algebra ℂ A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A]

/-- A group acting on a `ℂ`-algebra `A` acts on the points of `A`: `(g ψ)(a) = ψ(g⁻¹ a)`. -/
abbrev pointsAction : MulAction G (Points ℂ A) where
  smul g ψ := Points.map (MulSemiringAction.toAlgHom ℂ A g⁻¹) ψ
  one_smul ψ := Points.ext fun a ↦ by
    change ψ ((1 : G)⁻¹ • a) = ψ a
    rw [inv_one, one_smul]
  mul_smul g g' ψ := Points.ext fun a ↦ by
    change ψ ((g * g')⁻¹ • a) = ψ (g'⁻¹ • g⁻¹ • a)
    rw [mul_inv_rev, mul_smul]

lemma continuousConstSMul_pointsAction :
    letI := pointsAction G A
    ContinuousConstSMul G (Points ℂ A) :=
  letI := pointsAction G A
  ⟨fun _ ↦ Points.continuous_map _⟩

/-- The kernel of the point `g ψ` is the image by `g` of the kernel of `ψ`. -/
lemma ker_smul (g : G) (ψ : Points ℂ A) :
    letI := pointsAction G A
    Points.ker (g • ψ) = g • Points.ker ψ := by
  let := pointsAction G A
  ext a
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Points.mem_ker, Points.mem_ker]
  rfl

/-- A point is fixed by `g` if and only if its kernel is. -/
lemma smul_eq_iff (g : G) (ψ : Points ℂ A) :
    letI := pointsAction G A
    g • ψ = ψ ↔ g • Points.ker ψ = Points.ker ψ := by
  let := pointsAction G A
  rw [← ker_smul]
  exact ⟨fun h ↦ congrArg _ h, fun h ↦ Points.eq_of_ker_eq h⟩

end Action

section Covering

variable {B : Type*} [CommRing B] [Algebra ℂ B] (h : B) {C : Type*} [CommRing C]
  [Algebra (Localization.Away h) C] [Algebra ℂ C] [Algebra B C]
  [IsScalarTower B (Localization.Away h) C] [IsScalarTower ℂ (Localization.Away h) C]
  [IsScalarTower ℂ B C] [Module.Finite (Localization.Away h) C]
  [Algebra.Etale (Localization.Away h) C]
  [Module.Finite B (integralClosure B C)]

/-- The points of `C` among those of the integral closure `S` of `B` in `C`. -/
abbrev closureι : Points ℂ C → Points ℂ (integralClosure B C) :=
  Points.map (IsScalarTower.toAlgHom ℂ (integralClosure B C) C)

omit [Algebra.Etale (Localization.Away h) C] [Module.Finite B (integralClosure B C)]
  [IsScalarTower ℂ (Localization.Away h) C] in
include h in
lemma isOpenEmbedding_closureι : IsOpenEmbedding (closureι (B := B) (C := C)) := by
  have := RiemannExtension.isLocalization_away_integralClosure (S := C) h
  exact Points.isOpenEmbedding_map_of_isLocalizationAway
    (algebraMap B (integralClosure B C) h)

omit [Algebra.Etale (Localization.Away h) C] [Module.Finite B (integralClosure B C)]
  [IsScalarTower ℂ (Localization.Away h) C] in
lemma range_closureι : range (closureι (B := B) (C := C)) =
    Points.proj B (integralClosure B C) ⁻¹' {φ | φ h ≠ 0} := by
  have := RiemannExtension.isLocalization_away_integralClosure (S := C) h
  exact Points.range_map_of_isLocalizationAway (algebraMap B (integralClosure B C) h)

/-- Over the points where `h` does not vanish, the points of the integral closure `S` of `B` in an
étale algebra `C` over `B[1/h]` form a covering. -/
lemma isCoveringMapOn_proj_closure :
    IsCoveringMapOn (Points.proj B (integralClosure B C)) {φ : Points ℂ B | φ h ≠ 0} := by
  have hprop : IsProperMap (Points.proj B (integralClosure B C) :
      Points ℂ (integralClosure B C) → Points ℂ B) := Points.isProperMap_proj_of_isIntegral
  refine hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun φ _ ↦ Points.finite_proj_preimage_of_finite φ) ?_
  rw [← range_closureι h (C := C)]
  rintro _ ⟨ψ, rfl⟩
  have hι := isOpenEmbedding_closureι (B := B) (C := C) h
  have hloc : IsLocalHomeomorph
      (Points.map (K := ℂ) (IsScalarTower.toAlgHom ℂ B (Localization.Away h)) ∘
        (Points.proj (Localization.Away h) C : Points ℂ C → _)) :=
    (Points.isOpenEmbedding_map_of_isLocalizationAway h).isLocalHomeomorph.comp
      Points.isLocalHomeomorph_proj_of_etale
  have hcomp : Points.proj B (integralClosure B C) ∘ closureι (B := B) (C := C) =
      Points.map (K := ℂ) (IsScalarTower.toAlgHom ℂ B (Localization.Away h)) ∘
        (Points.proj (Localization.Away h) C : Points ℂ C → _) := by
    funext χ
    refine Points.ext fun b ↦ ?_
    change χ (algebraMap B C b) = χ (algebraMap (Localization.Away h) C (algebraMap B _ b))
    rw [← IsScalarTower.algebraMap_apply]
  rw [← hcomp] at hloc
  have h₁ : IsLocalHomeomorphOn (Points.proj B (integralClosure B C) ∘ closureι (B := B) (C := C))
      univ := hloc.isLocalHomeomorphOn
  exact h₁.of_comp_right hι.isLocalHomeomorph.isLocalHomeomorphOn _ ⟨ψ, trivial, rfl⟩

end Covering

section Chart

open ExposeV PreGaloisCategory LoopInertia

attribute [local instance] SchemePoints.sectionsAlgebra

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {U V : X.Opens} (hV : IsAffineOpen V)
  (h : Γ(X, V)) (κR : Spec (.of (Localization.Away h)) ⟶ U)
  (hκR : κR ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) (Localization.Away h))) ≫
    hV.fromSpec)
  (E : FEt (U : Scheme.{0})) [Algebra ℂ (algebraOf E κR).obj]
  [IsScalarTower ℂ (Localization.Away h) (algebraOf E κR).obj]

/-- The `ℂ`-structure of the open `U` of `X`. -/
abbrev opensOver (U : X.Opens) : (U : Scheme.{0}).Over (Spec (.of ℂ)) :=
  RiemannLocal.overVia U.ι

attribute [local instance] opensOver

/-- The `ℂ`-structure of the étale covering `E` of `U`. -/
abbrev coveringOver : E.left.Over (Spec (.of ℂ)) := overOfCovering ℂ (U : Scheme.{0}) E

attribute [local instance] coveringOver

/-- The `ℂ`-structure of `Spec C`, as a scheme over `E`. -/
abbrev chartOver : (Spec (.of (algebraOf E κR).obj)).Over (Spec (.of ℂ)) :=
  RiemannLocal.overVia (chartι E κR)

include hκR in
lemma chartOver_hom : (chartOver h κR E).hom =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (algebraOf E κR).obj)) := by
  change chartι E κR ≫ E.hom ≫ U.ι ≫ X ↘ Spec (.of ℂ) = _
  have h1 := (isPullback_chartι E κR).w
  rw [reassoc_of% h1, reassoc_of% hκR, SchemePoints.fromSpec_over, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext c
  change algebraMap (Localization.Away h) (algebraOf E κR).obj
    (algebraMap Γ(X, V) (Localization.Away h) (algebraMap ℂ Γ(X, V) c)) = algebraMap ℂ _ c
  rw [← IsScalarTower.algebraMap_apply ℂ Γ(X, V) (Localization.Away h),
    ← IsScalarTower.algebraMap_apply]

/-- The map from the points of `C` to the points of `E`. -/
def chartPoint (ψ : Points ℂ (algebraOf E κR).obj) : SchemePoints ℂ E.left :=
  letI := chartOver h κR E
  haveI := RiemannLocal.isOverVia (chartι E κR)
  SchemePoints.map (chartι E κR) (SchemePoints.specPointHomeomorph' (algebraOf E κR).obj
    (chartOver h κR E) (chartOver_hom hV h κR hκR E) ψ)

lemma chartPoint_val (ψ : Points ℂ (algebraOf E κR).obj) :
    (chartPoint hV h κR hκR E ψ).1 =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartι E κR :=
  rfl

omit [X.Over (Spec (.of ℂ))] in
include hκR in
lemma isOpenImmersion_κ : IsOpenImmersion κR := by
  have : IsOpenImmersion (Spec.map
      (CommRingCat.ofHom (algebraMap Γ(X, V) (Localization.Away h)))) := inferInstance
  have : IsOpenImmersion (κR ≫ U.ι) := by
    rw [hκR]
    infer_instance
  exact IsOpenImmersion.of_comp κR U.ι

lemma isOpenEmbedding_chartPoint : IsOpenEmbedding (chartPoint hV h κR hκR E) := by
  have := isOpenImmersion_κ hV h κR hκR
  let := chartOver h κR E
  have := RiemannLocal.isOverVia (chartι E κR)
  exact (SchemePoints.isOpenEmbedding_map (chartι E κR)).comp
    (SchemePoints.specPointHomeomorph' (algebraOf E κR).obj (chartOver h κR E)
      (chartOver_hom hV h κR hκR E)).isOpenEmbedding

/-- The image of a point of `C` in `X(ℂ)`. -/
lemma map_chartPoint [Algebra Γ(X, V) (algebraOf E κR).obj]
    [IsScalarTower Γ(X, V) (Localization.Away h) (algebraOf E κR).obj]
    [IsScalarTower ℂ Γ(X, V) (algebraOf E κR).obj]
    (ψ : Points ℂ (algebraOf E κR).obj) :
    haveI := isOver_hom ℂ (U : Scheme.{0}) E
    haveI := RiemannLocal.isOverVia U.ι
    SchemePoints.map U.ι
        (SchemePoints.map (FiniteEtaleCovering.hom' E) (chartPoint hV h κR hκR E ψ)) =
      SchemePoints.chart hV (Points.proj Γ(X, V) (algebraOf E κR).obj ψ) := by
  refine SchemePoints.ext ?_
  change ((Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartι E κR) ≫ E.hom) ≫ U.ι =
    Spec.map _ ≫ hV.fromSpec
  have h1 := (isPullback_chartι E κR).w
  rw [Category.assoc, Category.assoc, reassoc_of% h1, hκR, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext b
  change ψ (algebraMap (Localization.Away h) (algebraOf E κR).obj (algebraMap Γ(X, V) _ b)) =
    ψ (algebraMap Γ(X, V) (algebraOf E κR).obj b)
  rw [← IsScalarTower.algebraMap_apply]

include hκR in
/-- The points of `E` over `D(h)` come from points of `C`. -/
lemma mem_range_chartPoint (hUV : U ⊓ V = X.basicOpen h) (y : SchemePoints ℂ E.left)
    (hy : U.ι (E.hom y.pt) ∈ V) : y ∈ range (chartPoint hV h κR hκR E) := by
  have := isOpenImmersion_κ hV h κR hκR
  -- the image of `y` in `U` lies in the image of `Spec B[1/h]`
  have hD : U.ι (E.hom y.pt) ∈ X.basicOpen h := by
    rw [← hUV]
    exact ⟨(E.hom y.pt).2, hy⟩
  have h1 : E.hom y.pt ∈ range κR := by
    rw [← hV.fromSpec_image_basicOpen] at hD
    obtain ⟨p, hp, hpy⟩ := hD
    obtain ⟨q, rfl⟩ : p ∈ range (Spec.map
        (CommRingCat.ofHom (algebraMap Γ(X, V) (Localization.Away h)))) := by
      have := PrimeSpectrum.localization_away_comap_range (Localization.Away h) h
      exact this.symm.subset hp
    refine ⟨q, U.ι.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hκR, Scheme.Hom.comp_apply]
    exact hpy
  obtain ⟨q, hq⟩ := h1
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_chartι E κR) y.pt q hq.symm
  -- lift `y` to `Spec C`
  have hrange : range y.1 ⊆ range (chartι E κR) := by
    rintro _ ⟨w, rfl⟩
    have hw : w = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [hw]
    exact ⟨z, hz⟩
  let l : Spec (.of ℂ) ⟶ Spec (.of (algebraOf E κR).obj) :=
    IsOpenImmersion.lift (chartι E κR) y.1 hrange
  have hl : l ≫ chartι E κR = y.1 := IsOpenImmersion.lift_fac _ _ _
  let := chartOver h κR E
  let t : SchemePoints ℂ (Spec (.of (algebraOf E κR).obj)) := ⟨l, by
    change l ≫ chartι E κR ≫ E.left ↘ Spec (.of ℂ) = _
    rw [reassoc_of% hl]
    exact y.2⟩
  obtain ⟨ψ, hψ⟩ := (SchemePoints.specPointHomeomorph' (algebraOf E κR).obj (chartOver h κR E)
    (chartOver_hom hV h κR hκR E)).surjective t
  refine ⟨ψ, SchemePoints.ext ?_⟩
  have hψ' := congrArg Subtype.val hψ
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) = l at hψ'
  rw [chartPoint_val, hψ', hl]

end Chart

section Loop

open ExposeV PreGaloisCategory LoopInertia

attribute [local instance] SchemePoints.sectionsAlgebra opensOver coveringOver

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  {U V : X.Opens} (E : FEt (U : Scheme.{0}))

instance isOver_aut (g : Aut E) : g.hom.left.IsOver (Spec (.of ℂ)) := ⟨by
  change g.hom.left ≫ (FiniteEtaleCovering.hom' E) ≫ (U : Scheme.{0}) ↘ Spec (.of ℂ) =
    (FiniteEtaleCovering.hom' E) ≫ (U : Scheme.{0}) ↘ Spec (.of ℂ)
  rw [← Category.assoc, FiniteEtaleCovering.w g.hom]⟩

/-- `Aut E` acts on the points of `E`. -/
abbrev coveringAction : MulAction (Aut E) (SchemePoints ℂ E.left) where
  smul g y := SchemePoints.map g.hom.left y
  one_smul _ := SchemePoints.ext (Category.comp_id _)
  mul_smul _ _ _ := SchemePoints.ext (Category.assoc _ _ _).symm

variable (hV : IsAffineOpen V)
  (h : Γ(X, V)) (κR : Spec (.of (Localization.Away h)) ⟶ U)
  (hκR : κR ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) (Localization.Away h))) ≫
    hV.fromSpec)
  [Algebra ℂ (algebraOf E κR).obj]
  [IsScalarTower ℂ (Localization.Away h) (algebraOf E κR).obj]
  [Algebra Γ(X, V) (algebraOf E κR).obj]
  [IsScalarTower Γ(X, V) (Localization.Away h) (algebraOf E κR).obj]
  [IsScalarTower ℂ Γ(X, V) (algebraOf E κR).obj]

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [Algebra Γ(X, V) (algebraOf E κR).obj]
  [IsScalarTower Γ(X, V) (Localization.Away h) (algebraOf E κR).obj]
  [IsScalarTower ℂ Γ(X, V) (algebraOf E κR).obj] in
lemma smulCommClass_complex :
    letI := algebraOfAction E κR
    SMulCommClass (Aut E) ℂ (algebraOf E κR).obj := by
  let := algebraOfAction E κR
  refine ⟨fun g b c ↦ ?_⟩
  rw [← algebraMap_smul (Localization.Away h) b c,
    ← algebraMap_smul (Localization.Away h) b (g • c)]
  exact map_smul (autHomOf E κR g) _ c

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] in
lemma smulCommClass_complex_closure :
    letI := closureAction E (B := Γ(X, V)) κR
    SMulCommClass (Aut E) ℂ (integralClosure Γ(X, V) (algebraOf E κR).obj) := by
  let := closureAction E (B := Γ(X, V)) κR
  let := algebraOfAction E κR
  have := smulCommClass_complex E h κR
  exact ⟨fun g c s ↦ Subtype.ext (smul_comm g c (s : (algebraOf E κR).obj))⟩

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [Algebra Γ(X, V) (algebraOf E κR).obj]
  [IsScalarTower Γ(X, V) (Localization.Away h) (algebraOf E κR).obj]
  [IsScalarTower ℂ Γ(X, V) (algebraOf E κR).obj] in
/-- The map from the points of `C` to the points of `E` is compatible with `Aut E`. -/
lemma chartPoint_smul (g : Aut E) (ψ : Points ℂ (algebraOf E κR).obj) :
    letI := algebraOfAction E κR
    haveI := smulCommClass_complex E h κR
    letI := pointsAction (Aut E) (algebraOf E κR).obj
    chartPoint hV h κR hκR E (g • ψ) =
      SchemePoints.map g.hom.left (chartPoint hV h κR hκR E ψ) := by
  let := algebraOfAction E κR
  have := smulCommClass_complex E h κR
  let := pointsAction (Aut E) (algebraOf E κR).obj
  refine SchemePoints.ext ?_
  change Spec.map (CommRingCat.ofHom (g • ψ).toRingHom) ≫ chartι E κR =
    (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartι E κR) ≫ g.hom.left
  have h1 := chartι_autHomOf E κR g⁻¹
  rw [inv_inv] at h1
  rw [Category.assoc, ← h1, ← Category.assoc, ← Spec.map_comp]
  rfl

include hκR in
/-- **The orbits of a loop and the points of the normalization.** Let `a ∈ V(ℂ)`, with a chart
`φ : W ≅ D(0, r)` at `a`, such that `W ∩ U(ℂ) = W ∖ {a}`. Let `σ` be a loop around `a`, and `e` a
point of `E(ℂ)` over the base point. Then there is a point `y` of the integral closure `S`, over
`a`, such that `g ∈ Aut E` sends `e` into its orbit under `σ` if and only if `g y = y`. -/
theorem exists_point_forall_monodromy_iff (hUV : U ⊓ V = X.basicOpen h)
    [IsDedekindDomain (integralClosure Γ(X, V) (algebraOf E κR).obj)]
    [Module.Finite Γ(X, V) (integralClosure Γ(X, V) (algebraOf E κR).obj)]
    (hinj : Function.Injective
      (algebraMap Γ(X, V) (integralClosure Γ(X, V) (algebraOf E κR).obj)))
    (φa : Points ℂ Γ(X, V)) (hφa : Points.ker φa ≠ ⊥) {W : Set (SchemePoints ℂ X)} (hW : IsOpen W)
    (hWV : ∀ y ∈ W, y.pt ∈ V) {r : ℝ} (φ : W ≃ₜ Metric.ball (0 : ℂ) r)
    (haW : SchemePoints.chart hV φa ∈ W) (hφ0 : (φ ⟨_, haW⟩ : ℂ) = 0)
    (hWU : haveI := RiemannLocal.isOverVia U.ι
      ∀ y ∈ W, y ∈ range (SchemePoints.map (K := ℂ) U.ι) ↔ y ≠ SchemePoints.chart hV φa)
    (x : SchemePoints ℂ U) (σ : _root_.FundamentalGroup (SchemePoints ℂ U) x)
    (hσ : haveI := RiemannLocal.isOverVia U.ι
      FundamentalGroup.IsLoopAround
        (fun y ↦ Complex.chartCoord φ (SchemePoints.map (K := ℂ) U.ι y)) 0 σ)
    (hp : haveI := isOver_hom ℂ (U : Scheme.{0}) E
      IsCoveringMap (SchemePoints.map (K := ℂ) (FiniteEtaleCovering.hom' E)))
    (e : haveI := isOver_hom ℂ (U : Scheme.{0}) E
      (SchemePoints.map (K := ℂ) (FiniteEtaleCovering.hom' E)) ⁻¹' {x}) :
    letI := closureAction E (B := Γ(X, V)) κR
    haveI := smulCommClass_complex_closure E h κR
    letI := pointsAction (Aut E) (integralClosure Γ(X, V) (algebraOf E κR).obj)
    ∃ y₀ : Points ℂ (integralClosure Γ(X, V) (algebraOf E κR).obj),
      Points.proj Γ(X, V) _ y₀ = φa ∧ ∀ g : Aut E,
        (∃ n : ℤ, (hp.monodromy (σ ^ n) e : SchemePoints ℂ E.left) =
          SchemePoints.map g.hom.left (e : SchemePoints ℂ E.left)) ↔ g • y₀ = y₀ := by
  have := isOver_hom ℂ (U : Scheme.{0}) E
  have := RiemannLocal.isOverVia U.ι
  have : IsFinite (FiniteEtaleCovering.hom' E) := E.prop.1
  have : Etale (FiniteEtaleCovering.hom' E) := E.prop.2
  let C := (algebraOf E κR).obj
  let B := Γ(X, V)
  let S := integralClosure B C
  let := algebraOfAction E κR
  have := smulCommClass_complex E h κR
  have := smulCommClass_algebraOf E (B := B) κR
  have := smulCommClass_complex_closure E h κR
  let := pointsAction (Aut E) C
  let := pointsAction (Aut E) S
  have := continuousConstSMul_pointsAction (Aut E) S
  let := coveringAction E
  have : ContinuousConstSMul (Aut E) (SchemePoints ℂ E.left) :=
    ⟨fun g ↦ SchemePoints.continuous_map g.hom.left⟩
  have : LocallyOfFiniteType (E.left ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType ((FiniteEtaleCovering.hom' E) ≫ U.ι ≫ X ↘ Spec (.of ℂ))
    infer_instance
  have : Algebra.FiniteType ℂ B := SchemePoints.finiteType_sections (K := ℂ) hV
  have : Module.Finite (Localization.Away h) C :=
    inferInstanceAs (Module.Finite (Localization.Away h) (algebraOf E κR).obj)
  have : Algebra.Etale (Localization.Away h) C :=
    inferInstanceAs (Algebra.Etale (Localization.Away h) (algebraOf E κR).obj)
  have : Algebra.FiniteType ℂ S := .trans (S := B) inferInstance inferInstance
  -- the function `h` does not vanish on `W ∖ {a}`
  have hne : SchemePoints.chart hV ⁻¹' W \ {φa} ⊆ {ψ : Points ℂ B | ψ h ≠ 0} := by
    rintro ψ ⟨hψW, hψ⟩ h0
    have h1 : SchemePoints.chart hV ψ ≠ SchemePoints.chart hV φa := fun h1 ↦
      hψ (SchemePoints.chart_injective hV h1)
    obtain ⟨z, hz⟩ := (hWU _ hψW).mpr h1
    have hzD : (SchemePoints.chart hV ψ).pt ∈ X.basicOpen h := by
      rw [← hUV]
      refine ⟨?_, SchemePoints.pt_chart hV ψ⟩
      rw [← hz]
      exact z.pt.2
    have hpt : Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint ℂ) =
        Points.toPrimeSpectrum ψ := by
      refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
      change ψ b ∈ IsLocalRing.maximalIdeal ℂ ↔ b ∈ Points.ker ψ
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Points.mem_ker]
    have h2 : Points.toPrimeSpectrum ψ ∈ PrimeSpectrum.basicOpen h := by
      rw [← hV.fromSpec_preimage_basicOpen, ← hpt]
      exact hzD
    exact Points.toPrimeSpectrum_mem_basicOpen.mp h2 h0
  have hpunct : ∀ y ∈ Points.proj B S ⁻¹' {φa}, HasConnectedPuncturedNhds y := by
    intro y hy
    refine Points.hasConnectedPuncturedNhds_of_isDedekindDomain y fun h0 ↦ hφa ?_
    rw [← (hy : Points.proj B S y = φa), Points.ker_proj, h0]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  have key := LoopTopology.exists_forall_exists_monodromy_zpow_eq_smul_iff hp
    (Points.continuous_map (IsScalarTower.toAlgHom ℂ B S))
    (Points.isProperMap_proj_of_isIntegral (𝕜 := ℂ) (A := B) (B := S)).isClosedMap
    (fun z ↦ Points.finite_proj_preimage_of_finite z)
    (SchemePoints.isOpenEmbedding_map (K := ℂ) U.ι)
    (SchemePoints.isOpenEmbedding_chart (K := ℂ) hV) hW
    (fun y hy ↦ by rw [SchemePoints.range_chart]; exact hWV y hy) φ haW hφ0 hWU
    ((isCoveringMapOn_proj_closure h (C := C)).mono hne) hpunct
    (isOpenEmbedding_chartPoint hV h κR hκR E).isEmbedding
    (isOpenEmbedding_closureι (B := B) (C := C) h).isEmbedding
    (fun π ↦ map_chartPoint hV h κR hκR E π)
    (fun y hy ↦ mem_range_chartPoint hV h κR hκR E hUV y (hWV _ hy))
    (fun y hy ↦ by rw [range_closureι h (C := C)]; exact hne hy) (G := Aut E)
    (fun g y ↦ SchemePoints.ext (by
      change (y.1 ≫ g.hom.left) ≫ (FiniteEtaleCovering.hom' E) = y.1 ≫ (FiniteEtaleCovering.hom' E)
      rw [Category.assoc, FiniteEtaleCovering.w g.hom]))
    (fun g y ↦ Points.ext fun b ↦ by
      change y (g⁻¹ • algebraMap B S b) = y (algebraMap B S b)
      rw [smul_algebraMap])
    (fun g π ↦ chartPoint_smul E hV h κR hκR g π) (fun g π ↦ rfl) hσ e
  exact key

end Loop

end LoopPoints

end SGA.SGA1.ExposeXIII
