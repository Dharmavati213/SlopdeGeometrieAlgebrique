/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.PolynomialApproximation

/-!
# The zeros of polynomials with holomorphic coefficients

Let `U` be an open subset of `ℂᵈ`, and `g₁, …, g_r` polynomials in `y₁, …, y_N` whose coefficients are holomorphic functions on `U`. The points
`(v, y)` with `v ∈ U` and `g_l(v, y) = 0` form a local model `FiniteModel.model g`, with a projection to `U`.

* `FiniteModel.isFiniteMap_proj`: if the ideal of the `g_l` contains a monic polynomial in each variable `y_j`, then the projection is finite.
* `FiniteModel.theta`: the map from polynomials over the germs at `x₀` to the product of the local rings over `x₀`. It is zero on the `g_l`
  (`theta_map`), and it is surjective (`surjective_theta`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData

namespace SGA.SGA1.ExposeXII.FiniteModel

open LocallyRingedSpace FiniteMapSheets

variable {d N r : ℕ}

/-- The base coordinates. -/
def base (z : Fin (d + N) → ℂ) : Fin d → ℂ := fun i ↦ z (Fin.castAdd N i)

/-- The fibre coordinates. -/
def fib (z : Fin (d + N) → ℂ) : Fin N → ℂ := fun j ↦ z (Fin.natAdd d j)

lemma analyticAt_base (z : Fin (d + N) → ℂ) : AnalyticAt ℂ (base (d := d) (N := N)) z :=
  AnalyticAt.pi fun _ ↦ MvPowerSeries.analyticAt_apply _ z

lemma continuous_base : Continuous (base (d := d) (N := N)) := by
  unfold base
  fun_prop

variable (U : Opens (TopCat.of (Fin d → ℂ)))

/-- The open set of points over `U`. -/
def above : Opens (TopCat.of (Fin (d + N) → ℂ)) := ⟨base ⁻¹' U.1, U.2.preimage continuous_base⟩

variable {U}

/-- The value at a point. -/
def evalAt {n : ℕ} {V : Opens (TopCat.of (Fin n → ℂ))} (v : V) : analyticSections ℂ V →+* ℂ :=
  (Pi.evalRingHom (fun _ : V ↦ ℂ) v).comp (analyticSections ℂ V).subtype

lemma evalAt_apply {n : ℕ} {V : Opens (TopCat.of (Fin n → ℂ))} (v : V) (t : analyticSections ℂ V) : evalAt v t = t.1 v := rfl

lemma extendByZero_apply {n : ℕ} {V : Opens (TopCat.of (Fin n → ℂ))} (t : analyticSections ℂ V) {w : Fin n → ℂ} (hw : w ∈ V) :
    extendByZero t.1 w = t.1 ⟨w, hw⟩ := extendByZero_of_mem (U := V.1) t.1 hw

lemma analyticAt_extendByZero_base (t : analyticSections ℂ U) {w : Fin (d + N) → ℂ} (hw : base w ∈ U) :
    AnalyticAt ℂ (fun w ↦ extendByZero t.1 (base w)) w :=
  AnalyticAt.comp (g := extendByZero t.1) (f := base) (t.2 ⟨base w, hw⟩) (analyticAt_base w)

/-- The pullback of a function on `U`. -/
def pull : analyticSections ℂ U →+* analyticSections ℂ (above (N := N) U) where
  toFun t := ofAnalyticOnNhd (U := above (N := N) U) (fun w ↦ extendByZero t.1 (base w)) fun _ hw ↦ analyticAt_extendByZero_base t hw
  map_one' := Subtype.ext (funext fun z ↦ extendByZero_apply (1 : analyticSections ℂ U) z.2)
  map_mul' a b := Subtype.ext (funext fun z ↦ by
    have h1 := extendByZero_apply (a * b) (w := base z.1) z.2
    have h2 := extendByZero_apply a (w := base z.1) z.2
    have h3 := extendByZero_apply b (w := base z.1) z.2
    change extendByZero (a * b).1 (base z.1) = extendByZero a.1 (base z.1) * extendByZero b.1 (base z.1)
    rw [h1, h2, h3]
    rfl)
  map_zero' := Subtype.ext (funext fun z ↦ extendByZero_apply (0 : analyticSections ℂ U) z.2)
  map_add' a b := Subtype.ext (funext fun z ↦ by
    have h1 := extendByZero_apply (a + b) (w := base z.1) z.2
    have h2 := extendByZero_apply a (w := base z.1) z.2
    have h3 := extendByZero_apply b (w := base z.1) z.2
    change extendByZero (a + b).1 (base z.1) = extendByZero a.1 (base z.1) + extendByZero b.1 (base z.1)
    rw [h1, h2, h3]
    rfl)

lemma pull_apply (t : analyticSections ℂ U) (z : above (N := N) U) : (pull t).1 z = t.1 ⟨base z.1, z.2⟩ := extendByZero_apply t z.2

/-- A fibre coordinate. -/
def coordFun (j : Fin N) : analyticSections ℂ (above (N := N) U) :=
  ofAnalyticOnNhd (U := above (N := N) U) (fun w ↦ w (Fin.natAdd d j)) fun _ _ ↦ MvPowerSeries.analyticAt_apply _ _

/-- A polynomial, as a holomorphic function. -/
def polyFun : MvPolynomial (Fin N) (analyticSections ℂ U) →+* analyticSections ℂ (above (N := N) U) :=
  MvPolynomial.eval₂Hom pull coordFun

lemma evalAt_polyFun (g : MvPolynomial (Fin N) (analyticSections ℂ U)) (z : above (N := N) U) :
    evalAt z (polyFun g) = g.eval₂ (evalAt ⟨base z.1, z.2⟩) (fib z.1) := by
  have h1 := MvPolynomial.hom_eval₂ g pull (evalAt z) (coordFun (U := U) (N := N))
  refine h1.trans ?_
  congr 1
  exact RingHom.ext fun t ↦ pull_apply t z

/-- The zeros of the polynomials. -/
def model (g : Fin r → MvPolynomial (Fin N) (analyticSections ℂ U)) : LocalModelData ℂ (Fin (d + N) → ℂ) where
  U := (above (N := N) U).1
  isOpen_U := (above (N := N) U).2
  k := r
  f l := extendByZero (polyFun (g l)).1
  analyticAt_f l x hx := (polyFun (g l)).2 ⟨x, hx⟩

variable (g : Fin r → MvPolynomial (Fin N) (analyticSections ℂ U))

lemma mem_zeroSet_iff {z : Fin (d + N) → ℂ} : z ∈ (model g).zeroSet ↔ ∃ hz : base z ∈ U, ∀ l, (g l).eval₂ (evalAt ⟨base z, hz⟩) (fib z) = 0 := by
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun l ↦ ?_⟩
    have h1 := h l
    change extendByZero (polyFun (g l)).1 z = 0 at h1
    rw [extendByZero_apply (polyFun (g l)) hz] at h1
    rw [← evalAt_polyFun (g l) ⟨z, hz⟩]
    exact h1
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun l ↦ ?_⟩
    change extendByZero (polyFun (g l)).1 z = 0
    rw [extendByZero_apply (polyFun (g l)) hz]
    exact (evalAt_polyFun (g l) ⟨z, hz⟩).trans (h l)

/-- The projection to `U`. -/
def proj : AnalyticMap (model g) (openModel U.1 U.2) where
  toFun := base
  analyticAt y _ := analyticAt_base y
  mapsTo _ hy := ⟨trivial, hy.1⟩
  mem_ideal _ i := i.elim0

/-- If an element of the ideal of the equations is evaluated at a point of the model, the result is zero. -/
lemma eval₂_eq_zero_of_mem {z : Fin (d + N) → ℂ} (hz : z ∈ (model g).zeroSet) {h : MvPolynomial (Fin N) (analyticSections ℂ U)}
    (hh : h ∈ Ideal.span (Set.range g)) : h.eval₂ (evalAt ⟨base z, hz.1⟩) (fib z) = 0 := by
  have h1 : Ideal.span (Set.range g) ≤ RingHom.ker (MvPolynomial.eval₂Hom (evalAt ⟨base z, hz.1⟩) (fib z)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact ((mem_zeroSet_iff g).mp hz).choose_spec l
  exact h1 hh

open Polynomial in
/-- **The projection is finite**, if each variable satisfies a monic equation. -/
theorem isFiniteMap_proj (hω : ∀ j, ∃ ω : (analyticSections ℂ U)[X], ω.Monic ∧
    aeval (MvPolynomial.X j : MvPolynomial (Fin N) (analyticSections ℂ U)) ω ∈ Ideal.span (Set.range g)) : IsFiniteMap (proj g).toHom := by
  choose ω hωm hωg using hω
  have hroot (z : (model g).zeroSet) (j : Fin N) : ((ω j).map (evalAt ⟨base z.1, z.2.1⟩)).IsRoot (fib z.1 j) := by
    have h1 := eval₂_eq_zero_of_mem g z.2 (hωg j)
    have h2 : (aeval (MvPolynomial.X j : MvPolynomial (Fin N) (analyticSections ℂ U)) (ω j)).eval₂ (evalAt ⟨base z.1, z.2.1⟩) (fib z.1) =
        (ω j).eval₂ (evalAt ⟨base z.1, z.2.1⟩) (fib z.1 j) := by
      have h3 := hom_eval₂ (ω j) (algebraMap (analyticSections ℂ U) (MvPolynomial (Fin N) (analyticSections ℂ U)))
        (MvPolynomial.eval₂Hom (evalAt ⟨base z.1, z.2.1⟩) (fib z.1)) (MvPolynomial.X j)
      rw [← aeval_def] at h3
      refine h3.trans ?_
      congr 1
      · ext t
        exact MvPolynomial.eval₂_C _ _ t
      · exact MvPolynomial.eval₂_X _ _ j
    rw [IsRoot.def, Polynomial.eval_map, ← h2]
    exact h1
  refine ⟨isProperMap_iff_isCompact_preimage.mpr ⟨(proj g).continuous_pointMap, fun {Q} hQ ↦ ?_⟩, fun v ↦ ?_⟩
  · -- the points over a compact set are bounded and closed
    let Q' : Set (Fin d → ℂ) := Subtype.val '' Q
    have hQ' : IsCompact Q' := hQ.image continuous_subtype_val
    have hQU : Q' ⊆ U.1 := by
      rintro _ ⟨v, -, rfl⟩
      exact v.2.1.2
    have hbound (j : Fin N) : ∃ B : ℝ, ∀ z : (model g).zeroSet, base z.1 ∈ Q' → ‖fib z.1 j‖ ≤ B := by
      let b : (Fin d → ℂ) → ℝ := fun v ↦ 1 + ∑ i ∈ Finset.range (ω j).natDegree, ‖extendByZero ((ω j).coeff i).1 v‖
      have hb : ContinuousOn b Q' := by
        refine continuousOn_const.add (continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.norm fun v hv ↦ ?_)
        exact (((ω j).coeff i).2 ⟨v, hQU hv⟩).continuousAt.continuousWithinAt
      obtain ⟨B, hB⟩ := hQ'.exists_bound_of_continuousOn hb
      refine ⟨B, fun z hz ↦ ?_⟩
      have h1 := norm_le_of_isRoot_of_monic ((hωm j).map (evalAt ⟨base z.1, z.2.1⟩)) (hroot z j)
      rw [(hωm j).natDegree_map] at h1
      refine h1.trans ?_
      have h2 : 1 + ∑ i ∈ Finset.range (ω j).natDegree, ‖((ω j).map (evalAt ⟨base z.1, z.2.1⟩)).coeff i‖ = b (base z.1) := by
        refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [coeff_map, evalAt_apply]
        exact congrArg norm (extendByZero_apply ((ω j).coeff i) z.2.1).symm
      rw [h2]
      exact (le_abs_self _).trans (hB _ hz)
    choose B hB using hbound
    obtain ⟨C, hC⟩ := hQ'.isBounded.exists_norm_le
    have hemb : IsEmbedding (Subtype.val : (model g).zeroSet → Fin (d + N) → ℂ) := IsEmbedding.subtypeVal
    rw [hemb.isCompact_iff]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · -- closed
      have h1 : IsClosed (base (d := d) (N := N) ⁻¹' Q') := hQ'.isClosed.preimage continuous_base
      have h2 : ContinuousOn (fun z l ↦ extendByZero (polyFun (g l)).1 z) (base (d := d) (N := N) ⁻¹' Q') := fun z hz ↦
        (continuousAt_pi.mpr fun l ↦ ((polyFun (g l)).2 ⟨z, hQU hz⟩).continuousAt).continuousWithinAt
      have h3 := h2.preimage_isClosed_of_isClosed h1 (isClosed_singleton (x := (0 : Fin r → ℂ)))
      have h5 : Subtype.val '' ((proj g).toHom.base ⁻¹' Q) =
          base (d := d) (N := N) ⁻¹' Q' ∩ (fun z l ↦ extendByZero (polyFun (g l)).1 z) ⁻¹' {(0 : Fin r → ℂ)} := by
        refine Set.ext fun z ↦ ⟨?_, ?_⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨_, hy, rfl⟩, funext fun l ↦ y.2.2 l⟩
        · rintro ⟨⟨v, hv, hvz⟩, hz⟩
          have hzZ : z ∈ (model g).zeroSet := ⟨hQU ⟨v, hv, hvz⟩, fun l ↦ congrFun hz l⟩
          refine ⟨⟨z, hzZ⟩, ?_, rfl⟩
          change (proj g).pointMap ⟨z, hzZ⟩ ∈ Q
          have h4 : (proj g).pointMap ⟨z, hzZ⟩ = v := Subtype.ext hvz.symm
          rw [h4]
          exact hv
      have h6 := h3
      rw [← h5] at h6
      exact h6
    · -- bounded
      refine isBounded_iff_forall_norm_le.mpr ⟨max C (∑ j, |B j|), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hyQ : base y.1 ∈ Q' := ⟨_, hy, rfl⟩
      have h0 : 0 ≤ max C (∑ j, |B j|) := le_max_of_le_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · exact (norm_le_pi_norm (base y.1) i).trans ((hC _ hyQ).trans (le_max_left _ _))
      · refine (hB j y hyQ).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j ↦ |B j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)).trans (le_max_right _ _)))
  · -- finite fibres
    let S : Set (Fin N → ℂ) := Set.univ.pi fun j ↦ {t : ℂ | ((ω j).map (evalAt ⟨v.1, v.2.1.2⟩)).IsRoot t}
    have hS : S.Finite := Set.Finite.pi fun j ↦ finite_setOfPred_isRoot ((hωm j).map _).ne_zero
    refine Set.Finite.of_finite_image (f := fun z : (model g).zeroSet ↦ fib z.1) (hS.subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩ j -
      have hzv : base z.1 = v.1 := congrArg Subtype.val hz
      have h1 := hroot z j
      have h2 : (⟨base z.1, z.2.1⟩ : U) = ⟨v.1, v.2.1.2⟩ := Subtype.ext hzv
      rw [h2] at h1
      exact h1
    · intro z hz z' hz' h
      have h1 : base z.1 = base z'.1 := (congrArg Subtype.val hz).trans (congrArg Subtype.val hz').symm
      refine Subtype.ext (funext fun i ↦ ?_)
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · exact congrFun h1 i
      · exact congrFun h j

section Theta

variable (x₀ : (openModel U.1 U.2).zeroSet)

/-- A function on `U`, as a germ. -/
def germAt : analyticSections ℂ U →+* (openModel U.1 U.2).toLocallyRingedSpace.presheaf.stalk x₀ :=
  ((openModel U.1 U.2).stalkIso x₀).symm.toRingHom.comp
    ((Ideal.Quotient.mk _).comp ((analyticPresheaf ℂ (Fin d → ℂ)).germ U x₀.1 x₀.2.1.2).hom)

lemma stalkIso_germAt (t : analyticSections ℂ U) :
    (openModel U.1 U.2).stalkIso x₀ (germAt x₀ t) = (openModel U.1 U.2).classOf x₀ (extendByZero t.1) (t.2 ⟨x₀.1, x₀.2.1.2⟩) := by
  have h1 : (openModel U.1 U.2).stalkIso x₀ (germAt x₀ t) = Ideal.Quotient.mk _ ((analyticPresheaf ℂ (Fin d → ℂ)).germ U x₀.1 x₀.2.1.2 t) :=
    RingEquiv.apply_symm_apply _ _
  exact h1.trans (congrArg (Ideal.Quotient.mk _) (germ_eq_germOf U x₀.2.1.2 t))

/-- The class of a function over `U` in a local ring of the model. -/
def classAt (y : (model g).zeroSet) : analyticSections ℂ (above (N := N) U) →+* (model g).Fiber y :=
  (Ideal.Quotient.mk _).comp ((analyticPresheaf ℂ (Fin (d + N) → ℂ)).germ (above (N := N) U) y.1 y.2.1).hom

lemma classAt_apply (y : (model g).zeroSet) (t : analyticSections ℂ (above (N := N) U)) :
    classAt g y t = (model g).classOf y (extendByZero t.1) (t.2 ⟨y.1, y.2.1⟩) := by
  exact congrArg (Ideal.Quotient.mk _) (germ_eq_germOf (above (N := N) U) y.2.1 t)

/-- The polynomials over the germs at `x₀`, as functions on the fibre. -/
def theta : MvPolynomial (Fin N) ((openModel U.1 U.2).toLocallyRingedSpace.presheaf.stalk x₀) →+*
    ∀ y : (proj g).toHom.base ⁻¹' {x₀}, (model g).toLocallyRingedSpace.presheaf.stalk y.1 :=
  MvPolynomial.eval₂Hom (LocallyRingedSpace.fiberHom (proj g).toHom x₀) fun j y ↦ coordGerm y.1 (Fin.natAdd d j)

lemma stalkIso_fiberHom_germAt (y : (proj g).toHom.base ⁻¹' {x₀}) (t : analyticSections ℂ U) :
    (model g).stalkIso y.1 (LocallyRingedSpace.fiberHom (proj g).toHom x₀ (germAt x₀ t) y) = classAt g y.1 (pull t) := by
  obtain ⟨y, rfl⟩ := y
  refine (stalkIso_fiberHom (proj g) y (germAt _ t)).trans ?_
  rw [stalkIso_germAt, classAt_apply]
  refine ((proj g).fiberMap_classOf y _ _).trans ?_
  refine (model g).classOf_congr _ ?_
  filter_upwards [(above (N := N) U).2.mem_nhds y.2.1] with w hw
  exact ((extendByZero_apply (pull t) hw).trans rfl).symm

lemma theta_map (y : (proj g).toHom.base ⁻¹' {x₀}) (h : MvPolynomial (Fin N) (analyticSections ℂ U)) :
    (model g).stalkIso y.1 (theta g x₀ (h.map (germAt x₀)) y) = classAt g y.1 (polyFun h) := by
  let ev : (∀ y : (proj g).toHom.base ⁻¹' {x₀}, (model g).toLocallyRingedSpace.presheaf.stalk y.1) →+* (model g).Fiber y.1 :=
    ((model g).stalkIso y.1).toRingHom.comp
      (Pi.evalRingHom (fun z : (proj g).toHom.base ⁻¹' {x₀} ↦ ((model g).toLocallyRingedSpace.presheaf.stalk z.1 : Type)) y)
  have h1 : (ev.comp (theta g x₀)).comp (MvPolynomial.map (germAt x₀)) = (classAt g y.1).comp polyFun := by
    refine MvPolynomial.ringHom_ext (fun t ↦ ?_) fun j ↦ ?_
    · rw [RingHom.comp_apply, MvPolynomial.map_C]
      have h2 : theta g x₀ (MvPolynomial.C (germAt x₀ t)) = LocallyRingedSpace.fiberHom (proj g).toHom x₀ (germAt x₀ t) :=
        MvPolynomial.eval₂_C _ _ _
      have h3 : polyFun (MvPolynomial.C t) = pull (N := N) t := MvPolynomial.eval₂_C _ _ _
      have h4 : ((classAt g y.1).comp polyFun) (MvPolynomial.C t) = classAt g y.1 (pull t) := congrArg (classAt g y.1) h3
      rw [RingHom.comp_apply, h2, h4]
      exact stalkIso_fiberHom_germAt g x₀ y t
    · rw [RingHom.comp_apply, MvPolynomial.map_X]
      have h2 : theta g x₀ (MvPolynomial.X j) =
          fun y : (proj g).toHom.base ⁻¹' {x₀} ↦ coordGerm (D' := model g) y.1 (Fin.natAdd d j) := MvPolynomial.eval₂_X _ _ _
      have h3 : polyFun (U := U) (MvPolynomial.X j) = coordFun j := MvPolynomial.eval₂_X _ _ _
      have h4 : ((classAt g y.1).comp polyFun) (MvPolynomial.X j) = classAt g y.1 (coordFun j) := congrArg (classAt g y.1) h3
      rw [RingHom.comp_apply, h2, h4, classAt_apply]
      refine (stalkIso_coordGerm y.1 (Fin.natAdd d j)).trans ?_
      refine (model g).classOf_congr _ ?_
      filter_upwards [(above (N := N) U).2.mem_nhds y.1.2.1] with w hw
      exact ((extendByZero_apply (coordFun (U := U) j) hw).trans rfl).symm
  exact congrArg (fun φ : MvPolynomial (Fin N) (analyticSections ℂ U) →+* (model g).Fiber y.1 ↦ φ h) h1

lemma theta_equation (l : Fin r) : theta g x₀ ((g l).map (germAt x₀)) = 0 := by
  funext y
  refine ((model g).stalkIso y.1).injective ?_
  rw [theta_map, classAt_apply, Pi.zero_apply, map_zero]
  exact (model g).classOf_f y.1 l

lemma theta_eq_zero {h : MvPolynomial (Fin N) ((openModel U.1 U.2).toLocallyRingedSpace.presheaf.stalk x₀)}
    (hh : h ∈ Ideal.span (Set.range fun l ↦ (g l).map (germAt x₀))) : theta g x₀ h = 0 := by
  have h1 : Ideal.span (Set.range fun l ↦ (g l).map (germAt x₀)) ≤ RingHom.ker (theta g x₀) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact theta_equation g x₀ l
  exact h1 hh

/-- Every element of the product of the local rings over `x₀` is a polynomial in the fibre coordinates. -/
theorem surjective_theta (hfin : IsFiniteMap (proj g).toHom) : Function.Surjective (theta g x₀) := by
  have h := eq_top_of_coordinates_mem (proj g) hfin x₀ (theta g x₀).range (fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.eval₂_C _ _ _⟩) (fun i ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · refine ⟨MvPolynomial.C (coordGerm x₀ i), (MvPolynomial.eval₂_C _ _ _).trans ?_⟩
      funext y
      have h1 := congrFun (fiberHom_germ (proj g).toHom (W := ⊤) (x := x₀) trivial
        ((openModel U.1 U.2).globalSection (fun w ↦ w i) fun _ _ ↦ MvPowerSeries.analyticAt_apply i _)) y
      refine h1.trans (((model g).stalkIso y.1).injective ?_)
      rw [stalkIso_coordGerm]
      refine (stalkIso_germ (D := model g) _ y.1 _ _).trans ?_
      exact (proj g).fiberMap_classOf y.1 _ _
    · exact ⟨MvPolynomial.X j, MvPolynomial.eval₂_X _ _ _⟩)
  intro u
  have h1 : u ∈ (theta g x₀).range := by rw [h]; trivial
  exact h1

end Theta

end SGA.SGA1.ExposeXII.FiniteModel
