/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalizationProof

/-!
# The normalization of the zeros of a monic polynomial: the theorem

`exists_normalization`: let `P_v` be a monic polynomial of degree `m` whose coefficients are holomorphic functions of `v ∈ V ⊆ ℂᵈ`, and let `v₀ ∈ V`.
Suppose that `P_v` is squarefree for some `v` arbitrarily close to `v₀`. Then there is a finite map `Ψ` from a normal local model to a ball around `v₀`,
a function `Θ` on the model, and a holomorphic function `δ`, not identically zero, such that at the points `v` with `δ(v) ≠ 0`: the polynomial `P_v` is
squarefree, `Θ` is a bijection from the points over `v` to the roots of `P_v`, and `Ψ` is a local isomorphism at these points.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII.FiniteModel

open FiniteMapSheets GermLift SquarefreeFamily

/-- A map that is an open immersion near a point stays so on open parts of the source and the target. -/
lemma exists_isOpenImmersion_of_square {A₂ A B₂ B : LocallyRingedSpace.{0}} {q₂ : A₂ ⟶ B₂} {q : A ⟶ B} (u : A₂ ⟶ A) (ω : B₂ ⟶ B)
    [hu : LocallyRingedSpace.IsOpenImmersion u] [hω : LocallyRingedSpace.IsOpenImmersion ω] (h : q₂ ≫ ω = u ≫ q) (y : A₂)
    (hq : ∃ (N : Opens A) (_ : u.base y ∈ N), LocallyRingedSpace.IsOpenImmersion (A.ofRestrict N.isOpenEmbedding ≫ q)) :
    ∃ (N : Opens A₂) (_ : y ∈ N), LocallyRingedSpace.IsOpenImmersion (A₂.ofRestrict N.isOpenEmbedding ≫ q₂) := by
  obtain ⟨N₁, hyN₁, hN₁⟩ := hq
  let W₁ : Opens A₂ := (Opens.map u.base).obj N₁
  refine ⟨W₁, hyN₁, ?_⟩
  let j := A₂.ofRestrict W₁.isOpenEmbedding
  let j₁ := A.ofRestrict N₁.isOpenEmbedding
  have hr : Set.range (j ≫ u).base ⊆ Set.range j₁.base := by
    rintro _ ⟨x, rfl⟩
    have h3 : Set.range j₁.base = (N₁ : Set A) := TopologicalSpace.Opens.set_range_inclusion' N₁
    rw [h3]
    exact x.2
  let l := LocallyRingedSpace.IsOpenImmersion.lift j₁ (j ≫ u) hr
  have hl : l ≫ j₁ = j ≫ u := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hlo : LocallyRingedSpace.IsOpenImmersion l := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have h4 : (j ≫ q₂) ≫ ω = l ≫ j₁ ≫ q := by
    rw [Category.assoc, h, ← Category.assoc, ← hl, Category.assoc]
  have h5 : LocallyRingedSpace.IsOpenImmersion ((j ≫ q₂) ≫ ω) := by
    rw [h4]
    have : LocallyRingedSpace.IsOpenImmersion (j₁ ≫ q) := hN₁
    infer_instance
  exact isOpenImmersion_of_comp (j ≫ q₂) ω

/-- The result of the theorem. -/
structure Normalization {d m : ℕ} (a : (Fin d → ℂ) → Fin m → ℂ) (v₀ : Fin d → ℂ) (ρ : ℝ) where
  /-- The number of coordinates of the model. -/
  n : ℕ
  /-- The model. -/
  D' : LocalModelData ℂ (Fin n → ℂ)
  /-- The map to the ball. -/
  Ψ : AnalyticMap D' (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball)
  /-- The function that separates the points of the fibres. -/
  Θ : D'.zeroSet → ℂ
  /-- The equation of the hypersurface. -/
  δ : (Fin d → ℂ) → ℂ
  finite : IsFiniteMap Ψ.toHom
  normal : IsNormalSpace D'.toLocallyRingedSpace
  continuous : Continuous Θ
  analytic : ∀ v ∈ Metric.ball v₀ ρ, AnalyticAt ℂ δ v
  ne_zero : ∃ v ∈ Metric.ball v₀ ρ, δ v ≠ 0
  separable : ∀ v ∈ Metric.ball v₀ ρ, δ v ≠ 0 → (poly (a v)).Separable
  root : ∀ y : D'.zeroSet, δ (Ψ.toFun y) ≠ 0 → (poly (a (Ψ.toFun y))).IsRoot (Θ y)
  injective : ∀ y y' : D'.zeroSet, δ (Ψ.toFun y) ≠ 0 → Ψ.toFun y = Ψ.toFun y' → Θ y = Θ y' → y = y'
  surjective : ∀ v ∈ Metric.ball v₀ ρ, δ v ≠ 0 → ∀ τ, (poly (a v)).IsRoot τ → ∃ y : D'.zeroSet, Ψ.toFun y = v ∧ Θ y = τ
  etale : ∀ y : D'.zeroSet, δ (Ψ.toFun y) ≠ 0 → ∃ (N : Opens D'.toLocallyRingedSpace) (_ : y ∈ N),
    LocallyRingedSpace.IsOpenImmersion (D'.toLocallyRingedSpace.ofRestrict N.isOpenEmbedding ≫ Ψ.toHom)

/-- The case of degree zero: the model is empty. -/
def normalizationZero {d : ℕ} (a : (Fin d → ℂ) → Fin 0 → ℂ) (v₀ : Fin d → ℂ) {ρ : ℝ} (hρ : 0 < ρ) : Normalization a v₀ ρ :=
  let D' : LocalModelData ℂ (Fin 0 → ℂ) := ⟨∅, isOpen_empty, 0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hD' (y : D'.zeroSet) : False := y.2.1
  have hempty : IsEmpty D'.zeroSet := ⟨hD'⟩
  have hp (v : Fin d → ℂ) : poly (a v) = 1 := by simp [poly]
  { n := 0
    D' := D'
    Ψ := ⟨fun _ ↦ v₀, fun y hy ↦ (hD' ⟨y, hy⟩).elim, fun y hy ↦ (hD' ⟨y, hy⟩).elim, fun y ↦ (hD' y).elim⟩
    Θ := fun y ↦ (hD' y).elim
    δ := fun _ ↦ 1
    finite := ⟨isProperMap_iff_isCompact_preimage.mpr ⟨continuous_of_const fun y ↦ (hD' y).elim, fun {Q} _ ↦ by
      have h1 : (Subsingleton D'.zeroSet) := inferInstance
      exact (Set.subsingleton_of_subsingleton (s := _)).isCompact⟩, fun x ↦ Set.toFinite (α := D'.zeroSet) _⟩
    normal := fun y ↦ (hD' y).elim
    continuous := continuous_of_const fun y ↦ (hD' y).elim
    analytic := fun _ _ ↦ analyticAt_const
    ne_zero := ⟨v₀, Metric.mem_ball_self hρ, one_ne_zero⟩
    separable := fun v _ _ ↦ by rw [hp]; exact separable_one
    root := fun y ↦ (hD' y).elim
    injective := fun y ↦ (hD' y).elim
    surjective := fun v _ _ τ hτ ↦ by
      rw [hp, IsRoot.def, eval_one] at hτ
      exact (one_ne_zero hτ).elim
    etale := fun y ↦ (hD' y).elim }

variable {d m : ℕ} {V : Set (Fin d → ℂ)} {v₀ : Fin d → ℂ} {a : (Fin d → ℂ) → Fin m → ℂ}

/-- The polynomial, over the functions on a ball. -/
def sectionPoly (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) {ρ : ℝ} (hρV : Metric.ball v₀ ρ ⊆ V) : (analyticSections ℂ (ballOpens v₀ ρ))[X] :=
  Polynomial.X ^ m + ∑ k : Fin m, C (ofAnalyticOnNhd (U := ballOpens v₀ ρ) (fun v ↦ a v k) fun v hv ↦ ha k v (hρV hv)) * Polynomial.X ^ (k : ℕ)

lemma monic_sectionPoly (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) {ρ : ℝ} (hρV : Metric.ball v₀ ρ ⊆ V) : (sectionPoly ha hρV).Monic :=
  monic_X_pow_add (degree_sum_lt _)

lemma map_sectionPoly_evalAt (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) {ρ : ℝ} (hρV : Metric.ball v₀ ρ ⊆ V) (v : ballOpens v₀ ρ) :
    (sectionPoly ha hρV).map (evalAt v) = poly (a v.1) := by
  rw [sectionPoly, poly, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  rfl

/-- The polynomial, over the germs. -/
def germPoly (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) (hv₀ : v₀ ∈ V) : (Germs v₀)[X] :=
  Polynomial.X ^ m + ∑ k : Fin m, C (germOf (fun v ↦ a v k) (ha k v₀ hv₀)) * Polynomial.X ^ (k : ℕ)

lemma map_sectionPoly_gam (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) (hv₀ : v₀ ∈ V) {ρ : ℝ} (hρ : 0 < ρ) (hρV : Metric.ball v₀ ρ ⊆ V) :
    (sectionPoly ha hρV).map (gam hρ) = germPoly ha hv₀ := by
  rw [sectionPoly, germPoly, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [gam_apply]
  refine germOf_congr _ ?_
  filter_upwards [Metric.ball_mem_nhds v₀ hρ] with v hv
  exact extendByZero_apply (V := ballOpens v₀ ρ) (ofAnalyticOnNhd (fun v ↦ a v k) fun v hv ↦ ha k v (hρV hv)) hv

lemma natDegree_germPoly (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) (hv₀ : v₀ ∈ V) : (germPoly ha hv₀).natDegree = m := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [germPoly, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_lt _), degree_X_pow]

/-- A polynomial that is squarefree at points arbitrarily close to the centre is separable over the fraction field of the germs. -/
lemma separable_germPoly (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) (hv₀ : v₀ ∈ V) (hV : IsOpen V)
    (hsep : ∃ᶠ v in 𝓝 v₀, (poly (a v)).Separable) :
    ((germPoly ha hv₀).map (algebraMap (Germs v₀) (FractionRing (Germs v₀)))).Separable := by
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  let P := sectionPoly ha hρV
  let rs := P.resultant (derivative P) m (m - 1)
  have hPm (v : ballOpens v₀ ρ) : evalAt v rs = (poly (a v.1)).resultant (derivative (poly (a v.1))) := by
    rw [natDegree_derivative, natDegree_poly, ← map_sectionPoly_evalAt ha hρV v, derivative_map, resultant_map_map]
  have hrs : gam hρ rs ≠ 0 := by
    intro h
    rw [gam_eq_zero_iff] at h
    obtain ⟨v, ⟨hvs, hv0⟩, hvB⟩ := ((hsep.and_eventually h).and_eventually (Metric.ball_mem_nhds v₀ hρ)).exists
    have h1 := hPm ⟨v, hvB⟩
    have h2 : evalAt ⟨v, hvB⟩ rs = 0 := by
      rw [evalAt_apply, ← extendByZero_apply rs hvB]
      exact hv0
    rw [h2] at h1
    have h3 : (poly (a v)).resultant (derivative (poly (a v))) ≠ 0 := by
      rw [Ne, resultant_eq_zero_iff, not_and, not_not]
      exact fun _ ↦ hvs
    exact h3 h1.symm
  have hmon : (germPoly ha hv₀).Monic := monic_X_pow_add (degree_sum_lt _)
  have h4 : ((germPoly ha hv₀).map (algebraMap (Germs v₀) (FractionRing (Germs v₀)))).resultant
      (derivative ((germPoly ha hv₀).map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))) ≠ 0 := by
    have hchar : CharZero (FractionRing (Germs v₀)) := charZero_of_injective_algebraMap (IsFractionRing.injective (Germs v₀) _)
    rw [natDegree_derivative, hmon.natDegree_map, natDegree_germPoly, derivative_map, resultant_map_map,
      ← map_sectionPoly_gam ha hv₀ hρ hρV, derivative_map, resultant_map_map]
    exact fun h ↦ hrs (IsFractionRing.injective (Germs v₀) (FractionRing (Germs v₀)) (by rw [h, map_zero]))
  rw [Ne, resultant_eq_zero_iff, not_and, not_not] at h4
  exact h4 (Or.inl (hmon.map _).ne_zero)

/-- A polynomial in one coordinate, as functions on a fibre. -/
lemma theta_map_aeval {N r : ℕ} {U : Opens (TopCat.of (Fin d → ℂ))} (g : Fin r → MvPolynomial (Fin N) (analyticSections ℂ U))
    (x : (openModel U.1 U.2).zeroSet) (j : Fin N) (f : (analyticSections ℂ U)[X]) :
    theta g x ((aeval (MvPolynomial.X j : MvPolynomial (Fin N) (analyticSections ℂ U)) f).map (germAt x)) =
      f.eval₂ ((LocallyRingedSpace.fiberHom (proj g).toHom x).comp (germAt x)) (theta g x (MvPolynomial.X j)) := by
  have h3 := hom_eval₂ f (algebraMap (analyticSections ℂ U) (MvPolynomial (Fin N) (analyticSections ℂ U)))
    ((theta g x).comp (MvPolynomial.map (germAt x))) (MvPolynomial.X j)
  rw [← aeval_def] at h3
  have h4 : ((theta g x).comp (MvPolynomial.map (germAt x))) (MvPolynomial.X j) = theta g x (MvPolynomial.X j) := by
    rw [RingHom.comp_apply, MvPolynomial.map_X]
  have h5 : ((theta g x).comp (MvPolynomial.map (germAt x))).comp (algebraMap (analyticSections ℂ U) (MvPolynomial (Fin N) (analyticSections ℂ U))) =
      (LocallyRingedSpace.fiberHom (proj g).toHom x).comp (germAt x) := by
    refine RingHom.ext fun t ↦ ?_
    change theta g x ((MvPolynomial.C t).map (germAt x)) = _
    rw [MvPolynomial.map_C]
    exact MvPolynomial.eval₂_C _ _ _
  rw [h4, h5] at h3
  exact h3

/-- If a polynomial in one coordinate is in the ideal of the equations, its value is zero at every fibre. -/
lemma eval₂_theta_eq_zero {N r : ℕ} {U : Opens (TopCat.of (Fin d → ℂ))} (g : Fin r → MvPolynomial (Fin N) (analyticSections ℂ U))
    (x : (openModel U.1 U.2).zeroSet) (j : Fin N) (f : (analyticSections ℂ U)[X])
    (hf : aeval (MvPolynomial.X j : MvPolynomial (Fin N) (analyticSections ℂ U)) f ∈ Ideal.span (Set.range g)) :
    f.eval₂ ((LocallyRingedSpace.fiberHom (proj g).toHom x).comp (germAt x)) (theta g x (MvPolynomial.X j)) = 0 := by
  rw [← theta_map_aeval]
  refine theta_eq_zero g x ?_
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (germAt x)) hf
  rw [Ideal.map_span, ← Set.range_comp] at h2
  exact h2

/-- The germ of a function, as the germ of a global section. -/
lemma germ_globalSection_eq_germAt {U : Opens (TopCat.of (Fin d → ℂ))} (x : (openModel U.1 U.2).zeroSet) (t : analyticSections ℂ U)
    (H : (Fin d → ℂ) → ℂ) (hH : ∀ v ∈ (openModel U.1 U.2).U, AnalyticAt ℂ H v) (ht : ∀ v : U, t.1 v = H v.1) :
    (openModel U.1 U.2).toLocallyRingedSpace.presheaf.germ (⊤ : Opens (openModel U.1 U.2).toLocallyRingedSpace) x trivial
      ((openModel U.1 U.2).globalSection H hH) = germAt x t := by
  refine ((openModel U.1 U.2).stalkIso x).injective ?_
  rw [stalkIso_germAt]
  refine (stalkIso_germ (D := openModel U.1 U.2) ⊤ x trivial _).trans ?_
  refine (openModel U.1 U.2).classOf_congr _ ?_
  filter_upwards [U.2.mem_nhds x.2.1.2] with v hv
  rw [extendByZero_apply t hv, ht]

/-- The polynomial, over the sections of the base. -/
def gammaPoly {U : Set (Fin d → ℂ)} {hU : IsOpen U} (haU : ∀ k, ∀ v ∈ (openModel U hU).U, AnalyticAt ℂ (fun v ↦ a v k) v) :
    ((openModel U hU).toLocallyRingedSpace.presheaf.obj (op (⊤ : Opens (openModel U hU).toLocallyRingedSpace)))[X] :=
  Polynomial.X ^ m + ∑ k : Fin m, C ((openModel U hU).globalSection (fun v ↦ a v k) (haU k) :
    (openModel U hU).toLocallyRingedSpace.presheaf.obj (op (⊤ : Opens (openModel U hU).toLocallyRingedSpace))) * Polynomial.X ^ (k : ℕ)

section GammaPoly

variable {U : Set (Fin d → ℂ)} {hU : IsOpen U} (haU : ∀ k, ∀ v ∈ (openModel U hU).U, AnalyticAt ℂ (fun v ↦ a v k) v)

lemma monic_gammaPoly : (gammaPoly haU).Monic := monic_X_pow_add (degree_sum_lt _)

lemma natDegree_gammaPoly (x : (openModel U hU).zeroSet) : (gammaPoly haU).natDegree = m := by
  have hnt : Nontrivial ((openModel U hU).toLocallyRingedSpace.presheaf.obj (op (⊤ : Opens (openModel U hU).toLocallyRingedSpace))) :=
    (value (openModel U hU) (W := ⊤) x trivial).domain_nontrivial
  refine natDegree_eq_of_degree_eq_some ?_
  rw [gammaPoly, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_lt _), degree_X_pow]

lemma map_gammaPoly_value (x : (openModel U hU).zeroSet) : (gammaPoly haU).map (value (openModel U hU) (W := ⊤) x trivial) = poly (a x.1) := by
  have h1 (k : Fin m) : value (openModel U hU) (W := ⊤) x trivial ((openModel U hU).globalSection (fun v ↦ a v k) (haU k)) = a x.1 k :=
    (openModel U hU).evalFiber_classOf _ _ _
  rw [gammaPoly, poly, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, h1]

lemma value_resultant_gammaPoly_ne_zero (x : (openModel U hU).zeroSet) (hx : (poly (a x.1)).Separable) :
    value (openModel U hU) (W := ⊤) x trivial ((gammaPoly haU).resultant (derivative (gammaPoly haU))) ≠ 0 := by
  have h1 : (poly (a x.1)).resultant (derivative (poly (a x.1))) ≠ 0 := by
    rw [Ne, resultant_eq_zero_iff, not_and, not_not]
    exact fun _ ↦ hx
  rw [← map_gammaPoly_value haU x] at h1
  have hPm := monic_gammaPoly haU
  have hd : (derivative ((gammaPoly haU).map (value (openModel U hU) (W := ⊤) x trivial))).natDegree = (gammaPoly haU).natDegree - 1 := by
    rw [natDegree_derivative, hPm.natDegree_map]
  have hd' : (derivative (gammaPoly haU)).natDegree ≤ (gammaPoly haU).natDegree - 1 := natDegree_derivative_le _
  have hd'' : (gammaPoly haU).natDegree - 1 ≤ (derivative (gammaPoly haU)).natDegree := by
    rw [← hd, derivative_map]
    exact natDegree_map_le
  rw [hd, hPm.natDegree_map, derivative_map, show (gammaPoly haU).natDegree - 1 = (derivative (gammaPoly haU)).natDegree from le_antisymm hd'' hd',
    resultant_map_map] at h1
  exact h1

end GammaPoly

lemma map_gammaPoly_germ (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v) {ρ : ℝ} (hρV : Metric.ball v₀ ρ ⊆ V)
    (haU : ∀ k, ∀ v ∈ (openModel (ballOpens v₀ ρ).1 (ballOpens v₀ ρ).2).U, AnalyticAt ℂ (fun v ↦ a v k) v)
    (x : (openModel (ballOpens v₀ ρ).1 (ballOpens v₀ ρ).2).zeroSet) :
    (gammaPoly haU).map ((openModel (ballOpens v₀ ρ).1 (ballOpens v₀ ρ).2).toLocallyRingedSpace.presheaf.germ
      (⊤ : Opens (openModel (ballOpens v₀ ρ).1 (ballOpens v₀ ρ).2).toLocallyRingedSpace) x trivial).hom = (sectionPoly ha hρV).map (germAt x) := by
  rw [gammaPoly, sectionPoly, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_pow, map_X, map_X, Polynomial.map_sum,
    Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  exact germ_globalSection_eq_germAt x _ _ (haU k) fun _ ↦ rfl

/-- A finite model over a larger ball gives a normalization over a smaller ball, if it has the required properties there. -/
theorem nonempty_normalization_of_restrict {n : ℕ} {D' : LocalModelData ℂ (Fin n → ℂ)} {ρ₀ ρ : ℝ} (hρR : Metric.ball v₀ ρ ⊆ Metric.ball v₀ ρ₀)
    (Ψ : AnalyticMap D' (openModel (Metric.ball v₀ ρ₀) Metric.isOpen_ball)) (hΨ : Continuous Ψ.toFun) (hfin : IsFiniteMap Ψ.toHom)
    (Θ : (Fin n → ℂ) → ℂ) (hΘ : Continuous Θ) (δ : (Fin d → ℂ) → ℂ)
    (hnormal : ∀ y : D'.zeroSet, Ψ.toFun y ∈ Metric.ball v₀ ρ → IsDomain (D'.toLocallyRingedSpace.presheaf.stalk y) ∧
      IsIntegrallyClosed (D'.toLocallyRingedSpace.presheaf.stalk y))
    (hδ : ∀ v ∈ Metric.ball v₀ ρ, AnalyticAt ℂ δ v) (hne : ∃ v ∈ Metric.ball v₀ ρ, δ v ≠ 0)
    (hs : ∀ v ∈ Metric.ball v₀ ρ, δ v ≠ 0 → (poly (a v)).Separable)
    (hroot : ∀ y : D'.zeroSet, Ψ.toFun y ∈ Metric.ball v₀ ρ → δ (Ψ.toFun y) ≠ 0 → (poly (a (Ψ.toFun y))).IsRoot (Θ y))
    (hinj : ∀ y y' : D'.zeroSet, Ψ.toFun y ∈ Metric.ball v₀ ρ → δ (Ψ.toFun y) ≠ 0 → Ψ.toFun y = Ψ.toFun y' → Θ y = Θ y' → y = y')
    (hsurj : ∀ v ∈ Metric.ball v₀ ρ, δ v ≠ 0 → ∀ τ, (poly (a v)).IsRoot τ → ∃ y : D'.zeroSet, Ψ.toFun y = v ∧ Θ y = τ)
    (het : ∀ y : D'.zeroSet, Ψ.toFun y ∈ Metric.ball v₀ ρ → δ (Ψ.toFun y) ≠ 0 → ∃ (N : Opens D'.toLocallyRingedSpace) (_ : y ∈ N),
      LocallyRingedSpace.IsOpenImmersion (D'.toLocallyRingedSpace.ofRestrict N.isOpenEmbedding ≫ Ψ.toHom)) : Nonempty (Normalization a v₀ ρ) := by
  let B : Set (Fin n → ℂ) := Ψ.toFun ⁻¹' Metric.ball v₀ ρ
  have hB : IsOpen B := Metric.isOpen_ball.preimage hΨ
  let D'₂ := D'.restrictU B hB
  let u := inclusionMap D' B hB
  let Ψ₂ : AnalyticMap D'₂ (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball) :=
    ⟨Ψ.toFun, fun y hy ↦ Ψ.analyticAt y (zeroSet_restrictU_subset hy), fun y hy ↦ ⟨trivial, (mem_zeroSet_restrictU.mp hy).2⟩, fun _ i ↦ i.elim0⟩
  have hu : LocallyRingedSpace.IsOpenImmersion u.toHom := isOpenImmersion_inclusion D' B hB
  let ω : AnalyticMap (openModel (Metric.ball v₀ ρ) Metric.isOpen_ball) (openModel (Metric.ball v₀ ρ₀) Metric.isOpen_ball) :=
    inclusionLE (AffineSpace.model d) _ _ hρR
  have hω : LocallyRingedSpace.IsOpenImmersion ω.toHom := isOpenImmersion_inclusionLE (AffineSpace.model d) _ _ hρR
  have hsq : Ψ₂.toHom ≫ ω.toHom = u.toHom ≫ Ψ.toHom := (AnalyticMap.toHom_comp ω Ψ₂).symm.trans (AnalyticMap.toHom_comp Ψ u)
  have hfin₂ : IsFiniteMap Ψ₂.toHom := by
    refine isFiniteMap_of_cartesian hfin ω.toHom u.toHom Ψ₂.toHom hsq (Set.ext fun y ↦ ⟨?_, ?_⟩)
    · rintro ⟨z, rfl⟩
      exact ⟨Ψ₂.toHom.base z, rfl⟩
    · rintro ⟨x, hx⟩
      have h1 : Ψ.toFun y.1 = x.1 := (congrArg Subtype.val hx).symm
      have h2 : y.1 ∈ B := by
        change Ψ.toFun y.1 ∈ Metric.ball v₀ ρ
        rw [h1]
        exact x.2.1.2
      exact ⟨⟨y.1, mem_zeroSet_restrictU.mpr ⟨y.2, h2⟩⟩, rfl⟩
  have hbaseB (y : D'₂.zeroSet) : Ψ.toFun y.1 ∈ Metric.ball v₀ ρ := (mem_zeroSet_restrictU.mp y.2).2
  refine ⟨⟨n, D'₂, Ψ₂, fun y ↦ Θ y.1, δ, hfin₂, fun y ↦ ?_, hΘ.comp continuous_subtype_val, hδ, hne, hs, fun y hy ↦ hroot (u.pointMap y) (hbaseB y) hy,
    fun y y' hy hyy hΘ' ↦ ?_, fun v hv hδv τ hτ ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨h2, h3⟩ := hnormal (u.pointMap y) (hbaseB y)
    have h4 : IsDomain (D'.Fiber (u.pointMap y)) := (D'.stalkIso (u.pointMap y)).symm.toMulEquiv.isDomain _
    have h5 : IsIntegrallyClosed (D'.Fiber (u.pointMap y)) := IsIntegrallyClosed.of_equiv (D'.stalkIso (u.pointMap y))
    have h6 : IsDomain (D'₂.Fiber y) := h4
    have h7 : IsIntegrallyClosed (D'₂.Fiber y) := h5
    exact ⟨(D'₂.stalkIso y).toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv (D'₂.stalkIso y).symm⟩
  · have h1 := hinj (u.pointMap y) (u.pointMap y') (hbaseB y) hy hyy hΘ'
    exact Subtype.ext (congrArg (fun z : D'.zeroSet ↦ z.1) h1)
  · obtain ⟨z, hz, hzτ⟩ := hsurj v hv hδv τ hτ
    refine ⟨⟨z.1, mem_zeroSet_restrictU.mpr ⟨z.2, ?_⟩⟩, hz, hzτ⟩
    change Ψ.toFun z.1 ∈ Metric.ball v₀ ρ
    rw [hz]
    exact hv
  · have h1 := het (u.pointMap y) (hbaseB y) hy
    exact exists_isOpenImmersion_of_square (q := Ψ.toHom) u.toHom ω.toHom hsq y h1

/-- **The normalization of the zeros of a monic polynomial**, near a point of the base. -/
theorem exists_normalization (hV : IsOpen V) (hv₀ : v₀ ∈ V) (ha : ∀ k, ∀ v ∈ V, AnalyticAt ℂ (fun v ↦ a v k) v)
    (hsep : ∃ᶠ v in 𝓝 v₀, (poly (a v)).Separable) : ∃ (ρ : ℝ) (_ : 0 < ρ) (_ : Metric.ball v₀ ρ ⊆ V), Nonempty (Normalization a v₀ ρ) := by
  classical
  obtain ⟨ρ₁, hρ₁, hρ₁V⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨ρ₁, hρ₁, hρ₁V, ⟨normalizationZero a v₀ hρ₁⟩⟩
  let p := germPoly ha hv₀
  have hp : p.Monic := monic_X_pow_add (degree_sum_lt _)
  have hpd : p.natDegree = m := natDegree_germPoly ha hv₀
  have hp1 : p ≠ 1 := fun h ↦ by rw [h, natDegree_one] at hpd; omega
  have hps := separable_germPoly ha hv₀ hV hsep
  obtain ⟨R, hRρ⟩ := nonempty_relations hp hps hρ₁
  have hR₀V : Metric.ball v₀ R.ρ₀ ⊆ V := (Metric.ball_subset_ball hRρ).trans hρ₁V
  have hRP : R.P = sectionPoly ha hR₀V := by
    refine map_injective (gam R.ρ₀_pos) (gam_injective R.ρ₀_pos) ?_
    rw [R.P_map, map_sectionPoly_gam ha hv₀ R.ρ₀_pos hR₀V]
  have hRev (v : ballOpens v₀ R.ρ₀) : R.P.map (evalAt v) = poly (a v.1) := by rw [hRP, map_sectionPoly_evalAt]
  have hfreq : FrequentlySeparable R := by
    refine (hsep.and_eventually (Metric.ball_mem_nhds v₀ R.ρ₀_pos)).mono fun v hv ↦ ⟨hv.2, ?_⟩
    rw [hRev]
    exact hv.1
  let U := ballOpens v₀ R.ρ₀
  let D := openModel U.1 U.2
  let D' := model R.g
  let Ψ := proj R.g
  have hfin : IsFiniteMap Ψ.toHom := isFiniteMap R
  let W : Opens D.toLocallyRingedSpace := ⊤
  -- the sections for the theorem on sheets
  have haU (k : Fin m) (v) (hv : v ∈ D.U) : AnalyticAt ℂ (fun v ↦ a v k) v := ha k v (hR₀V hv.2)
  have hΔU (v) (hv : v ∈ D.U) : AnalyticAt ℂ (extendByZero R.Δ.1) v := R.Δ.2 ⟨v, hv.2⟩
  let P : (D.toLocallyRingedSpace.presheaf.obj (op W))[X] := gammaPoly (hU := U.2) haU
  have hPm : P.Monic := monic_gammaPoly haU
  have hPd : P.natDegree = m := natDegree_gammaPoly haU (centre R)
  let Δ : D.toLocallyRingedSpace.presheaf.obj (op W) := D.globalSection (extendByZero R.Δ.1) hΔU
  let F : D'.toLocallyRingedSpace.presheaf.obj (op ((Opens.map Ψ.toHom.base).obj W)) :=
    D'.globalSection (fun w ↦ w (Fin.natAdd d 0)) fun _ _ ↦ MvPowerSeries.analyticAt_apply _ _
  have hPval (x : D.zeroSet) : P.map (value D (W := W) x trivial) = poly (a x.1) := map_gammaPoly_value haU x
  have hΔval (x : D.zeroSet) : value D (W := W) x trivial Δ = extendByZero R.Δ.1 x.1 := D.evalFiber_classOf _ _ _
  have hPgerm (x : D.zeroSet) : P.map (D.toLocallyRingedSpace.presheaf.germ W x trivial).hom = R.P.map (germAt x) := by
    rw [hRP]
    exact map_gammaPoly_germ ha hR₀V haU x
  have hFcoord (x : D.zeroSet) : fiberGerm Ψ.toHom (W := W) (x := x) trivial F = theta R.g x (MvPolynomial.X 0) := by
    have h1 : theta R.g x (MvPolynomial.X 0) = fun y : Ψ.toHom.base ⁻¹' {x} ↦ coordGerm (D' := D') y.1 (Fin.natAdd d 0) :=
      MvPolynomial.eval₂_X _ _ _
    rw [h1]
    rfl
  have hPF (x : D.zeroSet) (hx : x ∈ W) : (P.map (D.toLocallyRingedSpace.presheaf.germ W x hx).hom).eval₂ (LocallyRingedSpace.fiberHom Ψ.toHom x)
      (fiberGerm Ψ.toHom hx F) = 0 := by
    have h6 : (P.map (D.toLocallyRingedSpace.presheaf.germ W x hx).hom).eval₂ (LocallyRingedSpace.fiberHom Ψ.toHom x) (fiberGerm Ψ.toHom hx F) =
        R.P.eval₂ ((LocallyRingedSpace.fiberHom Ψ.toHom x).comp (germAt x)) (theta R.g x (MvPolynomial.X 0)) := by
      rw [hPgerm x, eval₂_map, hFcoord x]
    exact h6.trans (eval₂_theta_eq_zero R.g x 0 R.P R.root)
  have hX0 : theta R.g (centre R) (MvPolynomial.X 0) = fibreMap R (MvPolynomial.X 0) := by
    change _ = theta R.g (centre R) ((MvPolynomial.X 0).map _)
    rw [MvPolynomial.map_X]
  have hΔgerm : D.toLocallyRingedSpace.presheaf.germ W (centre R) trivial Δ = germEquiv R R.D := by
    rw [← R.Δ_map, germEquiv_gam]
    exact germ_globalSection_eq_germAt (centre R) R.Δ _ hΔU fun v ↦ (extendByZero_apply R.Δ v.2).symm
  obtain ⟨W', hW', hcW', hsheets, hetale⟩ := exists_sheets Ψ hfin (x₀ := centre R) (W := W) trivial F Δ P hPm hPF (fun u ↦ by
      obtain ⟨h, rfl⟩ := surjective_fibreMap R u
      obtain ⟨f, hfd, -, hf⟩ := exists_denominator R hp hp1 h
      refine ⟨fun k ↦ germEquiv R (f.coeff k), ?_⟩
      have hfP : f.natDegree < P.natDegree := by rw [hPd, ← hpd]; exact hfd
      rw [hΔgerm, ← fibreMap_C, ← map_mul, hf, fibreMap_aeval, eval₂_eq_sum_range' _ hfP, Finset.sum_range, hFcoord, hX0]
      rfl) (fun c hc ↦ by
      have h1 : (fun k : Fin p.natDegree ↦ (germEquiv R).symm (c (Fin.cast (by rw [hPd, hpd]) k))) = 0 := eq_zero_of_fibreMap R hfreq _ (by
        rw [← hc, hFcoord, hX0]
        refine Fintype.sum_equiv (finCongr (by rw [hPd, hpd])) _ _ fun k ↦ ?_
        rw [RingEquiv.apply_symm_apply]
        rfl)
      funext k
      have h2 := congrFun h1 (Fin.cast (by rw [hPd, hpd]) k)
      rw [Pi.zero_apply, map_eq_zero_iff _ (germEquiv R).symm.injective] at h2
      exact h2)
  -- normal near the fibre
  have hnormal (y : Ψ.toHom.base ⁻¹' {centre R}) : ∃ (W'' : Opens D'.toLocallyRingedSpace) (_ : y.1 ∈ W''), ∀ x ∈ W'',
      IsDomain (D'.toLocallyRingedSpace.presheaf.stalk x) ∧ IsIntegrallyClosed (D'.toLocallyRingedSpace.presheaf.stalk x) := by
    obtain ⟨h1, h2⟩ := isNormal_stalk R hp hp1 hps hfreq y
    exact IdealSpreading.exists_forall_isNormal (D := D') y.1
  choose Ny hNy hNyn using hnormal
  have hOo : IsOpen (⋃ y, (Ny y).1) := isOpen_iUnion fun y ↦ (Ny y).2
  obtain ⟨W'', hW''o, hcW'', hW''⟩ := hfin.1.isClosedMap.exists_isOpen_preimage_subset (f := Ψ.pointMap) (y := centre R) hOo
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hNy ⟨y, hy⟩⟩)
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (W'.2.inter hW''o)
  have hvO : v₀ ∈ O := by
    have h1 : centre R ∈ (Subtype.val ⁻¹' O : Set D.zeroSet) := by
      rw [hOeq]
      exact ⟨hcW', hcW''⟩
    exact h1
  obtain ⟨ρ₂, hρ₂, hρ₂O⟩ := Metric.isOpen_iff.mp hO v₀ hvO
  let ρ := min ρ₂ R.ρ₀
  have hρ : 0 < ρ := lt_min hρ₂ R.ρ₀_pos
  have hρR : Metric.ball v₀ ρ ⊆ Metric.ball v₀ R.ρ₀ := Metric.ball_subset_ball (min_le_right _ _)
  have hzD (v : Fin d → ℂ) (hv : v ∈ Metric.ball v₀ ρ) : v ∈ D.zeroSet := ⟨⟨trivial, hρR hv⟩, fun i ↦ i.elim0⟩
  have hin (v : Fin d → ℂ) (hv : v ∈ Metric.ball v₀ ρ) : (⟨v, hzD v hv⟩ : D.zeroSet) ∈ W' ∧ (⟨v, hzD v hv⟩ : D.zeroSet) ∈ W'' := by
    have h1 : (⟨v, hzD v hv⟩ : D.zeroSet) ∈ (Subtype.val ⁻¹' O : Set D.zeroSet) := hρ₂O (Metric.ball_subset_ball (min_le_left _ _) hv)
    rw [hOeq] at h1
    exact h1
  -- the function `δ`
  let rs : D.toLocallyRingedSpace.presheaf.obj (op W) := P.resultant (derivative P)
  let δ : (Fin d → ℂ) → ℂ := fun v ↦ extendByZero R.Δ.1 v * sectionFun rs v
  have hδval (v : Fin d → ℂ) (hv : v ∈ Metric.ball v₀ ρ) : δ v = value D (W := W) ⟨v, hzD v hv⟩ trivial Δ * value D (W := W) ⟨v, hzD v hv⟩ trivial rs := by
    rw [hΔval]
    exact congrArg (extendByZero R.Δ.1 v * ·) (sectionFun_apply rs ⟨v, hzD v hv⟩ trivial)
  have hrsval (x : D.zeroSet) (hx : (poly (a x.1)).Separable) : value D (W := W) x trivial rs ≠ 0 := value_resultant_gammaPoly_ne_zero haU x hx
  have hδy (y : D'.zeroSet) (hyB : base y.1 ∈ Metric.ball v₀ ρ) (hy : δ (base y.1) ≠ 0) :
      value D (W := W) (Ψ.pointMap y) trivial Δ ≠ 0 ∧ value D (W := W) (Ψ.pointMap y) trivial rs ≠ 0 := by
    have h2 := hy
    rw [hδval _ hyB] at h2
    exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
  have hVal (z : D'.zeroSet) : value D' (W := (Opens.map Ψ.toHom.base).obj W) z trivial F = z.1 (Fin.natAdd d 0) := D'.evalFiber_classOf _ _ _
  refine ⟨ρ, hρ, hρR.trans hR₀V, nonempty_normalization_of_restrict (D' := D') hρR Ψ continuous_base hfin (fun z ↦ z (Fin.natAdd d 0))
    (continuous_apply _) δ (fun y hyB ↦ ?_) (fun v hv ↦ ?_) ?_ (fun v hv hδ ↦ ?_) (fun y hyB hy ↦ ?_) (fun y y' hyB hy hyy hΘ ↦ ?_)
    (fun v hv hδ τ hτ ↦ ?_) (fun y hyB hy ↦ ?_)⟩
  · -- normal
    have h1 : y ∈ Ψ.pointMap ⁻¹' W'' := (hin _ hyB).2
    obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp (hW'' h1)
    exact hNyn y₀ _ hy₀
  · exact (hΔU v ⟨trivial, hρR hv⟩).mul (analyticAt_sectionFun rs ⟨v, hzD v hv⟩ trivial).choose
  · -- `δ` is not zero everywhere
    have h1 : gam R.ρ₀_pos (R.Δ * res R) ≠ 0 := by
      rw [map_mul, R.Δ_map]
      exact mul_ne_zero R.D_ne_zero (gam_res_ne_zero R hfreq)
    rw [Ne, gam_eq_zero_iff] at h1
    obtain ⟨v, hv1, hv2⟩ := ((Filter.not_eventually.mp h1).and_eventually (Metric.ball_mem_nhds v₀ hρ)).exists
    have hvU : v ∈ U := hρR hv2
    rw [extendByZero_apply (R.Δ * res R) hvU] at hv1
    have h2 : evalAt ⟨v, hvU⟩ R.Δ * evalAt ⟨v, hvU⟩ (res R) ≠ 0 := hv1
    refine ⟨v, hv2, ?_⟩
    rw [hδval v hv2, hΔval]
    refine mul_ne_zero ?_ (hrsval _ ?_)
    · change extendByZero R.Δ.1 v ≠ 0
      rw [extendByZero_apply R.Δ hvU]
      exact left_ne_zero_of_mul h2
    · have h3 := (evalAt_res_ne_zero_iff R ⟨v, hvU⟩).mp (right_ne_zero_of_mul h2)
      rwa [hRev] at h3
  · rw [hδval v hv] at hδ
    have h1 := (hsheets ⟨v, hzD v hv⟩ (hin v hv).1 (left_ne_zero_of_mul hδ) (right_ne_zero_of_mul hδ)).1
    rwa [hPval] at h1
  · obtain ⟨h1, h2⟩ := hδy y hyB hy
    have h3 := (hsheets _ (hin _ hyB).1 h1 h2).2.2.1 y rfl
    rw [hPval, hVal] at h3
    exact h3
  · obtain ⟨h1, h2⟩ := hδy y hyB hy
    exact (hsheets _ (hin _ hyB).1 h1 h2).2.1 y y' rfl (Subtype.ext hyy.symm) (by
      rw [hVal, hVal]
      exact hΘ)
  · have hδ' := hδ
    rw [hδval v hv] at hδ'
    obtain ⟨z, hz, hzτ⟩ := (hsheets ⟨v, hzD v hv⟩ (hin v hv).1 (left_ne_zero_of_mul hδ') (right_ne_zero_of_mul hδ')).2.2.2 τ (by
      rw [hPval]
      exact hτ)
    rw [hVal] at hzτ
    exact ⟨z, congrArg Subtype.val hz, hzτ⟩
  · obtain ⟨h1, h2⟩ := hδy y hyB hy
    exact hetale y (hin _ hyB).1 h1 h2

end SGA.SGA1.ExposeXII.FiniteModel
