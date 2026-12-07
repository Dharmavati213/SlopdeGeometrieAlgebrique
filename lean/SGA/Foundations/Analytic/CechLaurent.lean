/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CechLaurentDefs
import SGA.Foundations.Analytic.HartogsLaurent

/-!
# The Laurent projectors on homogeneous holomorphic functions on the torus

Let `σ` be a finite type, `d ∈ ℤ`, and let `T = homogeneousAnalytic σ d univ` be the restrictions
to the torus `(ℂ*)^σ` of the holomorphic functions on `(ℂ*)^σ` homogeneous of degree `d`
(`AnalyticGeometry.homogeneousAnalytic`). For each coordinate `j` the Laurent projector `Pⱼ`
(the nonnegative part in `zⱼ`, `AnalyticGeometry.laurentProj`) induces an additive endomorphism
`AnalyticGeometry.torusProj σ d j` of `T`. We prove:

* `Pⱼ` is idempotent and the `Pⱼ` commute (`AnalyticGeometry.torusProj_torusProj`,
  `AnalyticGeometry.torusProj_comm`);
* `Pⱼ` maps the sections over the cone `C_I` to sections over `C_{I∖{j}}`, both analytic
  (`AnalyticGeometry.torusProj_mem_homogeneousAnalytic`) and algebraic
  (`AnalyticGeometry.torusProj_mem_laurentSections`: it keeps the monomials with `μⱼ ≥ 0`), and is
  the identity on sections over `C_I` if `j ∉ I` (`AnalyticGeometry.torusProj_eq_self`);
* the functions killed by all `Pⱼ` are Laurent polynomials
  (`AnalyticGeometry.mem_laurentSections_of_torusProj_eq_zero`, from `HartogsLaurent.lean`), and
  homogeneous entire functions are polynomials
  (`AnalyticGeometry.homogeneousAnalytic_empty_le`, from `Hartogs.lean`);
* monotonicity in `I` of `laurentSections` and `homogeneousAnalytic`, and
  `laurentSections σ d I ≤ homogeneousAnalytic σ d I`.

These are the analytic inputs of the Čech computation of the cohomology of `𝒪(d)^an` on `ℙⁿ`
(SGA 1 XII.4.3 for `𝒪(d)`), where the analytic Čech complex is split by the commuting
projectors `Pⱼ` according to the signs of the Laurent exponents.

Reference: Serre, *Géométrie algébrique et géométrie analytique*, §3, no. 13; Cartan's seminar
1951/52.
-/

noncomputable section

open AlgebraicGeometry

namespace AnalyticGeometry

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℤ}

/-! ### Cones -/

omit [Fintype σ] [DecidableEq σ] in
lemma isOpen_coordCone (I : Finset σ) : IsOpen (coordCone I) := by
  have : coordCone I = ⋂ i ∈ I, {z : σ → ℂ | z i ≠ 0} := by
    ext z
    simp [coordCone]
  rw [this]
  exact isOpen_biInter_finset fun i _ ↦ isOpen_ne_fun (continuous_apply i) continuous_const

omit [Fintype σ] [DecidableEq σ] in
lemma coordCone_anti {I J : Finset σ} (h : I ⊆ J) : coordCone J ⊆ coordCone I :=
  fun _ hz i hi ↦ hz i (h hi)

omit [Fintype σ] in
lemma update_mem_coordCone {I : Finset σ} {j : σ} (hj : j ∉ I) {z : σ → ℂ}
    (hz : z ∈ coordCone I) (t : ℂ) : Function.update z j t ∈ coordCone I := fun i hi ↦ by
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
  exact hz i hi

omit [Fintype σ] [DecidableEq σ] in
lemma smul_mem_coordCone {I : Finset σ} {c : ℂ} (hc : c ≠ 0) {z : σ → ℂ}
    (hz : z ∈ coordCone I) : c • z ∈ coordCone I := fun i hi ↦ by
  simpa using mul_ne_zero hc (hz i hi)

omit [Fintype σ] in
lemma mem_coordCone_of_mem_erase {I : Finset σ} {j : σ} {z : σ → ℂ}
    (hz : z ∈ coordCone (I.erase j)) (hzj : z j ≠ 0) : z ∈ coordCone I := fun i hi ↦ by
  by_cases hij : i = j
  · exact hij ▸ hzj
  · exact hz i (Finset.mem_erase.mpr ⟨hij, hi⟩)

omit [Fintype σ] [DecidableEq σ] in
lemma coe_mem_coordCone (I : Finset σ) (z : coordTorus σ) : (z : σ → ℂ) ∈ coordCone I :=
  coordTorus_subset_coordCone I z.2

omit [DecidableEq σ] in
lemma mem_coordTorus_of_mem_coordCone_univ {z : σ → ℂ}
    (hz : z ∈ coordCone (Finset.univ : Finset σ)) : z ∈ coordTorus σ :=
  fun i ↦ hz i (Finset.mem_univ i)

omit [Fintype σ] in
lemma update_mem_coordTorus (z : coordTorus σ) (j : σ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Function.update (z : σ → ℂ) j ζ ∈ coordTorus σ := fun k ↦ by
  by_cases hk : k = j
  · subst hk
    simpa using hζ
  · rw [Function.update_of_ne hk]
    exact z.2 k

/-! ### The projector on homogeneous functions on cones -/

/-- `Pⱼ` maps functions analytic on the cone `C_I` to functions analytic on `C_{I∖{j}}`. -/
theorem analyticAt_laurentProj_coordCone {I : Finset σ} {F : (σ → ℂ) → ℂ}
    (hF : ∀ z ∈ coordCone I, AnalyticAt ℂ F z) (j : σ) {z : σ → ℂ}
    (hz : z ∈ coordCone (I.erase j)) : AnalyticAt ℂ (laurentProj j F) z :=
  analyticAt_laurentProj (isOpen_coordCone _)
    (fun _ hy t ↦ update_mem_coordCone (Finset.notMem_erase j I) hy t)
    (fun y hy hyj ↦ hF y (mem_coordCone_of_mem_erase hy hyj)) hz

/-- `Pⱼ` preserves homogeneity of degree `d` on the cones: for `F` analytic and homogeneous of
degree `d` on `C_I`, `PⱼF` is homogeneous of degree `d` on `C_{I∖{j}}`. -/
theorem laurentProj_smul_coordCone {I : Finset σ} {F : (σ → ℂ) → ℂ}
    (hF : ∀ z ∈ coordCone I, AnalyticAt ℂ F z)
    (hFd : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ coordCone I, F (c • z) = c ^ d * F z) (j : σ) {c : ℂ}
    (hc : c ≠ 0) {z : σ → ℂ} (hz : z ∈ coordCone (I.erase j)) :
    laurentProj j F (c • z) = c ^ d * laurentProj j F z :=
  laurentProj_smul (isOpen_coordCone _)
    (fun _ hy t ↦ update_mem_coordCone (Finset.notMem_erase j I) hy t)
    (fun y hy hyj ↦ hF y (mem_coordCone_of_mem_erase hy hyj)) hc
    (fun _ hy ↦ smul_mem_coordCone hc hy)
    (fun y hy hyj ↦ hFd c hc y (mem_coordCone_of_mem_erase hy hyj)) hz

/-- **`Pⱼ` is additive on finite sums**: for `U` open and stable under changing `zⱼ`, and
functions `fₖ` analytic on `U ∩ {zⱼ ≠ 0}`, `Pⱼ(∑ₖ fₖ) = ∑ₖ Pⱼfₖ` on `U`. -/
theorem laurentProj_finsetSum {ι : Type*} {j : σ} {U : Set (σ → ℂ)} (hU : IsOpen U)
    (hUj : ∀ z ∈ U, ∀ t, Function.update z j t ∈ U) (s : Finset ι) {f : ι → (σ → ℂ) → ℂ}
    (hf : ∀ k ∈ s, ∀ z ∈ U, z j ≠ 0 → AnalyticAt ℂ (f k) z) {z : σ → ℂ} (hz : z ∈ U) :
    laurentProj j (fun y ↦ ∑ k ∈ s, f k y) z = ∑ k ∈ s, laurentProj j (f k) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentProj, laurentPlus, circleIntegral]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [laurentProj_add hU hUj (f := f k) (g := fun y ↦ ∑ k ∈ s, f k y)
      (hf k (Finset.mem_insert_self _ _))
      (fun y hy hyj ↦ Finset.analyticAt_fun_sum _ fun k' hk' ↦
        hf k' (Finset.mem_insert_of_mem hk') y hy hyj) hz,
      ih fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk')]

/-! ### Extension by zero from the torus -/

variable (σ) in
open Classical in
/-- The extension by zero of a function on the torus `(ℂ*)^σ` to `ℂ^σ`. -/
def torusExtend (h : coordTorus σ → ℂ) : (σ → ℂ) → ℂ :=
  fun z ↦ if hz : z ∈ coordTorus σ then h ⟨z, hz⟩ else 0

omit [Fintype σ] [DecidableEq σ] in
lemma torusExtend_apply (h : coordTorus σ → ℂ) (z : coordTorus σ) :
    torusExtend σ h z = h z := by
  simp [torusExtend, z.2]

omit [Fintype σ] in
/-- `Pⱼ` at a point of the torus only sees the values on the torus: if `F` agrees with `h` on the
torus, then `Pⱼ` of the extension by zero of `h` agrees with `PⱼF` on the torus. -/
lemma laurentProj_torusExtend {h : coordTorus σ → ℂ} {F : (σ → ℂ) → ℂ}
    (hF : ∀ z : coordTorus σ, h z = F z) (j : σ) (z : coordTorus σ) :
    laurentProj j (torusExtend σ h) z = laurentProj j F z :=
  laurentProj_congr fun ζ hζ ↦ by
    have hmem := update_mem_coordTorus z j hζ
    rw [show torusExtend σ h (Function.update (z : σ → ℂ) j ζ) = h ⟨_, hmem⟩ from
      torusExtend_apply h ⟨_, hmem⟩, hF]

variable (σ) in
/-- The Laurent projector `Pⱼ` on functions on the torus: `Pⱼ` of the extension by zero,
restricted to the torus. -/
def torusLaurentProj (j : σ) (h : coordTorus σ → ℂ) : coordTorus σ → ℂ :=
  fun z ↦ laurentProj j (torusExtend σ h) z

/-- `Pⱼ` maps `homogeneousAnalytic σ d I` to `homogeneousAnalytic σ d (I.erase j)`. -/
theorem torusLaurentProj_mem_homogeneousAnalytic {I : Finset σ} (j : σ)
    {h : coordTorus σ → ℂ} (hh : h ∈ homogeneousAnalytic σ d I) :
    torusLaurentProj σ j h ∈ homogeneousAnalytic σ d (I.erase j) := by
  obtain ⟨F, hF, hFd, hFh⟩ := hh
  exact ⟨laurentProj j F, fun z hz ↦ analyticAt_laurentProj_coordCone hF j hz,
    fun c hc z hz ↦ laurentProj_smul_coordCone hF hFd j hc hz,
    fun z ↦ laurentProj_torusExtend hFh j z⟩

/-- `Pⱼ` is additive on `homogeneousAnalytic σ d I`. -/
theorem torusLaurentProj_add {I : Finset σ} (j : σ) {h h' : coordTorus σ → ℂ}
    (hh : h ∈ homogeneousAnalytic σ d I) (hh' : h' ∈ homogeneousAnalytic σ d I) :
    torusLaurentProj σ j (h + h') = torusLaurentProj σ j h + torusLaurentProj σ j h' := by
  obtain ⟨F, hF, -, hFh⟩ := hh
  obtain ⟨F', hF', -, hFh'⟩ := hh'
  funext z
  simp only [torusLaurentProj, Pi.add_apply]
  rw [laurentProj_torusExtend (F := fun y ↦ F y + F' y) (fun z ↦ by simp [hFh, hFh']) j z,
    laurentProj_torusExtend hFh j z, laurentProj_torusExtend hFh' j z]
  have hcone : ∀ y ∈ coordCone (Finset.univ.erase j), y j ≠ 0 → y ∈ coordCone I :=
    fun y hy hyj ↦ coordCone_anti (Finset.subset_univ I) (mem_coordCone_of_mem_erase hy hyj)
  exact laurentProj_add (isOpen_coordCone _)
    (fun _ hy t ↦ update_mem_coordCone (Finset.notMem_erase j _) hy t)
    (fun y hy hyj ↦ hF y (hcone y hy hyj)) (fun y hy hyj ↦ hF' y (hcone y hy hyj))
    (coe_mem_coordCone _ z)

/-! ### Monotonicity -/

omit [DecidableEq σ] in
/-- `homogeneousAnalytic σ d I` grows with `I` (restriction from `C_I` to the smaller cone
`C_J`, `I ⊆ J`). -/
theorem homogeneousAnalytic_mono {I J : Finset σ} (h : I ⊆ J) :
    homogeneousAnalytic σ d I ≤ homogeneousAnalytic σ d J := by
  rintro f ⟨F, hF, hFd, hFf⟩
  exact ⟨F, fun z hz ↦ hF z (coordCone_anti h hz),
    fun c hc z hz ↦ hFd c hc z (coordCone_anti h hz), hFf⟩

omit [DecidableEq σ] in
/-- `laurentSections σ d I` grows with `I`. -/
theorem laurentSections_mono {I J : Finset σ} (h : I ⊆ J) :
    laurentSections σ d I ≤ laurentSections σ d J := by
  rintro f ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, fun μ hμ ↦ ⟨(hℓ hμ).1, fun i hi ↦ (hℓ hμ).2 i fun hi' ↦ hi (h hi')⟩, rfl⟩

/-! ### The projectors on `T = homogeneousAnalytic σ d univ` -/

variable (σ d) in
/-- **The Laurent projector `Pⱼ`** on the homogeneous holomorphic functions of degree `d` on the
torus: `t ↦ (z ↦ PⱼF(z))` for `F` the extension of `t` by zero (equivalently any function
agreeing with `t` on the torus, `AnalyticGeometry.torusProj_apply_eq`). -/
def torusProj (j : σ) :
    homogeneousAnalytic σ d Finset.univ →+ homogeneousAnalytic σ d Finset.univ :=
  AddMonoidHom.mk'
    (fun t ↦ ⟨torusLaurentProj σ j t, homogeneousAnalytic_mono (Finset.erase_subset j _)
      (torusLaurentProj_mem_homogeneousAnalytic j t.2)⟩)
    fun t t' ↦ Subtype.ext (torusLaurentProj_add j t.2 t'.2)

lemma coe_torusProj (j : σ) (t : homogeneousAnalytic σ d Finset.univ) :
    (torusProj σ d j t : coordTorus σ → ℂ) = torusLaurentProj σ j t :=
  rfl

/-- `Pⱼt` is computed by any function `F` agreeing with `t` on the torus. -/
lemma torusProj_apply_eq {j : σ} {t : homogeneousAnalytic σ d Finset.univ}
    {F : (σ → ℂ) → ℂ} (hF : ∀ z : coordTorus σ, (t : coordTorus σ → ℂ) z = F z)
    (z : coordTorus σ) : (torusProj σ d j t : coordTorus σ → ℂ) z = laurentProj j F z :=
  laurentProj_torusExtend hF j z

/-- `Pⱼ` maps the sections over `C_I` to sections over `C_{I∖{j}}`. -/
theorem torusProj_mem_homogeneousAnalytic {I : Finset σ} (j : σ)
    {t : homogeneousAnalytic σ d Finset.univ}
    (ht : (t : coordTorus σ → ℂ) ∈ homogeneousAnalytic σ d I) :
    (torusProj σ d j t : coordTorus σ → ℂ) ∈ homogeneousAnalytic σ d (I.erase j) :=
  torusLaurentProj_mem_homogeneousAnalytic j ht

/-- `Pⱼ` is the identity on sections over `C_I` when `j ∉ I` (they are analytic across
`zⱼ = 0`). -/
theorem torusProj_eq_self {I : Finset σ} {j : σ} (hj : j ∉ I)
    {t : homogeneousAnalytic σ d Finset.univ}
    (ht : (t : coordTorus σ → ℂ) ∈ homogeneousAnalytic σ d I) : torusProj σ d j t = t := by
  obtain ⟨F, hF, -, hFt⟩ := ht
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [torusProj_apply_eq hFt z, hFt z]
  exact (laurentProj_eq_self (isOpen_coordCone I) (fun _ hy s ↦ update_mem_coordCone hj hy s)
    hF (coe_mem_coordCone I z)).1

/-- **`Pⱼ` is idempotent.** -/
theorem torusProj_torusProj (j : σ) (t : homogeneousAnalytic σ d Finset.univ) :
    torusProj σ d j (torusProj σ d j t) = torusProj σ d j t :=
  torusProj_eq_self (Finset.notMem_erase j _) (torusProj_mem_homogeneousAnalytic j t.2)

/-- **The projectors `Pⱼ` commute.** -/
theorem torusProj_comm (i j : σ) (t : homogeneousAnalytic σ d Finset.univ) :
    torusProj σ d i (torusProj σ d j t) = torusProj σ d j (torusProj σ d i t) := by
  by_cases hij : i = j
  · subst hij
    rfl
  obtain ⟨F, hF, -, hFt⟩ := t.2
  refine Subtype.ext (funext fun z ↦ ?_)
  rw [torusProj_apply_eq (F := laurentProj j F) (fun y ↦ torusProj_apply_eq hFt y) z,
    torusProj_apply_eq (F := laurentProj i F) (fun y ↦ torusProj_apply_eq hFt y) z]
  exact laurentProj_comm hij (U := coordCone ((Finset.univ.erase j).erase i))
    (isOpen_coordCone _) (fun _ hy s ↦ update_mem_coordCone (Finset.notMem_erase i _) hy s)
    (fun _ hy s ↦ update_mem_coordCone (by simp) hy s)
    (fun y hy hyi hyj ↦ hF y (mem_coordCone_of_mem_erase (mem_coordCone_of_mem_erase hy hyi) hyj))
    (coe_mem_coordCone _ z)

/-! ### Laurent polynomials -/

omit [DecidableEq σ] in
lemma laurentEval_apply (ℓ : projectiveSpace.Laurent σ ℂ) (z : coordTorus σ) :
    laurentEval σ ℓ z = ∑ μ ∈ ℓ.coeff.support, ℓ.coeff μ * ∏ i, (z : σ → ℂ) i ^ μ i := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single ℓ]
  rw [Finsupp.sum, map_sum, Finset.sum_apply]
  simp only [laurentEval_single]

omit [DecidableEq σ] in
/-- A function on the torus which is a finite sum of Laurent monomials `x^{e k}` with
`e k ∈ monomialSetDeg σ d I` lies in `laurentSections σ d I`. -/
lemma mem_laurentSections_of_eq_sum {ι : Type*} {I : Finset σ} (s : Finset ι)
    (e : ι → σ → ℤ) (a : ι → ℂ) (he : ∀ k ∈ s, e k ∈ projectiveSpace.monomialSetDeg σ d I)
    {h : coordTorus σ → ℂ}
    (hh : ∀ z : coordTorus σ, h z = ∑ k ∈ s, a k * ∏ i, (z : σ → ℂ) i ^ e k i) :
    h ∈ laurentSections σ d I := by
  refine ⟨∑ k ∈ s, AddMonoidAlgebra.single (e k) (a k), fun μ hμ ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, AddMonoidAlgebra.coeff_sum] at hμ
    obtain ⟨k, hk, hμk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
    rw [AddMonoidAlgebra.coeff_single] at hμk
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμk)]
    exact he k hk
  · funext z
    rw [map_sum, Finset.sum_apply, hh]
    simp only [laurentEval_single]

omit [Fintype σ] [DecidableEq σ] in
private lemma prod_zpow_const {c : ℂ} (hc : c ≠ 0) (s : Finset σ) (μ : σ → ℤ) :
    ∏ i ∈ s, c ^ μ i = c ^ ∑ i ∈ s, μ i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hc]

omit [DecidableEq σ] in
/-- The Laurent monomial `x^μ` is analytic on the cone `C_I` if `μᵢ ≥ 0` for `i ∉ I`. -/
lemma analyticAt_prod_zpow {I : Finset σ} {μ : σ → ℤ} (hμ : ∀ i ∉ I, 0 ≤ μ i) {z : σ → ℂ}
    (hz : z ∈ coordCone I) : AnalyticAt ℂ (fun y : σ → ℂ ↦ ∏ i, y i ^ μ i) z := by
  refine Finset.analyticAt_fun_prod _ fun i _ ↦ ?_
  have hi : AnalyticAt ℂ (fun y : σ → ℂ ↦ y i) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i).analyticAt z
  by_cases hiI : i ∈ I
  · exact hi.zpow (hz i hiI)
  · exact hi.zpow_nonneg (hμ i hiI)

omit [DecidableEq σ] in
/-- The Laurent monomial `x^μ` is homogeneous of degree `∑ μ`. -/
lemma prod_zpow_smul (μ : σ → ℤ) {c : ℂ} (hc : c ≠ 0) (z : σ → ℂ) :
    ∏ i, (c • z) i ^ μ i = c ^ (∑ i, μ i) * ∏ i, z i ^ μ i := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_zpow, Finset.prod_mul_distrib, prod_zpow_const hc]

omit [DecidableEq σ] in
/-- **Laurent polynomials are holomorphic**: `laurentSections σ d I ≤ homogeneousAnalytic σ d I`. -/
theorem laurentSections_le_homogeneousAnalytic (I : Finset σ) :
    laurentSections σ d I ≤ homogeneousAnalytic σ d I := by
  rintro f ⟨ℓ, hℓ, rfl⟩
  refine ⟨fun z ↦ ∑ μ ∈ ℓ.coeff.support, ℓ.coeff μ * ∏ i, z i ^ μ i, fun z hz ↦ ?_,
    fun c hc z _ ↦ ?_, fun z ↦ laurentEval_apply ℓ z⟩
  · exact Finset.analyticAt_fun_sum _ fun μ hμ ↦
      analyticAt_const.mul (analyticAt_prod_zpow (hℓ hμ).2 hz)
  · simp only [prod_zpow_smul _ hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [(hℓ hμ).1]
    ring

/-- `Pⱼ` of a Laurent monomial `x^μ` on the torus: `x^μ` if `μⱼ ≥ 0`, and `0` if `μⱼ < 0`. -/
theorem laurentProj_prod_zpow (j : σ) (μ : σ → ℤ) (z : coordTorus σ) :
    laurentProj j (fun y : σ → ℂ ↦ ∏ i, y i ^ μ i) z =
      if 0 ≤ μ j then ∏ i, (z : σ → ℂ) i ^ μ i else 0 := by
  have hUj : ∀ y ∈ coordCone (Finset.univ.erase j), ∀ t,
      Function.update y j t ∈ coordCone (Finset.univ.erase j) :=
    fun _ hy t ↦ update_mem_coordCone (Finset.notMem_erase j _) hy t
  have hj : ∀ i ∉ Finset.univ.erase j, i = j := fun i hi ↦ by simpa using hi
  split_ifs with hμj
  · exact (laurentProj_eq_self (isOpen_coordCone _) hUj
      (fun y hy ↦ analyticAt_prod_zpow (fun i hi ↦ hj i hi ▸ hμj) hy)
      (coe_mem_coordCone _ z)).1
  · -- the splitting `x^μ = 0 + x^ν(·₍ⱼ←·ⱼ⁻¹₎)` with `ν = μ₍ⱼ←-μⱼ₎`
    push Not at hμj
    set ν := Function.update μ j (-μ j) with hν
    refine (laurentProj_eq_of_splitting (g := fun _ ↦ 0) (h := fun y ↦ ∏ i, y i ^ ν i)
      (isOpen_coordCone _) hUj
      (fun y hy hyj ↦ analyticAt_prod_zpow (I := Finset.univ) (by simp)
        (mem_coordCone_of_mem_erase hy hyj))
      (fun _ _ ↦ analyticAt_const)
      (fun y hy ↦ analyticAt_prod_zpow (fun i hi ↦ ?_) hy) (fun y _ hyj ↦ ?_)
      (fun y _ hyj ↦ ?_) (coe_mem_coordCone _ z)).1
    · rw [hj i hi, hν, Function.update_self]
      omega
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hyj, hν, Function.update_self]
      exact zero_zpow _ (by omega)
    · rw [zero_add]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        rw [hν, Function.update_self, Function.update_self, inv_zpow', neg_neg]
      · rw [hν, Function.update_of_ne hij, Function.update_of_ne hij]

/-- **`Pⱼ` on Laurent polynomials**: it keeps the monomials with `μⱼ ≥ 0`. -/
theorem laurentProj_laurentPoly (j : σ) (s : Finset (σ → ℤ)) (a : (σ → ℤ) → ℂ)
    (z : coordTorus σ) :
    laurentProj j (fun y : σ → ℂ ↦ ∑ μ ∈ s, a μ * ∏ i, y i ^ μ i) z =
      ∑ μ ∈ s.filter (fun μ ↦ 0 ≤ μ j), a μ * ∏ i, (z : σ → ℂ) i ^ μ i := by
  have hUj : ∀ y ∈ coordCone (Finset.univ.erase j), ∀ t,
      Function.update y j t ∈ coordCone (Finset.univ.erase j) :=
    fun _ hy t ↦ update_mem_coordCone (Finset.notMem_erase j _) hy t
  have han : ∀ μ : σ → ℤ, ∀ y ∈ coordCone (Finset.univ.erase j), y j ≠ 0 →
      AnalyticAt ℂ (fun y : σ → ℂ ↦ ∏ i, y i ^ μ i) y := fun μ y hy hyj ↦
    analyticAt_prod_zpow (I := Finset.univ) (by simp) (mem_coordCone_of_mem_erase hy hyj)
  rw [laurentProj_finsetSum (f := fun μ y ↦ a μ * ∏ i, y i ^ μ i) (isOpen_coordCone _) hUj s
    (fun μ _ y hy hyj ↦ analyticAt_const.mul (han μ y hy hyj)) (coe_mem_coordCone _ z),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [laurentProj_const_mul (isOpen_coordCone _) hUj (han μ) _ (coe_mem_coordCone _ z),
    laurentProj_prod_zpow, mul_ite, mul_zero]

/-- **`Pⱼ` maps algebraic sections over `C_I` to algebraic sections over `C_{I∖{j}}`**: `Pⱼ` of a
Laurent polynomial keeps its monomials with `μⱼ ≥ 0`. -/
theorem torusProj_mem_laurentSections {I : Finset σ} (j : σ)
    {t : homogeneousAnalytic σ d Finset.univ}
    (ht : (t : coordTorus σ → ℂ) ∈ laurentSections σ d I) :
    (torusProj σ d j t : coordTorus σ → ℂ) ∈ laurentSections σ d (I.erase j) := by
  obtain ⟨ℓ, hℓ, hℓt⟩ := ht
  refine mem_laurentSections_of_eq_sum (ℓ.coeff.support.filter fun μ ↦ 0 ≤ μ j) (fun μ ↦ μ)
    ℓ.coeff (fun μ hμ ↦ ?_) fun z ↦ ?_
  · obtain ⟨hμ, hμj⟩ := Finset.mem_filter.mp hμ
    refine ⟨(hℓ hμ).1, fun i hi ↦ ?_⟩
    by_cases hij : i = j
    · exact hij ▸ hμj
    · exact (hℓ hμ).2 i fun hiI ↦ hi (Finset.mem_erase.mpr ⟨hij, hiI⟩)
  · rw [torusProj_apply_eq (F := fun y ↦ ∑ μ ∈ ℓ.coeff.support, ℓ.coeff μ * ∏ i, y i ^ μ i)
      (fun y ↦ by rw [← hℓt, laurentEval_apply]) z, laurentProj_laurentPoly]

/-! ### The extreme summands: Hartogs -/

/-- **The functions killed by all `Pⱼ` are Laurent polynomials** (with all exponents `≤ -1`):
if `Pⱼt = 0` for every `j`, then `t ∈ laurentSections σ d univ`. -/
theorem mem_laurentSections_of_torusProj_eq_zero {t : homogeneousAnalytic σ d Finset.univ}
    (ht : ∀ j, torusProj σ d j t = 0) :
    (t : coordTorus σ → ℂ) ∈ laurentSections σ d Finset.univ := by
  obtain ⟨F, hF, hFd, hFt⟩ := t.2
  have hT : ∀ z : σ → ℂ, (∀ k, z k ≠ 0) → z ∈ coordCone (Finset.univ : Finset σ) :=
    fun z hz k _ ↦ hz k
  have hP : ∀ j, ∀ z : σ → ℂ, (∀ k, z k ≠ 0) → laurentProj j F z = 0 := fun j z hz ↦ by
    have := congrArg (fun s : homogeneousAnalytic σ d Finset.univ ↦
      (s : coordTorus σ → ℂ) ⟨z, hz⟩) (ht j)
    rw [torusProj_apply_eq hFt] at this
    simpa using this
  obtain ⟨P, hPd, -, hP0, hPF⟩ := exists_eq_eval_inv_of_laurentProj_eq_zero
    (fun z hz ↦ hF z (hT z hz)) hP (fun c hc z hz ↦ hFd c hc z (hT z hz))
  refine mem_laurentSections_of_eq_sum P.support (fun m i ↦ -(m i : ℤ)) (P.coeff)
    (fun m hm ↦ ⟨?_, by simp⟩) fun z ↦ ?_
  · rcases le_or_gt d 0 with hd | hd
    · have hdeg : ∑ i, m i = (-d).toNat := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hPd (MvPolynomial.mem_support_iff.mp hm)
      have : ∑ i, (m i : ℤ) = -d := by
        rw [← Nat.cast_sum, hdeg, Int.toNat_of_nonneg (by omega)]
      rw [Finset.sum_neg_distrib, this, neg_neg]
    · rw [hP0 hd] at hm
      simp at hm
  · rw [hFt z, hPF z z.2, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zpow_neg, zpow_natCast, inv_pow]

omit [DecidableEq σ] in
/-- **Homogeneous entire functions are polynomials** (`0` in negative degree):
`homogeneousAnalytic σ d ∅ ≤ laurentSections σ d ∅`. -/
theorem homogeneousAnalytic_empty_le :
    homogeneousAnalytic σ d ∅ ≤ laurentSections σ d ∅ := by
  rintro f ⟨F, hF, hFd, hFf⟩
  have hcone : ∀ z : σ → ℂ, z ∈ coordCone (∅ : Finset σ) := fun z i hi ↦
    absurd hi (Finset.notMem_empty i)
  have hF' : ∀ z, AnalyticAt ℂ F z := fun z ↦ hF z (hcone z)
  have hFd' : ∀ c : ℂ, c ≠ 0 → ∀ z, F (c • z) = c ^ d * F z := fun c hc z ↦
    hFd c hc z (hcone z)
  rcases lt_or_ge d 0 with hd | hd
  · have : f = 0 := funext fun z ↦ by
      rw [hFf, eq_zero_of_homogeneous_neg (hF' 0).continuousAt hd hFd' z]
      rfl
    rw [this]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    obtain ⟨P, hP, hPF⟩ := exists_isHomogeneous_eq_of_homogeneous hF' (n := n)
      fun c hc z ↦ by rw [hFd' c hc z, zpow_natCast]
    refine mem_laurentSections_of_eq_sum P.support (fun m i ↦ (m i : ℤ)) P.coeff
      (fun m hm ↦ ⟨?_, fun i _ ↦ by positivity⟩) fun z ↦ ?_
    · have hdeg : ∑ i, m i = n := by
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hP (MvPolynomial.mem_support_iff.mp hm)
      rw [← Nat.cast_sum, hdeg]
    · rw [hFf, hPF, MvPolynomial.eval_eq']
      simp only [zpow_natCast]

end AnalyticGeometry
