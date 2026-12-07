/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FermatHypersurface
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Polynomial.Identities
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

/-!
# The Fermat hypersurface is smooth; Serre's example (SGA 1, XI.3)

* `smooth_toSpec`: the Fermat hypersurface `∑ xᵢⁿ = 0` is smooth over `k` if `n` is not zero in `k`.
  The coordinate ring is formally smooth where `xᵢ` is invertible, since the derivative `n xᵢⁿ⁻¹` is
  invertible there. The functions on `xᵢ ≠ 0` are a retract of this ring.
* `exists_quotient`: the quotient `V` by the free action is smooth and proper, and the hypersurface
  is finite étale over `V`.
* `not_isSimplyConnected_quotient`: `V` is not simply connected.
* `serreZariskiExample`: Zariski's example of XI.3, made as SGA says after Serre, from this action.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial IndexedProjectiveSpace
open ProjHypersurface (ideal coordRing toSpec)

noncomputable section

namespace SGA.SGA1.ExposeXI.FermatHypersurface

open ExposeV

/-- The value of a homogeneous polynomial at a multiple of a point. -/
lemma aeval_mul_of_isHomogeneous {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {P : MvPolynomial σ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : A) (y : σ → A) :
    aeval (fun j ↦ c * y j) P = c ^ m * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have h1 : ∑ i ∈ d.support, d i = m := by
    have h := hP (mem_support_iff.mp hd)
    rw [← h, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

variable {k : Type u} [Field k] {M n : ℕ} (hnk : (n : k) ≠ 0) (i : Var.{u} M)

include hnk in
/-- The coordinate ring is smooth where `xᵢ` is invertible. -/
theorem formallySmooth_localization :
    Algebra.FormallySmooth k (Localization.Away (coord (k := k) (n := n) i)) := by
  classical
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI φ ↦ ?_
  let y (j : Var.{u} M) : C ⧸ I := φ (algebraMap (Coord k M n) _ (coord j))
  choose c hc using fun j ↦ Ideal.Quotient.mk_surjective (y j)
  have hnil : IsNilpotent I := ⟨2, hI⟩
  have hyi : IsUnit (y i) :=
    (IsLocalization.Away.algebraMap_isUnit (coord (k := k) (n := n) i)).map φ
  have hci : IsUnit (c i) := by
    rw [← hnil.isUnit_quotient_mk_iff, hc]
    exact hyi
  have hn : IsUnit (n : C) := by
    have h1 : IsUnit (n : k) := isUnit_iff_ne_zero.2 hnk
    simpa using h1.map (algebraMap k C)
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hn.mul (hci.pow (n - 1)))
  -- the value of the equation
  let e : C := ∑ j, c j ^ n
  have he : e ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have h1 := congrArg (fun z ↦ φ (algebraMap _ (Localization.Away (coord (k := k) (n := n) i)) z))
      (sum_coord_pow k M n)
    simp only [map_sum, map_pow, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, hc]
  let δ : C := -(w * e)
  have hδ : δ ∈ I := neg_mem (Ideal.mul_mem_left _ _ he)
  have hδ2 : δ ^ 2 = 0 := by
    have := Ideal.pow_mem_pow hδ 2
    rwa [hI, Ideal.mem_bot] at this
  let c' : Var.{u} M → C := Function.update c i (c i + δ)
  have hc' (j) : Ideal.Quotient.mk I (c' j) = y j := by
    rw [← hc]
    by_cases hj : j = i
    · subst hj
      simp only [c', Function.update_self, map_add]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hδ, add_zero]
    · simp only [c', Function.update_of_ne hj]
  have hsum : ∑ j, c' j ^ n = 0 := by
    have h1 : (c i + δ) ^ n = c i ^ n + (n * c i ^ (n - 1)) * δ := by
      obtain ⟨r, hr⟩ := Polynomial.powAddExpansion (c i) δ n
      rw [hr, hδ2, mul_zero, add_zero]
    have h2 : ∑ j, c' j ^ n = e + (n * c i ^ (n - 1)) * δ := by
      simp only [e]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ n) (Finset.mem_univ i)]
      have h3 : ∑ j ∈ Finset.univ.erase i, c' j ^ n = ∑ j ∈ Finset.univ.erase i, c j ^ n :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [c', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h3]
      simp only [c', Function.update_self]
      rw [h1]
      ring
    rw [h2]
    simp only [δ]
    linear_combination -e * hw
  -- the lift
  let ψ : Coord k M n →ₐ[k] C := Ideal.Quotient.liftₐ _ (aeval c') fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    have h1 : aeval c' (eqn k M n) = 0 := by
      rw [← hsum, eqn, map_sum]
      simp
    rw [map_mul, h1, zero_mul]
  have hψ (j) : ψ (coord j) = c' j := by
    change aeval c' (X j) = c' j
    rw [aeval_X]
  have hunit : ∀ z : Submonoid.powers (coord (k := k) (n := n) i), IsUnit (ψ z) := by
    rintro ⟨_, m, rfl⟩
    change IsUnit (ψ (coord i ^ m))
    rw [map_pow, hψ]
    refine IsUnit.pow _ ?_
    rw [← hnil.isUnit_quotient_mk_iff, hc']
    exact hyi
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers (coord (k := k) (n := n) i)) hunit, ?_⟩
  refine IsLocalization.algHom_ext (Submonoid.powers (coord (k := k) (n := n) i)) ?_
  refine algHom_ext_coord fun j ↦ ?_
  change Ideal.Quotient.mk I (IsLocalization.liftAlgHom _ (algebraMap _ _ (coord j))) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change Ideal.Quotient.mk I (ψ (coord j)) = _
  rw [hψ, hc']
  rfl

open HomogeneousLocalization

/-- The ring of functions on `xᵢ ≠ 0`. -/
abbrev ChartAlg (i : Var.{u} M) : Type u := HomogeneousLocalization.Away (Gr k M n) (coord i)

variable (k n) in
/-- The ring of functions on `xᵢ ≠ 0`, inside the localization of the coordinate ring. -/
def chartVal : ChartAlg (k := k) (n := n) i →ₐ[k] Localization.Away (coord (k := k) (n := n) i) :=
  { (algebraMap (ChartAlg (k := k) (n := n) i) (Localization.Away (coord i))) with
    commutes' := fun r ↦ by
      change (algebraMap k (ChartAlg (k := k) (n := n) i) r).val = _
      rw [Algebra.algebraMap_eq_smul_one, HomogeneousLocalization.val_smul,
        HomogeneousLocalization.val_one, ← Algebra.algebraMap_eq_smul_one] }

lemma chartVal_apply (z : ChartAlg (k := k) (n := n) i) : chartVal k n i z = z.val := rfl

lemma chartVal_injective : Function.Injective (chartVal k n i) :=
  HomogeneousLocalization.val_injective _

variable (k n) in
/-- The function `x_j / x_i`. -/
def ratio (j : Var.{u} M) : ChartAlg (k := k) (n := n) i :=
  HomogeneousLocalization.Away.mk (Gr k M n) (coord_mem i) 1 (coord j) (by
    rw [one_smul]
    exact coord_mem j)

variable (k n) in
/-- The inverse of `xᵢ`. -/
def invCoord : Localization.Away (coord (k := k) (n := n) i) :=
  IsLocalization.mk' (Localization.Away (coord (k := k) (n := n) i)) (1 : Coord k M n)
    (⟨coord i, 1, pow_one _⟩ : Submonoid.powers (coord (k := k) (n := n) i))

lemma coord_mul_invCoord : algebraMap (Coord k M n) (Localization.Away (coord (k := k) (n := n) i))
    (coord i) * invCoord k n i = 1 := by
  rw [invCoord, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
  exact IsLocalization.mk'_self _ _

lemma val_mk_eq (m : ℕ) (b : Coord k M n) (hb : b ∈ Gr k M n (m • 1)) :
    chartVal k n i (HomogeneousLocalization.Away.mk (Gr k M n) (coord_mem i) m b hb) =
      invCoord k n i ^ m * algebraMap (Coord k M n) _ b := by
  rw [chartVal_apply, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq_mul]
  change _ = _ * algebraMap (Coord k M n) (Localization.Away (coord (k := k) (n := n) i))
    (coord i ^ m)
  rw [map_pow, mul_right_comm, ← mul_pow, mul_comm (invCoord k n i), coord_mul_invCoord, one_pow,
    one_mul]

lemma chartVal_ratio (j : Var.{u} M) : chartVal k n i (ratio k n i j) =
    invCoord k n i * algebraMap (Coord k M n) _ (coord j) := by
  rw [ratio, val_mk_eq, pow_one]

lemma chartVal_aeval_ratio (P : MvPolynomial (Var.{u} M) k) {m : ℕ} (hP : P.IsHomogeneous m) :
    chartVal k n i (aeval (ratio k n i) P) =
      invCoord k n i ^ m * algebraMap (Coord k M n) _ (Ideal.Quotient.mk _ P) := by
  have h1 : (chartVal k n i).comp (aeval (ratio k n i)) =
      aeval fun j ↦ invCoord k n i * algebraMap (Coord k M n) _ (coord j) :=
    MvPolynomial.algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X, chartVal_ratio]
  have h2 : (IsScalarTower.toAlgHom k (Coord k M n)
      (Localization.Away (coord (k := k) (n := n) i))).comp (Ideal.Quotient.mkₐ k _) =
      aeval fun j ↦ algebraMap (Coord k M n) _ (coord j) :=
    MvPolynomial.algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, aeval_X]
      rfl
  have h3 := DFunLike.congr_fun h1 P
  rw [AlgHom.comp_apply] at h3
  rw [h3, aeval_mul_of_isHomogeneous hP, ← h2]
  rfl

variable (k n) in
/-- The substitution `x_j ↦ x_j / x_i`. -/
def dehom : Coord k M n →ₐ[k] ChartAlg (k := k) (n := n) i :=
  Ideal.Quotient.liftₐ _ (aeval (ratio k n i)) fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    have h1 : aeval (ratio k n i) (eqn k M n) = 0 := by
      apply chartVal_injective
      rw [chartVal_aeval_ratio i _ (eqn_isHomogeneous k M n), map_zero]
      have h2 : Ideal.Quotient.mk (ideal (eqn k M n) (eqn_isHomogeneous k M n)).toIdeal
          (eqn k M n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [h2, map_zero, mul_zero]
    rw [map_mul, h1, zero_mul]

lemma dehom_mk (P : MvPolynomial (Var.{u} M) k) :
    dehom k n i (Ideal.Quotient.mk _ P) = aeval (ratio k n i) P := rfl

lemma dehom_coord : dehom k n i (coord i) = 1 := by
  apply chartVal_injective
  change chartVal k n i (aeval (ratio k n i) (X i)) = _
  rw [aeval_X, chartVal_ratio, mul_comm, coord_mul_invCoord, map_one]

lemma isUnit_dehom (z : Submonoid.powers (coord (k := k) (n := n) i)) :
    IsUnit (dehom k n i z) := by
  obtain ⟨_, m, rfl⟩ := z
  change IsUnit (dehom k n i (coord i ^ m))
  rw [map_pow, dehom_coord, one_pow]
  exact isUnit_one

variable (k n) in
/-- The retraction of the localization of the coordinate ring onto the functions on `xᵢ ≠ 0`. -/
def retract : Localization.Away (coord (k := k) (n := n) i) →ₐ[k] ChartAlg (k := k) (n := n) i :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (coord (k := k) (n := n) i)) (isUnit_dehom i)

lemma retract_algebraMap (b : Coord k M n) :
    retract k n i (algebraMap (Coord k M n) _ b) = dehom k n i b := by
  rw [retract, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

lemma retract_invCoord : retract k n i (invCoord k n i) = 1 := by
  have h := congrArg (retract k n i) (coord_mul_invCoord (k := k) (n := n) i)
  rwa [map_mul, retract_algebraMap, dehom_coord, one_mul, map_one] at h

lemma retract_chartVal (z : ChartAlg (k := k) (n := n) i) :
    retract k n i (chartVal k n i z) = z := by
  obtain ⟨m, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (coord_mem i) z
  rw [val_mk_eq, map_mul, map_pow, retract_invCoord, one_pow, one_mul, retract_algebraMap]
  apply chartVal_injective
  rw [val_mk_eq]
  obtain ⟨P, hP, rfl⟩ := hb
  change chartVal k n i (aeval (ratio k n i) P) = _
  rw [chartVal_aeval_ratio i P (m := m) (by simpa using mem_grading.mp hP)]
  rfl

include hnk in
theorem formallySmooth_chartAlg : Algebra.FormallySmooth k (ChartAlg (k := k) (n := n) i) := by
  have := formallySmooth_localization hnk i
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective k
    (Localization.Away (coord (k := k) (n := n) i)) I hI (φ.comp (retract k n i))
  refine ⟨ψ.comp (chartVal k n i), AlgHom.ext fun z ↦ ?_⟩
  have h := DFunLike.congr_fun hψ (chartVal k n i z)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, retract_chartVal] at h
  exact h

include hnk in
/-- **The Fermat hypersurface is smooth** if `n` is not zero in `k`. -/
theorem smooth_toSpec : Smooth (toSpec (eqn k M n) (eqn_isHomogeneous k M n)) := by
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) _ (iSup_basicOpen_coord k M n)]
  intro i
  have h1 : Proj.awayι (Gr k M n) (coord i) (coord_mem i) one_pos ≫
      toSpec (eqn k M n) (eqn_isHomogeneous k M n) =
      Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlg (k := k) (n := n) i))) :=
    Proj.awayι_toSpecBase _ _ _
  have h2 : Smooth
      (Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlg (k := k) (n := n) i)))) := by
    have hft : LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlg (k := k) (n := n) i)))) := by
      rw [← h1]
      infer_instance
    have hft' : Algebra.FiniteType k (ChartAlg (k := k) (n := n) i) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
      exact RingHom.finiteType_algebraMap.mp hft
    have hfp : Algebra.FinitePresentation k (ChartAlg (k := k) (n := n) i) :=
      Algebra.FinitePresentation.of_finiteType.mp hft'
    have hs : Algebra.Smooth k (ChartAlg (k := k) (n := n) i) :=
      ⟨formallySmooth_chartAlg hnk i, hfp⟩
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hs)
  have h3 : (Proj.basicOpen (Gr k M n) (coord i)).ι =
      (Proj.basicOpenIsoSpec (Gr k M n) (coord i) (coord_mem i) one_pos).hom ≫
        Proj.awayι (Gr k M n) (coord i) (coord_mem i) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [h3, Category.assoc, h1]
  infer_instance

section Quotient

variable [Fact n.Prime]

/-- The quotient of the Fermat hypersurface by the free action: a smooth proper scheme `V` over `k`
with a finite étale morphism from the hypersurface. -/
theorem exists_quotient (hnk : (n : k) ≠ 0) (hMn : M ≤ n) :
    ∃ (V : Scheme.{u}) (q : hypersurface k M n ⟶ V) (v : V ⟶ Spec (.of k))
      (hTq : ∀ ζ, act k M n ζ ≫ q = q), IsFinite q ∧ Etale q ∧ Surjective q ∧ IsProper v ∧
      Smooth v ∧
      q ≫ v = toSpec (eqn k M n) (eqn_isHomogeneous k M n) ∧
      (∀ U, SectionsAreInvariant (act k M n) q hTq U) ∧ IsQuotient (act k M n) q := by
  obtain ⟨V, q, hTq, haff, hsec⟩ := isAdmissible_act (k := k) (M := M) (n := n)
  have hT := isRightAction_act (k := k) (M := M) (n := n)
  have hq : IsQuotient (act k M n) q := isQuotient_of_sectionsAreInvariant hT fun U _ ↦ hsec U
  let v : V ⟶ Spec (.of k) := hq.desc (toSpec (eqn k M n) (eqn_isHomogeneous k M n)) act_toSpec
  have hv : q ≫ v = toSpec (eqn k M n) (eqn_isHomogeneous k M n) := hq.fac _ act_toSpec
  have hprop : IsProper (q ≫ v) := by
    rw [hv]
    infer_instance
  have hft₀ : LocallyOfFiniteType (q ≫ v) := hprop.toLocallyOfFiniteType
  have hN : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  have hG : Finite (_root_.rootsOfUnity n k) := inferInstance
  have hsec' : ∀ U, IsAffineOpen U → SectionsAreInvariant (act k M n) q hTq U := fun U _ ↦ hsec U
  have hfin : IsFinite q :=
    isFinite_of_locallyOfFiniteType_comp (T := act k M n) (p := q) hT hTq hsec' v
  have hsurj : Surjective q :=
    surjective_of_sectionsAreInvariant (T := act k M n) (p := q) hT hTq hsec'
  have het : Etale q :=
    etale_of_inertiaGroup_eq (T := act k M n) (p := q) hT hTq hsec (act_free hMn)
  have hsm : Smooth (q ≫ v) := by
    rw [hv]
    exact smooth_toSpec hnk
  have hsep : IsSeparated v :=
    (isSeparated_comp_iff (T := act k M n) (p := q) hT hTq hsec' v).1 inferInstance
  obtain ⟨hft, hqc⟩ :=
    locallyOfFiniteType_and_quasiCompact_of_comp (T := act k M n) (p := q) hT hTq hsec' v
  have huc : UniversallyClosed v := UniversallyClosed.of_comp_surjective q v
  exact ⟨V, q, v, hTq, hfin, het, hsurj, {}, Stacks.Smooth.smooth_of_comp_surjective_smooth q v, hv,
    hsec, hq⟩

/-- The quotient `V` of the Fermat hypersurface by the free action is not simply connected: the
hypersurface is a connected covering of `V`, of degree `n`. -/
theorem not_isSimplyConnected_quotient [IsAlgClosed k] (hnk : (n : k) ≠ 0) (hM : 3 ≤ M)
    (hMn : M ≤ n) {V : Scheme.{u}} {q : hypersurface k M n ⟶ V}
    (hTq : ∀ ζ, act k M n ζ ≫ q = q) [IsFinite q]
    [Etale q] : ¬ IsSimplyConnected V := by
  intro hV
  have hn : n.Prime := Fact.out
  have : IsIntegral (hypersurface k M n) := isIntegral_hypersurface hM hn.two_le hnk
  have : NeZero (n : k) := ⟨hnk⟩
  have : Nontrivial (_root_.rootsOfUnity n k) := by
    rw [← Finite.one_lt_card_iff_nontrivial, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    exact hn.one_lt
  have hiso : IsIso q := hV.2 q inferInstance
  obtain ⟨ζ, hζ⟩ := exists_ne (1 : _root_.rootsOfUnity n k)
  have hT : act k M n ζ = 𝟙 _ := by
    rw [← cancel_mono q, hTq, Category.id_comp]
  obtain ⟨x⟩ : Nonempty (hypersurface k M n) := inferInstance
  refine hζ (act_free hMn x ζ ?_)
  change (hypersurface k M n).fromSpecResidueField x ≫ act k M n ζ = _
  rw [hT, Category.comp_id]

/-- **XI.3, Serre's construction of Zariski's example.** Let `k` be algebraically closed, `n` a
prime number that is not zero in `k`, and `3 ≤ M ≤ n`. Let `V'` be the Fermat hypersurface
`x₀ⁿ + ⋯ + x_{M-1}ⁿ = 0`, with the free action `xᵢ ↦ ζⁱ xᵢ` of `μ_n(k)`, and `V = V' / μ_n(k)`. For
`M = 4` and `n ≥ 5` this is the surface of SGA. There are a proper and flat morphism
`f : X ⟶ Spec k[t]` with geometrically connected fibres, with `X` smooth over `k`, and a connected
étale covering `X' ⟶ X`, such that

* the covering has a section over every geometric fibre of `f` where `t` is not zero;
* there is a morphism `V ⟶ X` into the fibre where `t = 0`, over which the covering is `V' ⟶ V`, so
  has no section;
* the covering does not come from a covering of `Spec k[t]`.

So X.1.3, X.1.4 and X.2.4 are false if one replaces "separable" by "flat". The difference from SGA:
SGA takes for `f` a rational function on a blow-up of the surface `V`, so that `X` is a surface and
the base is the projective line. Here `X` has one dimension more than `V`, and the base is the
affine line. -/
theorem serreZariskiExample [IsAlgClosed k] (hnk : (n : k) ≠ 0) (hM : 3 ≤ M) (hMn : M ≤ n) :
    ∃ (V : Scheme.{u}) (q : hypersurface k M n ⟶ V) (v : V ⟶ Spec (.of k)),
      IsFinite q ∧ Etale q ∧ Surjective q ∧ IsProper v ∧ Smooth v ∧
      q ≫ v = toSpec (eqn k M n) (eqn_isHomogeneous k M n) ∧ IsQuotient (act k M n) q ∧
      ∃ (X X' : Scheme.{u}) (f : X ⟶ Spec (.of (Polynomial k))) (c : X' ⟶ X) (j : V ⟶ X)
        (i : hypersurface k M n ⟶ X'),
        IsProper f ∧ Flat f ∧ GeometricallyConnected f ∧ IsFinite c ∧ Etale c ∧ Surjective c ∧
        ConnectedSpace X' ∧
        Smooth (f ≫ ZariskiExample.baseToSpec (k := k) (Polynomial k)) ∧
        (∀ (K : Type u) [Field K] [IsAlgClosed K] (τ : Polynomial k →+* K), τ Polynomial.X ≠ 0 →
          ∃ s : pullback f (Spec.map (CommRingCat.ofHom τ)) ⟶ X', s ≫ c = pullback.fst _ _) ∧
        j ≫ f = v ≫ Spec.map (CommRingCat.ofHom
          ((Polynomial.aeval (0 : k) : Polynomial k →ₐ[k] k) : Polynomial k →+* k)) ∧
        IsPullback i q c j ∧ (¬ ∃ s : V ⟶ X', s ≫ c = j) ∧
        ¬ ∃ (Y' : Scheme.{u}) (y : Y' ⟶ Spec (.of (Polynomial k))) (_ : IsFinite y) (_ : Etale y)
          (φ : X' ≅ pullback y f), φ.hom ≫ pullback.snd _ _ = c := by
  obtain ⟨V, q, v, hTq, hfin, het, hsurj, hprop, hsm, hv, hsec, hq⟩ :=
    exists_quotient (k := k) (M := M) hnk hMn
  have hn : n.Prime := Fact.out
  have : IsIntegral (hypersurface k M n) := isIntegral_hypersurface hM hn.two_le hnk
  have : NeZero (n : k) := ⟨hnk⟩
  have : Nontrivial (_root_.rootsOfUnity n k) := by
    rw [← Finite.one_lt_card_iff_nontrivial, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    exact hn.one_lt
  obtain ⟨X, X', f, c, j, i, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    ZariskiExample.zariskiExample (v := v) isRightAction_act hTq (act_free hMn) hsec hq
  exact ⟨V, q, v, hfin, het, hsurj, hprop, hsm, hv, hq, X, X', f, c, j, i, h1, h2, h3, h4, h5, h6,
    h7, h13 (by rw [hv]; exact smooth_toSpec hnk), h8, h9, h10, h11, h12⟩

end Quotient

end SGA.SGA1.ExposeXI.FermatHypersurface
