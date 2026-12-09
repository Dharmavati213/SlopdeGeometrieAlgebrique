/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfaceParameters
import SGA.Foundations.Projective.BertiniDimension
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeFunctionField
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Limits.AffineFromFiniteSurjective

/-!
# Serre's surface: the quotient is a regular surface (SGA 1, XI.3)

SGA blows up the point `a` of Serre's surface `V = F/μ_n`, where `F` is the Fermat surface
`xⁿ + yⁿ + zⁿ + tⁿ = 0`. Stacks' theorems on that blow-up need `V` noetherian, regular, of
dimension two, and the neighbourhood `U` of `a` carrying the parameters `u, v` to be affine.

* `FermatHypersurface.chartAlgEquiv`: the functions on `xᵢ ≠ 0` are `k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)`.
* `FermatHypersurface.topologicalKrullDim_hypersurface`: the Fermat hypersurface in `ℙ^{M-1}` has
  dimension `M - 2`.
* `SerreSurface.quotient_isRegular`: a smooth proper `V` with a finite surjective morphism from the
  Fermat surface is noetherian, regular, integral, of dimension `2`.
* `SerreSurface.isAffineOpen_of_isFinite`: the image of an affine open under a finite surjective
  morphism, when it is the full preimage of its image, is affine (Chevalley, Stacks 01ZT).
* `SerreSurface.exists_affine_parameters`: the parameters `u, v` of `exists_parameters` live on an
  affine open `U`.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

namespace SGA.SGA1.ExposeXI.FermatHypersurface

open ProjHypersurface (toSpec)

section Chart

variable {k : Type u} [Field k] {M n : ℕ} (i : Var.{u} M)

variable (k n) in
/-- The equation `1 + ∑_{j ≠ i} x_jⁿ` of the Fermat hypersurface on `xᵢ ≠ 0`. -/
def chartEqn : MvPolynomial {j : Var.{u} M // j ≠ i} k := 1 + ∑ j, X j ^ n

variable (k n) in
/-- The ring `k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)`. -/
abbrev ChartQuot : Type u := MvPolynomial {j : Var.{u} M // j ≠ i} k ⧸ Ideal.span {chartEqn k n i}

lemma dehom_coord_eq (j : Var.{u} M) : dehom k n i (coord j) = ratio k n i j := by
  change aeval (ratio k n i) (X j) = _
  rw [aeval_X]

lemma ratio_self : ratio k n i i = 1 := by
  rw [← dehom_coord_eq, dehom_coord]

lemma sum_ratio_pow : 1 + ∑ j : {j : Var.{u} M // j ≠ i}, ratio k n i j.1 ^ n = 0 := by
  classical
  have h1 := congrArg (dehom k n i) (sum_coord_pow (k := k) (M := M) (n := n))
  rw [map_sum, map_zero, Fintype.sum_eq_add_sum_subtype_ne _ i] at h1
  simp only [map_pow, dehom_coord_eq] at h1
  rwa [ratio_self, one_pow] at h1

variable (k n) in
/-- The map `k[x_j, j ≠ i]/(1 + ∑ x_jⁿ) ⟶ Γ(xᵢ ≠ 0)`, `x_j ↦ x_j/xᵢ`. -/
def chartOfQuot : ChartQuot k n i →ₐ[k] ChartAlg (k := k) (n := n) i :=
  Ideal.Quotient.liftₐ _ (aeval fun j ↦ ratio k n i j.1) fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    rw [map_mul, chartEqn, map_add, map_one, map_sum]
    simp only [map_pow, aeval_X]
    rw [sum_ratio_pow, zero_mul]

variable (k n) in
/-- The point of `k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)` given by `xᵢ = 1`. -/
def quotCoords (j : Var.{u} M) : ChartQuot k n i :=
  if h : j = i then 1 else Ideal.Quotient.mk _ (X ⟨j, h⟩)

lemma quotCoords_self : quotCoords k n i i = 1 := by simp [quotCoords]

lemma quotCoords_of_ne {j : Var.{u} M} (h : j ≠ i) :
    quotCoords k n i j = Ideal.Quotient.mk _ (X ⟨j, h⟩) := by simp [quotCoords, h]

variable (k n) in
/-- The map `Coord ⟶ k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)` setting `xᵢ = 1`. -/
def coordToQuot : Coord k M n →ₐ[k] ChartQuot k n i :=
  Ideal.Quotient.liftₐ _ (aeval (quotCoords k n i)) fun P hP ↦ by
    classical
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    have h1 : aeval (quotCoords k n i) (eqn k M n) = 0 := by
      rw [eqn, map_sum, Fintype.sum_eq_add_sum_subtype_ne _ i]
      simp only [map_pow, aeval_X, quotCoords_self, one_pow]
      have h2 : Ideal.Quotient.mk (Ideal.span {chartEqn k n i}) (chartEqn k n i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [chartEqn, map_add, map_one, map_sum] at h2
      simp only [map_pow] at h2
      refine Eq.trans ?_ h2
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [quotCoords_of_ne i j.2]; rfl
    rw [map_mul, h1, zero_mul]

lemma coordToQuot_coord (j : Var.{u} M) : coordToQuot k n i (coord j) = quotCoords k n i j := by
  change aeval (quotCoords k n i) (X j) = _
  rw [aeval_X]

lemma isUnit_coordToQuot (z : Submonoid.powers (coord (k := k) (n := n) i)) :
    IsUnit (coordToQuot k n i z) := by
  obtain ⟨_, m, rfl⟩ := z
  change IsUnit (coordToQuot k n i (coord i ^ m))
  rw [map_pow, coordToQuot_coord, quotCoords_self, one_pow]
  exact isUnit_one

variable (k n) in
/-- The localization `Coord[1/xᵢ] ⟶ k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)`. -/
def locToQuot : Localization.Away (coord (k := k) (n := n) i) →ₐ[k] ChartQuot k n i :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (coord (k := k) (n := n) i))
    (isUnit_coordToQuot i)

lemma locToQuot_algebraMap (b : Coord k M n) :
    locToQuot k n i (algebraMap (Coord k M n) _ b) = coordToQuot k n i b := by
  rw [locToQuot, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

lemma locToQuot_invCoord : locToQuot k n i (invCoord k n i) = 1 := by
  have h := congrArg (locToQuot k n i) (coord_mul_invCoord (k := k) (n := n) i)
  rwa [map_mul, locToQuot_algebraMap, coordToQuot_coord, quotCoords_self, one_mul,
    map_one] at h

variable (k n) in
/-- The map `Γ(xᵢ ≠ 0) ⟶ k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)`. -/
def quotOfChart : ChartAlg (k := k) (n := n) i →ₐ[k] ChartQuot k n i :=
  (locToQuot k n i).comp (chartVal k n i)

lemma chartOfQuot_comp_locToQuot :
    (chartOfQuot k n i).comp (locToQuot k n i) = retract k n i := by
  refine IsLocalization.algHom_ext (Submonoid.powers (coord (k := k) (n := n) i)) ?_
  refine algHom_ext_coord fun j ↦ ?_
  change chartOfQuot k n i (locToQuot k n i (algebraMap _ _ (coord j))) =
    retract k n i (algebraMap _ _ (coord j))
  rw [locToQuot_algebraMap, retract_algebraMap, coordToQuot_coord]
  by_cases h : j = i
  · subst h
    rw [quotCoords_self, map_one, dehom_coord]
  · rw [quotCoords_of_ne i h, dehom_coord_eq]
    change aeval (fun j ↦ ratio k n i j.1) (X (⟨j, h⟩ : {j : Var.{u} M // j ≠ i})) = _
    rw [aeval_X]

variable (k n) in
/-- **The functions on `xᵢ ≠ 0`.** The ring of functions on the chart `xᵢ ≠ 0` of the Fermat
hypersurface `∑ xⱼⁿ = 0` is `k[x_j, j ≠ i]/(1 + ∑ x_jⁿ)`. -/
def chartAlgEquiv : ChartQuot k n i ≃ₐ[k] ChartAlg (k := k) (n := n) i :=
  AlgEquiv.ofAlgHom (chartOfQuot k n i) (quotOfChart k n i)
    (AlgHom.ext fun z ↦ by
      change ((chartOfQuot k n i).comp (locToQuot k n i)) (chartVal k n i z) = z
      rw [chartOfQuot_comp_locToQuot, retract_chartVal])
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j ↦ by
      change quotOfChart k n i (aeval (fun j ↦ ratio k n i j.1) (X j)) = _
      rw [aeval_X, quotOfChart, AlgHom.comp_apply, chartVal_ratio, map_mul,
        locToQuot_invCoord, one_mul, locToQuot_algebraMap, coordToQuot_coord,
        quotCoords_of_ne i j.2]
      rfl))

lemma coeff_chartEqn {j₀ : {j : Var.{u} M // j ≠ i}} (hn : n ≠ 0) :
    coeff (Finsupp.single j₀ n) (chartEqn k n i) = 1 := by
  classical
  have h0 : Finsupp.single j₀ n ≠ 0 := Finsupp.single_ne_zero.mpr hn
  rw [chartEqn, coeff_add, coeff_one, coeff_sum, Finset.sum_eq_single j₀]
  · simp [coeff_X_pow, h0.symm]
  · intro j _ hj
    simp [coeff_X_pow, Finsupp.single_left_inj hn, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma chartEqn_ne_zero_and_not_isUnit (hM : 2 ≤ M) (hn : n ≠ 0) :
    chartEqn k n i ≠ 0 ∧ ¬ IsUnit (chartEqn k n i) := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j : Var.{u} M, j ≠ i := by
    by_cases h : i = ⟨⟨0, by omega⟩⟩
    · exact ⟨⟨⟨1, by omega⟩⟩, by rw [h]; simp⟩
    · exact ⟨⟨⟨0, by omega⟩⟩, Ne.symm h⟩
  have hc := coeff_chartEqn (k := k) i (j₀ := ⟨j₀, hj₀⟩) hn
  have h0 : Finsupp.single (⟨j₀, hj₀⟩ : {j : Var.{u} M // j ≠ i}) n ≠ 0 :=
    Finsupp.single_ne_zero.mpr hn
  refine ⟨fun h ↦ by simp [h] at hc, fun h ↦ ?_⟩
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp h
  simp [hr, coeff_C, h0.symm] at hc

/-- The functions on the chart `xᵢ ≠ 0` of the Fermat hypersurface in `ℙ^{M-1}` form a ring of
dimension `M - 2`. -/
theorem ringKrullDim_chartAlg (hM : 2 ≤ M) (hn : n ≠ 0) :
    ringKrullDim (ChartAlg (k := k) (n := n) i) = ((M - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  rw [← ringKrullDim_eq_of_ringEquiv (chartAlgEquiv k n i).toRingEquiv]
  obtain ⟨h0, hu⟩ := chartEqn_ne_zero_and_not_isUnit (k := k) i hM hn
  refine Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton k _ ?_ _ h0 hu
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_ulift, Fintype.card_fin]
  omega

/-- **The dimension of the Fermat hypersurface.** Over an algebraically closed field, if `n ≥ 2`
is not zero in `k`, the hypersurface `∑ xⱼⁿ = 0` in `ℙ^{M-1}`, `M ≥ 3`, has dimension `M - 2`. -/
theorem topologicalKrullDim_hypersurface [IsAlgClosed k] (hM : 3 ≤ M) (hn : 2 ≤ n)
    (hnk : (n : k) ≠ 0) :
    topologicalKrullDim (hypersurface k M n) = ((M - 2 : ℕ) : WithBot ℕ∞) := by
  have := isIntegral_hypersurface (k := k) hM hn hnk
  let i : Var.{u} M := ⟨⟨0, by omega⟩⟩
  let e := Proj.basicOpenIsoSpec (Gr k M n) (coord i) (coord_mem i) one_pos
  have hdim : topologicalKrullDim (Proj.basicOpen (Gr k M n) (coord i)) =
      ringKrullDim (ChartAlg (k := k) (n := n) i) := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  have hR := ringKrullDim_chartAlg (k := k) (n := n) i (by omega) (by omega)
  have hne : ((Proj.basicOpen (Gr k M n) (coord i) : (hypersurface k M n).Opens) :
      Set (hypersurface k M n)).Nonempty := by
    have : Nontrivial (ChartAlg (k := k) (n := n) i) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      rw [ringKrullDim_eq_bot_of_subsingleton] at hR
      exact WithBot.bot_ne_coe hR
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum (ChartAlg (k := k) (n := n) i)) := inferInstance
    exact ⟨(e.inv p).1, (e.inv p).2⟩
  have hLFT : LocallyOfFiniteType (toSpec (eqn k M n) (eqn_isHomogeneous k M n)) := inferInstance
  rw [← topologicalKrullDim_opens_eq_of_isIntegral (toSpec (eqn k M n) (eqn_isHomogeneous k M n))
    _ hne, hdim, hR]

end Chart

end SGA.SGA1.ExposeXI.FermatHypersurface

namespace SGA.SGA1.ExposeXI.SerreSurface

open FermatHypersurface ExposeV

/-- A scheme proper over a field is noetherian. -/
lemma isNoetherian_of_isProper {k : Type u} [Field k] {V : Scheme.{u}} (v : V ⟶ Spec (.of k))
    [IsProper v] : IsNoetherian V where
  __ := LocallyOfFiniteType.isLocallyNoetherian v
  __ := QuasiCompact.compactSpace_of_compactSpace v

/-- **Chevalley's theorem for an open (Stacks 01ZT).** Let `f : X ⟶ Y` be finite and surjective, and
`U` an open of `Y` whose preimage is affine. Then `U` is affine. -/
theorem isAffineOpen_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Surjective f]
    {U : Y.Opens} (hU : IsAffineOpen (f ⁻¹ᵁ U)) : IsAffineOpen U := by
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hU
  have : IsFinite (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U
  have : Surjective (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U
  exact Stacks.AffineFromFiniteSurjective.isAffine_of_finite_surjective (f ∣_ U)

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {V : Scheme.{u}}
  {q : hypersurface k 4 n ⟶ V}

/-- **XI.3: Serre's surface is a regular surface.** Let `k` be algebraically closed, `n ≥ 2` not
zero in `k`, and `q : F ⟶ V` a finite surjective morphism from the Fermat surface
`xⁿ + yⁿ + zⁿ + tⁿ = 0` to a scheme `V` that is smooth and proper over `k` (for instance the
quotient `V = F/μ_n` of `exists_quotient`). Then `V` is noetherian, regular, integral, and of
dimension `2`.

SGA uses this without comment ("the surface `X = X'/G`"). -/
theorem quotient_isRegular (v : V ⟶ Spec (.of k)) (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) [IsFinite q]
    [Surjective q] [IsProper v] [Smooth v] :
    IsNoetherian V ∧ IsRegular V ∧ IsIntegral V ∧ topologicalKrullDim V = 2 := by
  have : IsIntegral (hypersurface k 4 n) := isIntegral_hypersurface (by norm_num) hn hnk
  have hreg := isRegular_of_smooth_over_field v
  have : IrreducibleSpace V := q.surjective.irreducibleSpace q.continuous
  refine ⟨isNoetherian_of_isProper v, hreg, isIntegral_of_isRegular hreg, ?_⟩
  have h1 := Scheme.Hom.topologicalKrullDim_le_of_isIntegralHom q
  have h2 := topologicalKrullDim_le_of_surjective_of_isClosedMap q q.surjective q.isClosedMap
  have h3 := topologicalKrullDim_hypersurface (k := k) (M := 4) (by norm_num) hn hnk
  rw [h3] at h1 h2
  exact (le_antisymm h2 h1).trans (by norm_num)

variable [NeZero n] [NeZero (n : k)] (hTq : ∀ ζ, act k 4 n ζ ≫ q = q) [IsFinite q]
  (hsec : ∀ U, SectionsAreInvariant (act k 4 n) q hTq U)

include hsec in
/-- **XI.3, the parameters at `a`, on an affine open.** This is `exists_parameters` with one more
conclusion: the open `U` is affine. It is the image of the affine open `z t ≠ 0` of `F`, and
`q` is finite and surjective, so Chevalley's theorem applies. -/
theorem exists_affine_parameters :
    ∃ (a : V) (U : V.Opens) (hUW : q ⁻¹ᵁ U = chartW k n) (u v e : Γ(V, U)),
      IsAffineOpen U ∧ a ∈ U ∧ IsClosed ({a} : Set V) ∧ (∀ p, p ∈ baseLocus k n ↔ q p = a) ∧
      q.appLE U (chartW k n) hUW.ge u = fu ∧ q.appLE U (chartW k n) hUW.ge v = fv ∧
      q.appLE U (chartW k n) hUW.ge e = fe ∧ IsUnit e ∧
      ∀ s : Γ(V, U), s ∈ Ideal.span {u, v} ↔ a ∉ V.basicOpen s := by
  obtain ⟨a, U, hUW, u, v, e, h⟩ := exists_parameters hTq hsec
  have hsurj := (surjective_and_orbit_of_sectionsAreInvariant isRightAction_act (hTp := hTq)
    (fun U _ ↦ hsec U)).1
  have : Surjective q := ⟨hsurj⟩
  refine ⟨a, U, hUW, u, v, e, isAffineOpen_of_isFinite q ?_, h⟩
  rw [hUW]
  exact Proj.isAffineOpen_basicOpen (Gr k 4 n) (coord vz * coord vt)
    (SetLike.GradedMul.mul_mem (coord_mem vz) (coord_mem vt)) two_pos

end SGA.SGA1.ExposeXI.SerreSurface
