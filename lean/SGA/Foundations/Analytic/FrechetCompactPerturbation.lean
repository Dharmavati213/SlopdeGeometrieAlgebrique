/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.UniformSpace.CompactConvergence
import SGA.Foundations.Analytic.FrechetOpenMapping

/-!
# Compact perturbations of surjections between Fréchet spaces

**Theorem (L. Schwartz).** Let `E`, `F` be Fréchet spaces over `ℝ` or `ℂ`, `g : E → F` a surjective
continuous linear map and `f : E → F` a compact operator. Then the range of `f + g` has finite
codimension: there is a finite-dimensional subspace `S` of `F` with `range (f + g) + S = F`
(`ContinuousLinearMap.exists_finiteDimensional_range_add_sup_eq_top`).

The form used for Čech complexes is
`ContinuousLinearMap.finiteDimensional_quotient_range_of_surjective_coprod`: if `r : A → F` is
compact, `d : B → F` is continuous linear and `(a, b) ↦ r a + d b` is surjective, then
`F ⧸ range d` is finite-dimensional.

Here a Fréchet space is a complete, first countable, locally convex topological vector space; the
target only needs to be complete, first countable and Hausdorff. The Banach case is
`ContinuousLinearMap.exists_finiteDimensional_range_sub_sup_eq_top`. The instances at the start of
the file (`Submodule.isUniformAddGroup`, `Submodule.firstCountableTopology`,
`Submodule.locallyConvexSpace_of_isScalarTower`, `ContinuousMap.isUniformAddGroup`) make the
results apply to closed complex subspaces of finite products of spaces `C(X, ℂ)` with the
compact-open topology (completeness of a closed subspace: `IsClosed.completeSpace_coe`).

We follow R. Narasimhan's proof (see arXiv:1606.03155). The key step is
`ContinuousLinearMap.surjective_add_of_isCompact`: if `U` is an open neighbourhood of `0`, `K` is a
compact set containing `-f U` and `2 K ⊆ g U`, then `f + g` is onto. Given `y₀ ∈ K` one builds
`x_j ∈ 2^{-j-1} U` with `y₀ - (f + g) (x_0 + ⋯ + x_{j-1}) ∈ 2^{-j} K`; using a decreasing basis
`W p` of convex neighbourhoods of `0` with `2 W (p + 1) ⊆ W p` and the compactness of `K`, the `x_j`
can moreover be chosen so that their sums over consecutive blocks `[n p, n (p + 1))` lie in `W p`,
which makes the series converge. The theorem follows by applying this to
`E × (t → 𝕜) → F, (x, c) ↦ g x + ∑ c_i y_i`, where the `y_i ∈ t` are the centres of a finite cover
of `K` by translates of `½ g U`.

References: L. Schwartz, *Homomorphismes et applications complètement continues*, C. R. Acad. Sci.
Paris 236 (1953); R. Narasimhan's proof as presented in arXiv:1606.03155; Grauert–Remmert,
*Coherent analytic sheaves*, Ch. 6.
-/

noncomputable section

open Filter Topology Set Function
open scoped Pointwise

/-! ### Instances

So that the theorems apply to closed subspaces of finite products of spaces of continuous functions
with the compact-open topology. -/

section Instances

namespace Submodule

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

instance isUniformAddGroup [UniformSpace E] [IsUniformAddGroup E] (S : Submodule R E) :
    IsUniformAddGroup S :=
  S.toAddSubgroup.isUniformAddGroup

instance firstCountableTopology [TopologicalSpace E] [FirstCountableTopology E]
    (S : Submodule R E) : FirstCountableTopology S :=
  Topology.IsInducing.subtypeVal.firstCountableTopology

/-- A submodule over `𝕜` of a locally convex space over a smaller ring `R` (e.g. a complex
subspace of a real locally convex space) is locally convex over `R`. -/
instance locallyConvexSpace_of_isScalarTower {𝕜 : Type*} [Ring 𝕜] [PartialOrder R] [SMul R 𝕜]
    [Module 𝕜 E] [IsScalarTower R 𝕜 E] [TopologicalSpace E] [LocallyConvexSpace R E]
    (S : Submodule 𝕜 E) : LocallyConvexSpace R S :=
  Topology.IsInducing.locallyConvexSpace (f := S.subtype.restrictScalars R) .subtypeVal

end Submodule

/-- The space of continuous maps into a uniform additive group, with the uniformity of compact
convergence, is a uniform additive group. -/
instance ContinuousMap.isUniformAddGroup {α β : Type*} [TopologicalSpace α] [AddGroup β]
    [UniformSpace β] [IsUniformAddGroup β] : IsUniformAddGroup C(α, β) where
  uniformContinuous_sub := by
    have h := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := α) (β := β)
    refine h.isUniformInducing.uniformContinuous_iff.2 ?_
    exact uniformContinuous_sub.comp (h.uniformContinuous.prodMap h.uniformContinuous)

end Instances

section ConvexBasis

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- A first countable locally convex real topological vector space has a sequence `W p` of open
convex neighbourhoods of `0` that shrink to `0` and satisfy `2 • W (p + 1) ⊆ W p`. -/
theorem LocallyConvexSpace.exists_seq_convex_nhds_zero [FirstCountableTopology E]
    [LocallyConvexSpace ℝ E] :
    ∃ W : ℕ → Set E, (∀ p, IsOpen (W p)) ∧ (∀ p, Convex ℝ (W p)) ∧ (∀ p, (0 : E) ∈ W p) ∧
      (∀ p, ∀ x ∈ W (p + 1), (2 : ℝ) • x ∈ W p) ∧ ∀ N ∈ 𝓝 (0 : E), ∃ p, W p ⊆ N := by
  obtain ⟨b, hb⟩ := (𝓝 (0 : E)).exists_antitone_basis
  have hC : ∀ p, ∃ C : Set E, ((0 : E) ∈ C ∧ IsOpen C ∧ Convex ℝ C) ∧ C ⊆ b p := fun p =>
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 (hb.mem p)
  choose C hC hCb using hC
  let W : ℕ → Set E := fun p =>
    Nat.rec (C 0) (fun p Wp => C (p + 1) ∩ (fun x => (2 : ℝ) • x) ⁻¹' Wp) p
  have hWs : ∀ p, W (p + 1) = C (p + 1) ∩ (fun x => (2 : ℝ) • x) ⁻¹' W p := fun p => rfl
  have hW : ∀ p, IsOpen (W p) ∧ Convex ℝ (W p) ∧ (0 : E) ∈ W p ∧ W p ⊆ C p := by
    intro p
    induction p with
    | zero => exact ⟨(hC 0).2.1, (hC 0).2.2, (hC 0).1, subset_rfl⟩
    | succ p ih =>
      rw [hWs]
      refine ⟨(hC _).2.1.inter (ih.1.preimage (continuous_const_smul _)),
        (hC _).2.2.inter (ih.2.1.linear_preimage ((2 : ℝ) • LinearMap.id)),
        ⟨(hC _).1, by simpa using ih.2.2.1⟩, inter_subset_left⟩
  refine ⟨W, fun p => (hW p).1, fun p => (hW p).2.1, fun p => (hW p).2.2.1, fun p x hx => ?_,
    fun N hN => ?_⟩
  · rw [hWs] at hx
    exact hx.2
  · obtain ⟨p, hp⟩ := hb.mem_iff.1 hN
    exact ⟨p, (hW p).2.2.2.trans ((hCb p).trans hp)⟩

end ConvexBasis

namespace ContinuousLinearMap

section Real

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [FirstCountableTopology E] [CompleteSpace E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F]
  [FirstCountableTopology F] [CompleteSpace F] [T2Space F]

/-- Narasimhan's lemma: let `g : E → F` be a continuous linear surjection between real Fréchet
spaces and `f : E → F` continuous linear. If `U` is an open neighbourhood of `0` and `K` is a
compact set with `-f x ∈ K` for `x ∈ U` and `2 • K ⊆ g '' U`, then `f + g` is surjective. -/
theorem surjective_add_of_isCompact {f g : E →L[ℝ] F} (hg : Surjective g) {U : Set E}
    (hU : IsOpen U) (hU0 : (0 : E) ∈ U) {K : Set F} (hK : IsCompact K)
    (hfK : ∀ x ∈ U, -f x ∈ K) (hKg : ∀ y ∈ K, ∃ x ∈ U, g x = (2 : ℝ) • y) :
    Surjective (f + g) := by
  obtain ⟨W, hWo, hWc, hW0, hW2, hWb⟩ := LocallyConvexSpace.exists_seq_convex_nhds_zero (E := E)
  have hgo : IsOpenMap g := g.isOpenMap_of_firstCountableTopology hg
  -- `2 ^ m • W p` grows with `m`
  have hmono : ∀ p (u : E) {m m' : ℕ}, m ≤ m' → ((2 : ℝ) ^ m)⁻¹ • u ∈ W p →
      ((2 : ℝ) ^ m')⁻¹ • u ∈ W p := by
    intro p u m m' hmm' hu
    have : ((2 : ℝ) ^ m')⁻¹ • u = ((2 : ℝ) ^ (m' - m))⁻¹ • ((2 : ℝ) ^ m)⁻¹ • u := by
      rw [smul_smul, ← mul_inv, ← pow_add, Nat.sub_add_cancel hmm']
    rw [this]
    exact (hWc p).smul_mem_of_zero_mem (hW0 p) hu
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩
  -- for each `p`, `2 • K ⊆ g '' (U ∩ 2 ^ m • W p)` for some `m`
  have hN : ∀ p, ∃ m : ℕ, ∀ y ∈ K, ∃ u ∈ U, ((2 : ℝ) ^ m)⁻¹ • u ∈ W p ∧ g u = (2 : ℝ) • y := by
    intro p
    let c : ℕ → Set F := fun m =>
      (fun y => (2 : ℝ) • y) ⁻¹' (g '' (U ∩ (fun u => ((2 : ℝ) ^ m)⁻¹ • u) ⁻¹' W p))
    have hco : ∀ m, IsOpen (c m) := fun m =>
      (hgo _ (hU.inter ((hWo p).preimage (continuous_const_smul _)))).preimage
        (continuous_const_smul _)
    have hcmono : Monotone c := by
      rintro m m' hmm' y ⟨u, ⟨huU, huW⟩, hu⟩
      exact ⟨u, ⟨huU, hmono p u hmm' huW⟩, hu⟩
    have hcov : K ⊆ ⋃ m, c m := by
      intro y hy
      obtain ⟨u, huU, hu⟩ := hKg y hy
      have hlim : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹ • u) atTop (𝓝 0) := by
        have : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
          simp_rw [← inv_pow]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using this.smul_const u
      obtain ⟨m, hm⟩ := (hlim.eventually ((hWo p).mem_nhds (hW0 p))).exists
      exact mem_iUnion.2 ⟨m, u, ⟨huU, hm⟩, hu⟩
    obtain ⟨m, hm⟩ := hK.elim_directed_cover c hco hcov hcmono.directed_le
    refine ⟨m, fun y hy => ?_⟩
    obtain ⟨u, ⟨huU, huW⟩, hu⟩ := hm hy
    exact ⟨u, huU, huW, hu⟩
  choose N hN using hN
  -- a strictly increasing choice of the exponents
  let n : ℕ → ℕ := fun p => p + ∑ q ∈ Finset.range (p + 1), N q
  have hn : StrictMono n := strictMono_nat_of_lt_succ fun p => by
    simp only [n, Finset.sum_range_succ (n := p + 1)]
    omega
  have hNn : ∀ p, N p ≤ n p := fun p => by
    have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ p)
    simp only [n]
    omega
  have hσ : ∀ p (y : F), ∃ u : E, y ∈ K →
      u ∈ U ∧ ((2 : ℝ) ^ n p)⁻¹ • u ∈ W p ∧ g u = (2 : ℝ) • y := by
    intro p y
    by_cases hy : y ∈ K
    · obtain ⟨u, huU, huW, hu⟩ := hN p y hy
      exact ⟨u, fun _ => ⟨huU, hmono p u (hNn p) huW, hu⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose σ hσ using hσ
  -- the block containing a given step
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → ℕ, ∀ p j, n p ≤ j → j < n (p + 1) → π j = p := by
    classical
    refine ⟨fun j => Nat.findGreatest (fun q => n q ≤ j) j, fun p j hpj hjp => ?_⟩
    have hpj' : p ≤ j := (hn.id_le p).trans hpj
    apply le_antisymm
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : n (Nat.findGreatest (fun q => n q ≤ j) j) ≤ j :=
        Nat.findGreatest_spec (P := fun q => n q ≤ j) hpj' hpj
      have h2 : n (p + 1) ≤ n (Nat.findGreatest (fun q => n q ≤ j) j) :=
        hn.monotone (show p + 1 ≤ _ from hlt)
      omega
    · exact Nat.le_findGreatest hpj' hpj
  -- it suffices to hit every point of `K`
  suffices hK' : ∀ y ∈ K, ∃ z, (f + g) z = y by
    let R := LinearMap.range ((f + g : E →L[ℝ] F) : E →ₗ[ℝ] F)
    have hgU : g '' U ⊆ R := by
      rintro _ ⟨u, huU, rfl⟩
      obtain ⟨z, hz⟩ := hK' _ (hfK u huU)
      refine ⟨u + z, ?_⟩
      simp only [coe_coe, map_add, hz]
      simp
    have hR : R = ⊤ := by
      refine R.eq_top_of_nonempty_interior' ⟨0, interior_mono hgU ?_⟩
      rw [(hgo U hU).interior_eq]
      exact ⟨0, hU0, map_zero g⟩
    intro y
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 (hR ▸ Submodule.mem_top : y ∈ R)
    exact ⟨z, hz⟩
  intro y₀ hy₀
  -- the successive approximations
  let κ : ℕ → F := fun j => Nat.rec y₀ (fun j κj => -f (σ (π j) κj)) j
  have hκs : ∀ j, κ (j + 1) = -f (σ (π j) (κ j)) := fun j => rfl
  have hκK : ∀ j, κ j ∈ K := by
    intro j
    induction j with
    | zero => exact hy₀
    | succ j ih =>
      rw [hκs]
      exact hfK _ (hσ _ _ ih).1
  let u : ℕ → E := fun j => σ (π j) (κ j)
  have hu : ∀ j, u j ∈ U ∧ ((2 : ℝ) ^ n (π j))⁻¹ • u j ∈ W (π j) ∧ g (u j) = (2 : ℝ) • κ j :=
    fun j => hσ _ _ (hκK j)
  have hfu : ∀ j, f (u j) = -κ (j + 1) := fun j => by rw [hκs, neg_neg]
  let x : ℕ → E := fun j => ((2 : ℝ) ^ (j + 1))⁻¹ • u j
  have htele : ∀ J, (f + g) (∑ j ∈ Finset.range J, x j) = y₀ - ((2 : ℝ) ^ J)⁻¹ • κ J := by
    intro J
    induction J with
    | zero => simp [κ]
    | succ J ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      have h1 : (f + g) (x J) = ((2 : ℝ) ^ (J + 1))⁻¹ • (-κ (J + 1) + (2 : ℝ) • κ J) := by
        simp only [x, map_smul, add_apply, smul_add, hfu, (hu J).2.2]
      rw [h1]
      module
  -- the sums over the blocks `[n p, n (p + 1))` lie in `W p`
  let B : ℕ → E := fun p => ∑ j ∈ Finset.Ico (n p) (n (p + 1)), x j
  have hB : ∀ p, B p ∈ W p := by
    intro p
    have := Finset.sum_Ico_mem_of_forall_add_mem
      (V := fun i => (fun z => (2 : ℝ) ^ (i - n p) • z) ⁻¹' W p) (x := x) (k := n p)
      (m := n (p + 1)) ?_ ?_ ?_
    · simpa using this
    · intro i hi a ha b hb
      simp only [Finset.mem_Ico] at hi
      simp only [mem_preimage] at ha hb ⊢
      rw [show i + 1 - n p = (i - n p) + 1 by omega, pow_succ] at ha hb
      have := (hWc p) ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      convert this using 1
      module
    · intro i
      simpa using hW0 p
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hπi := hπ p i hi.1 hi.2
      have h := (hu i).2.1
      rw [hπi] at h
      have hs : (2 : ℝ) ^ (i + 1 - n p) * ((2 : ℝ) ^ (i + 1))⁻¹ = ((2 : ℝ) ^ n p)⁻¹ := by
        rw [← pow_sub_mul_pow (2 : ℝ) (show n p ≤ i + 1 by omega), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
      simp only [mem_preimage, x, smul_smul, hs]
      exact h
  have hWadd : ∀ p, ∀ a ∈ W (p + 1), ∀ b ∈ W (p + 1), a + b ∈ W p := by
    intro p a ha b hb
    have := (hWc p) (hW2 p a ha) (hW2 p b hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert this using 1
    module
  have hBsum : Summable fun p => B (p + 1) :=
    summable_of_mem_of_forall_add_mem hWadd hW0 hWb fun p => hB (p + 1)
  have hpart : ∀ P, ∑ j ∈ Finset.range (n (P + 1)), x j =
      ∑ j ∈ Finset.range (n 1), x j + ∑ p ∈ Finset.range P, B (p + 1) := by
    intro P
    induction P with
    | zero => simp
    | succ P ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih,
        Finset.sum_range_add_sum_Ico _ (hn.monotone (Nat.le_succ _))]
  -- passage to the limit
  let z := ∑ j ∈ Finset.range (n 1), x j + ∑' p, B (p + 1)
  have hlim1 : Tendsto (fun P => (f + g) (∑ j ∈ Finset.range (n (P + 1)), x j)) atTop
      (𝓝 ((f + g) z)) := by
    refine Tendsto.congr (fun P => ?_) (((f + g).continuous.tendsto _).comp
      (tendsto_const_nhds.add hBsum.hasSum.tendsto_sum_nat))
    rw [Function.comp_apply, hpart P]
  have hlim2 : Tendsto (fun P => (f + g) (∑ j ∈ Finset.range (n (P + 1)), x j)) atTop
      (𝓝 y₀) := by
    simp_rw [htele]
    have hm : Tendsto (fun P => n (P + 1)) atTop atTop :=
      hn.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
      simp_rw [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹ • κ m) atTop (𝓝 0) :=
      (hK.isVonNBounded ℝ).smul_tendsto_zero (Eventually.of_forall hκK) h2
    have h3 := (tendsto_const_nhds (x := y₀)).sub (h0.comp hm)
    rw [sub_zero] at h3
    exact h3
  exact ⟨z, tendsto_nhds_unique hlim1 hlim2⟩

end Real

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [FirstCountableTopology E] [CompleteSpace E]
  [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [UniformSpace F]
  [IsUniformAddGroup F] [ContinuousSMul 𝕜 F] [FirstCountableTopology F] [CompleteSpace F]
  [T2Space F]

/-- **L. Schwartz's theorem** for Fréchet spaces: if `g : E → F` is a surjective continuous linear
map from a Fréchet space to a complete metrizable space and `f : E → F` is a compact operator,
there is a finite-dimensional subspace `S` of `F` with `range (f + g) + S = F`. -/
theorem exists_finiteDimensional_range_add_sup_eq_top {f g : E →L[𝕜] F} (hg : Surjective g)
    (hf : IsCompactOperator f) :
    ∃ S : Submodule 𝕜 F, FiniteDimensional 𝕜 S ∧
      LinearMap.range ((f + g : E →L[𝕜] F) : E →ₗ[𝕜] F) ⊔ S = ⊤ := by
  classical
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  obtain ⟨K₀, hK₀, hfK₀⟩ := hf
  set U := interior (f ⁻¹' K₀)
  have hU : IsOpen U := isOpen_interior
  have hU0 : (0 : E) ∈ U := mem_interior_iff_mem_nhds.2 hfK₀
  have hUK : ∀ x ∈ U, f x ∈ K₀ := fun x hx => (interior_subset hx : x ∈ f ⁻¹' K₀)
  have hgo : IsOpenMap g := g.isOpenMap_of_firstCountableTopology hg
  -- a finite cover of `-K₀` by translates of `½ g U`
  have hnhds : ∀ y ∈ -K₀, (fun z => (2 : 𝕜) • (z - y)) ⁻¹' (g '' U) ∈ 𝓝 y := by
    intro y _
    have hc : Continuous fun z : F => (2 : 𝕜) • (z - y) :=
      (continuous_const_smul _).comp (continuous_id.sub continuous_const)
    exact hc.continuousAt.preimage_mem_nhds
      (by simpa using (hgo U hU).mem_nhds ⟨0, hU0, map_zero g⟩)
  obtain ⟨t, htK, hcov⟩ := hK₀.neg.elim_nhds_subcover _ hnhds
  let L : (t → 𝕜) →L[𝕜] F :=
    ⟨Fintype.linearCombination 𝕜 fun i : t => (i : F), LinearMap.continuous_on_pi _⟩
  let G : E × (t → 𝕜) →L[𝕜] F := g.coprod L
  let Φ : E × (t → 𝕜) →L[𝕜] F := f.comp (ContinuousLinearMap.fst 𝕜 E (t → 𝕜))
  have hsurj : Surjective (Φ.restrictScalars ℝ + G.restrictScalars ℝ) := by
    refine surjective_add_of_isCompact (U := U ×ˢ Metric.ball (0 : t → 𝕜) 3) (K := -K₀) ?_
      (hU.prod Metric.isOpen_ball) ⟨hU0, by simp⟩ hK₀.neg ?_ ?_
    · intro y
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨(x, 0), by simp [G]⟩
    · rintro ⟨x, c⟩ ⟨hx, -⟩
      simpa [Φ] using hUK x hx
    · intro y hy
      obtain ⟨i, hit, hi⟩ := mem_iUnion₂.1 (hcov hy)
      obtain ⟨u, huU, hu⟩ := hi
      refine ⟨(u, Pi.single ⟨i, hit⟩ 2), ⟨huU, ?_⟩, ?_⟩
      · simp [Pi.norm_single]
        norm_num
      · change G (u, Pi.single ⟨i, hit⟩ 2) = (2 : ℝ) • y
        simp only [coprod_apply, hu, two_smul, coe_mk', Fintype.linearCombination_apply_single, G,
          L]
        abel
  refine ⟨Submodule.span 𝕜 (t : Set F), inferInstance, eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨⟨x, c⟩, hxc⟩ := hsurj y
  have : y = (f + g) x + L c := by
    rw [← hxc]
    simp [Φ, G]
    abel
  rw [this]
  refine Submodule.add_mem_sup (LinearMap.mem_range_self _ x) ?_
  simp only [L, ContinuousLinearMap.coe_mk', Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span i.2)

/-- **L. Schwartz's theorem**, in the form used for Čech complexes: let `r : A → F` be a compact
operator and `d : B → F` a continuous linear map, with `A`, `B` Fréchet spaces and `F` complete
metrizable. If `(a, b) ↦ r a + d b` is surjective, then `F ⧸ range d` is finite-dimensional. -/
theorem finiteDimensional_quotient_range_of_surjective_coprod {A B : Type*}
    [AddCommGroup A] [Module 𝕜 A] [Module ℝ A] [IsScalarTower ℝ 𝕜 A] [UniformSpace A]
    [IsUniformAddGroup A] [ContinuousSMul 𝕜 A] [FirstCountableTopology A] [CompleteSpace A]
    [LocallyConvexSpace ℝ A]
    [AddCommGroup B] [Module 𝕜 B] [Module ℝ B] [IsScalarTower ℝ 𝕜 B] [UniformSpace B]
    [IsUniformAddGroup B] [ContinuousSMul 𝕜 B] [FirstCountableTopology B] [CompleteSpace B]
    [LocallyConvexSpace ℝ B]
    {r : A →L[𝕜] F} {d : B →L[𝕜] F} (hr : IsCompactOperator r)
    (hrd : Surjective (r.coprod d)) :
    FiniteDimensional 𝕜 (F ⧸ LinearMap.range (d : B →ₗ[𝕜] F)) := by
  have hc : IsCompactOperator (-(r.comp (ContinuousLinearMap.fst 𝕜 A B))) := by
    exact (hr.comp_clm (ContinuousLinearMap.fst 𝕜 A B)).neg
  obtain ⟨S, hS, hsup⟩ := exists_finiteDimensional_range_add_sup_eq_top hrd hc
  have heq : -(r.comp (ContinuousLinearMap.fst 𝕜 A B)) + r.coprod d =
      d.comp (ContinuousLinearMap.snd 𝕜 A B) := by
    ext x <;> simp
  have hrange : LinearMap.range ((d.comp (ContinuousLinearMap.snd 𝕜 A B) : A × B →L[𝕜] F) :
      A × B →ₗ[𝕜] F) = LinearMap.range (d : B →ₗ[𝕜] F) := by
    apply le_antisymm
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact ⟨b, rfl⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨(0, b), rfl⟩
  rw [heq, hrange] at hsup
  refine Module.Finite.of_surjective ((LinearMap.range (d : B →ₗ[𝕜] F)).mkQ ∘ₗ S.subtype)
    fun q => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, ha, s, hs, rfl⟩ :=
    Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : y ∈ LinearMap.range (d : B →ₗ[𝕜] F) ⊔ S)
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  simpa using neg_mem ha

end RCLike

end ContinuousLinearMap
