/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The open mapping theorem for Fréchet spaces

**Theorem (Banach–Schauder).** A surjective continuous linear map between complete topological
vector spaces whose topologies are first countable (i.e. metrizable), over a nontrivially normed
field, is an open map (`ContinuousLinearMap.isOpenMap_of_firstCountableTopology`). Local convexity
is not needed, so this covers Fréchet spaces and more generally F-spaces. Mathlib proves the
statement for Banach spaces (`ContinuousLinearMap.isOpenMap`).

The proof has the two classical steps.
* By Baire's theorem in the target, the closure of the image of a neighbourhood of `0` is a
  neighbourhood of `0` (`ContinuousLinearMap.closure_image_mem_nhds_zero_of_surjective`).
* By completeness of the source, a continuous additive map with this property maps
  neighbourhoods of `0` to neighbourhoods of `0`
  (`image_mem_nhds_zero_of_closure_image_mem_nhds_zero`): one approximates a point successively,
  using a sequence of neighbourhoods `V n` of `0` with `V (n + 1) + V (n + 1) ⊆ V n`, and the
  series of the corrections converges (`summable_of_mem_of_forall_add_mem`).

Reference: W. Rudin, *Functional analysis*, Theorem 2.11 and Lemma 2.12 (proof of 2.11);
N. Bourbaki, *Espaces vectoriels topologiques*, I, §3, no. 3.
-/

noncomputable section

open Filter Topology Set Function
open scoped Pointwise

section Series

/-- If `V (n + 1) + V (n + 1) ⊆ V n` and `x n ∈ V (n + 1)` for `k ≤ n < m`, and `0` lies in every
`V n`, then `∑ n ∈ Ico k m, x n ∈ V k`. -/
theorem Finset.sum_Ico_mem_of_forall_add_mem {G : Type*} [AddCommMonoid G] {V : ℕ → Set G}
    {x : ℕ → G} {k m : ℕ}
    (hV : ∀ n ∈ Finset.Ico k m, ∀ a ∈ V (n + 1), ∀ b ∈ V (n + 1), a + b ∈ V n)
    (h0 : ∀ n, (0 : G) ∈ V n) (hx : ∀ n ∈ Finset.Ico k m, x n ∈ V (n + 1)) :
    ∑ n ∈ Finset.Ico k m, x n ∈ V k := by
  rcases le_or_gt m k with hmk | hkm
  · rw [Finset.Ico_eq_empty_of_le hmk, Finset.sum_empty]
    exact h0 k
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  clear hkm
  induction d generalizing k with
  | zero => simpa using h0 k
  | succ d ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    refine hV k (by simp) _ (hx k (by simp)) _ ?_
    have := ih (k := k + 1) (fun n hn => hV n (by simp only [Finset.mem_Ico] at hn ⊢; omega))
      (fun n hn => hx n (by simp only [Finset.mem_Ico] at hn ⊢; omega))
    rwa [show k + 1 + d = k + (d + 1) by omega] at this

variable {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]

/-- In a complete uniform additive group, let `V n` be neighbourhoods of `0` shrinking to `0`
with `V (n + 1) + V (n + 1) ⊆ V n`. Then every series with `x n ∈ V (n + 1)` is summable. -/
theorem summable_of_mem_of_forall_add_mem [CompleteSpace G] {V : ℕ → Set G} {x : ℕ → G}
    (hV : ∀ n, ∀ a ∈ V (n + 1), ∀ b ∈ V (n + 1), a + b ∈ V n) (h0 : ∀ n, (0 : G) ∈ V n)
    (hbasis : ∀ N ∈ 𝓝 (0 : G), ∃ n, V n ⊆ N) (hx : ∀ n, x n ∈ V (n + 1)) : Summable x := by
  classical
  refine summable_iff_vanishing.2 fun e he => ?_
  obtain ⟨k, hk⟩ := hbasis e he
  refine ⟨Finset.range k, fun t ht => hk ?_⟩
  have hsub : t ⊆ Finset.Ico k (t.sup id + 1) := by
    intro n hn
    have h1 : n ∉ Finset.range k := Finset.disjoint_left.1 ht hn
    have h2 : n ≤ t.sup id := Finset.le_sup (f := id) hn
    simp only [Finset.mem_range, not_lt] at h1
    simp only [Finset.mem_Ico]
    omega
  have : ∑ n ∈ t, x n = ∑ n ∈ Finset.Ico k (t.sup id + 1), if n ∈ t then x n else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  rw [this]
  refine Finset.sum_Ico_mem_of_forall_add_mem (fun n _ => hV n) h0 fun n _ => ?_
  split_ifs
  exacts [hx n, h0 _]

end Series

section Neighbourhoods

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- In a first countable topological additive group, every neighbourhood `U` of `0` contains the
first term of a sequence of neighbourhoods `V n` of `0` that shrink to `0` and satisfy
`V (n + 1) + V (n + 1) ⊆ V n`. -/
theorem exists_seq_nhds_zero_add_mem [FirstCountableTopology G] {U : Set G}
    (hU : U ∈ 𝓝 (0 : G)) :
    ∃ V : ℕ → Set G, (∀ n, V n ∈ 𝓝 (0 : G)) ∧ V 0 ⊆ U ∧
      (∀ n, ∀ a ∈ V (n + 1), ∀ b ∈ V (n + 1), a + b ∈ V n) ∧
      ∀ N ∈ 𝓝 (0 : G), ∃ n, V n ⊆ N := by
  obtain ⟨b, hb⟩ := (𝓝 (0 : G)).exists_antitone_basis
  have half : ∀ s : Set G, ∃ t : Set G,
      s ∈ 𝓝 (0 : G) → t ∈ 𝓝 (0 : G) ∧ ∀ a ∈ t, ∀ c ∈ t, a + c ∈ s := by
    intro s
    by_cases hs : s ∈ 𝓝 (0 : G)
    · obtain ⟨t, ht, hts⟩ := exists_nhds_zero_half hs
      exact ⟨t, fun _ => ⟨ht, hts⟩⟩
    · exact ⟨∅, fun h => absurd h hs⟩
  choose h hh using half
  let V : ℕ → Set G := fun n => Nat.rec U (fun n Vn => h Vn ∩ b (n + 1)) n
  have hVs : ∀ n, V (n + 1) = h (V n) ∩ b (n + 1) := fun n => rfl
  have hVn : ∀ n, V n ∈ 𝓝 (0 : G) := by
    intro n
    induction n with
    | zero => exact hU
    | succ n ih =>
      rw [hVs]
      exact inter_mem (hh _ ih).1 (hb.mem (n + 1))
  refine ⟨V, hVn, subset_rfl, fun n a ha c hc => ?_, fun N hN => ?_⟩
  · rw [hVs] at ha hc
    exact (hh _ (hVn n)).2 a ha.1 c hc.1
  · obtain ⟨n, hn⟩ := hb.mem_iff.1 hN
    refine ⟨n + 1, ?_⟩
    rw [hVs]
    exact inter_subset_right.trans ((hb.antitone (Nat.le_succ n)).trans hn)

end Neighbourhoods

section AlmostOpen

variable {E F : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- Let `f` be a continuous additive map from a complete first countable uniform additive group to
a Hausdorff topological additive group. If the closure of the image of every neighbourhood of `0`
is a neighbourhood of `0`, then the image of every neighbourhood of `0` is a neighbourhood of `0`.
(Second step of the proof of the open mapping theorem; Rudin, *Functional analysis*, 2.11.) -/
theorem image_mem_nhds_zero_of_closure_image_mem_nhds_zero [CompleteSpace E]
    [FirstCountableTopology E] [T2Space F] {FF : Type*} [FunLike FF E F] [AddMonoidHomClass FF E F]
    {f : FF} (hf : Continuous f) (h : ∀ V ∈ 𝓝 (0 : E), closure (f '' V) ∈ 𝓝 (0 : F))
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) : f '' U ∈ 𝓝 (0 : F) := by
  obtain ⟨U', hU', hU'c, hU'U⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V, hVn, hV0, hVadd, hVb⟩ := exists_seq_nhds_zero_add_mem hU'
  have h0 : ∀ n, (0 : E) ∈ V n := fun n => mem_of_mem_nhds (hVn n)
  have hanti : Antitone V :=
    antitone_nat_of_succ_le fun n a ha => by simpa using hVadd n a ha 0 (h0 _)
  let A : ℕ → Set F := fun n => closure (f '' V (n + 1))
  have hAn : ∀ n, A n ∈ 𝓝 (0 : F) := fun n => h _ (hVn _)
  refine mem_of_superset (hAn 0) fun y hy => ?_
  -- one step of the successive approximation
  have step : ∀ (n : ℕ) (r : F), ∃ x : E, r ∈ A n → x ∈ V (n + 1) ∧ r - f x ∈ A (n + 1) := by
    intro n r
    by_cases hr : r ∈ A n
    · have hmem : {z | r - z ∈ A (n + 1)} ∈ 𝓝 r := by
        have hc : Continuous fun z : F => r - z := continuous_const.sub continuous_id
        exact hc.continuousAt.preimage_mem_nhds (by simpa using hAn (n + 1))
      obtain ⟨_, hz, ⟨x, hx, rfl⟩⟩ := mem_closure_iff_nhds.1 hr _ hmem
      exact ⟨x, fun _ => ⟨hx, hz⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose s hs using step
  let r : ℕ → F := fun n => Nat.rec y (fun n rn => rn - f (s n rn)) n
  have hrs : ∀ n, r (n + 1) = r n - f (s n (r n)) := fun n => rfl
  have hrA : ∀ n, r n ∈ A n := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [hrs]
      exact (hs n (r n) ih).2
  let x : ℕ → E := fun n => s n (r n)
  have hxV : ∀ n, x n ∈ V (n + 1) := fun n => (hs n (r n) (hrA n)).1
  have hrsum : ∀ n, r n = y - f (∑ i ∈ Finset.range n, x i) := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      calc r (n + 1) = r n - f (x n) := hrs n
        _ = _ := by rw [ih, Finset.sum_range_succ, map_add]; abel
  -- the residues tend to zero
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    intro N hN
    obtain ⟨N', hN', hN'c, hN'N⟩ := exists_mem_nhds_isClosed_subset hN
    have hpre : f ⁻¹' N' ∈ 𝓝 (0 : E) :=
      hf.continuousAt.preimage_mem_nhds (by simpa using hN')
    obtain ⟨k, hk⟩ := hVb _ hpre
    refine mem_atTop_sets.2 ⟨k, fun n hn => hN'N ?_⟩
    refine closure_minimal ?_ hN'c (hrA n)
    rintro _ ⟨a, ha, rfl⟩
    exact hk (hanti (by omega) ha)
  -- the series of the corrections converges in `U`
  have hsum : Summable x := summable_of_mem_of_forall_add_mem hVadd h0 hVb hxV
  have hpart : ∀ n, ∑ i ∈ Finset.range n, x i ∈ V 0 := fun n => by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_Ico_mem_of_forall_add_mem (fun n _ => hVadd n) h0 (fun n _ => hxV n)
  have hzU : ∑' i, x i ∈ U :=
    hU'U (hU'c.mem_of_tendsto hsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n => hV0 (hpart n)))
  refine ⟨∑' i, x i, hzU, ?_⟩
  have h1 : Tendsto (fun n => f (∑ i ∈ Finset.range n, x i)) atTop (𝓝 (f (∑' i, x i))) :=
    (hf.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => f (∑ i ∈ Finset.range n, x i)) atTop (𝓝 y) := by
    have : (fun n => f (∑ i ∈ Finset.range n, x i)) = fun n => y - r n := by
      ext n
      rw [hrsum]
      abel
    rw [this]
    simpa using (tendsto_const_nhds (x := y)).sub hr_lim
  exact tendsto_nhds_unique h1 h2

end AlmostOpen

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

/-- If `f` is a continuous linear surjection onto a Baire topological vector space, the closure of
the image of a neighbourhood of `0` is a neighbourhood of `0`. (First step of the proof of the
open mapping theorem; Rudin, *Functional analysis*, 2.11.) -/
theorem closure_image_mem_nhds_zero_of_surjective [BaireSpace F] (f : E →L[𝕜] F)
    (hf : Surjective f) {V : Set E} (hV : V ∈ 𝓝 (0 : E)) : closure (f '' V) ∈ 𝓝 (0 : F) := by
  obtain ⟨W, hW, hWV⟩ := exists_nhds_half_neg hV
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans hc)
  -- every point of `E` lies in some `c ^ n • W`
  have habs : ∀ x : E, ∃ n : ℕ, x ∈ c ^ n • W := by
    intro x
    have hlim : Tendsto (fun n : ℕ => (c ^ n)⁻¹ • x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (c ^ n)⁻¹) atTop (𝓝 0) := by
        simp_rw [← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
      simpa using h1.smul_const x
    obtain ⟨n, hn⟩ := (hlim.eventually hW).exists
    exact ⟨n, (mem_smul_set_iff_inv_smul_mem₀ (pow_ne_zero n hc0) _ _).2 hn⟩
  have hcover : ⋃ n : ℕ, closure (f '' (c ^ n • W)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨n, hn⟩ := habs x
    exact mem_iUnion.2 ⟨n, subset_closure (mem_image_of_mem f hn)⟩
  have : Nonempty F := ⟨0⟩
  obtain ⟨n, y₀, hy₀⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun n => isClosed_closure) hcover
  have hcn : c ^ n ≠ 0 := pow_ne_zero n hc0
  -- `closure (f '' (c ^ n • V))` is a neighbourhood of `0`
  have key : closure (f '' (c ^ n • V)) ∈ 𝓝 (0 : F) := by
    have hmem : (fun z => z + y₀) ⁻¹' interior (closure (f '' (c ^ n • W))) ∈ 𝓝 (0 : F) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using isOpen_interior.mem_nhds hy₀)
    refine mem_of_superset hmem fun z hz => ?_
    have h1 : z + y₀ ∈ closure (f '' (c ^ n • W)) := interior_subset hz
    have h2 : y₀ ∈ closure (f '' (c ^ n • W)) := interior_subset hy₀
    have h3 := map_mem_closure₂ continuous_sub h1 h2 (u := f '' (c ^ n • V)) ?_
    · simpa using h3
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨c ^ n • (a - b), smul_mem_smul_set (hWV a ha b hb), by simp [smul_sub]⟩
  rw [image_smul_set, closure_smul₀' hcn] at key
  exact (set_smul_mem_nhds_zero_iff hcn).1 key

/-- **Open mapping theorem for Fréchet spaces** (Banach–Schauder): a surjective continuous linear
map between complete first countable (that is, metrizable) topological vector spaces over a
nontrivially normed field is an open map. Local convexity is not assumed. -/
theorem isOpenMap_of_firstCountableTopology {E F : Type*} [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] [FirstCountableTopology E]
    [CompleteSpace E] [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul 𝕜 F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
    (f : E →L[𝕜] F) (hf : Surjective f) : IsOpenMap f := by
  have := IsUniformAddGroup.uniformity_countably_generated (α := F)
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.2 (Filter.le_map_iff.2 fun U hU => ?_)
  exact image_mem_nhds_zero_of_closure_image_mem_nhds_zero f.continuous
    (fun V hV => f.closure_image_mem_nhds_zero_of_surjective hf hV) hU

end ContinuousLinearMap
