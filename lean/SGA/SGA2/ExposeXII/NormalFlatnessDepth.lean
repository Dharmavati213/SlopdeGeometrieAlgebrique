/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.PuncturedSpectrumComplete
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.CohenMacaulayRegular

/-!
# SGA 2, Exposé XII, 4.2: depth along a normally flat ideal

Let `A` be a noetherian local ring and `J` a proper ideal along which `A` is normally flat
(`IsNormallyFlat`: `Jⁿ/Jⁿ⁺¹` is flat over `A/J` for every `n`). If `depth A/J ≥ 2`, then
`depth A/Jⁿ⁺¹ ≥ 2` for every `n` (`two_le_depth_quotient_pow`) and `depth A ≥ 2`
(`two_le_depth_of_isNormallyFlat`).

XII.4.2 says more: a sequence of elements of `A` that is regular on `A/J` is regular on every `Jⁿ`
and every `Jⁿ/Jⁿ⁺¹`, so that `depth A ≥ depth A/J`. Only the cases needed for 4.5–4.8 are proved.
-/

universe u

open IsLocalRing

open scoped Pointwise

namespace SGA.SGA2.ExposeXII

variable (A : Type u) [CommRing A] (J : Ideal A)

/-- The graded piece `Jⁿ/Jⁿ⁺¹`, in the form used by `IsNormallyFlat`. -/
abbrev grPiece (n : ℕ) : Type u := ↥(J ^ n) ⧸ J • (⊤ : Submodule A ↥(J ^ n))

/-- An element of `Jⁿ` is zero in `Jⁿ/Jⁿ⁺¹` iff it lies in `Jⁿ⁺¹`. -/
theorem mk_grPiece_eq_zero_iff (n : ℕ) (m : ↥(J ^ n)) :
    (Submodule.Quotient.mk m : grPiece A J n) = 0 ↔ (m : A) ∈ J ^ (n + 1) := by
  rw [Submodule.Quotient.mk_eq_zero]
  have h : Submodule.map (J ^ n).subtype (J • (⊤ : Submodule A ↥(J ^ n))) = J ^ (n + 1) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, pow_succ']
    rfl
  constructor
  · intro hm
    rw [← h]
    exact Submodule.mem_map_of_mem hm
  · intro hm
    rw [← h] at hm
    obtain ⟨m', hm', he⟩ := hm
    rwa [← Subtype.ext he]

/-- The exact sequence `0 → Jⁿ/Jⁿ⁺¹ → A/Jⁿ⁺¹ → A/Jⁿ → 0`. -/
theorem exists_exact_grPiece (n : ℕ) :
    ∃ (f : grPiece A J n →ₗ[A] A ⧸ J ^ (n + 1)) (g : A ⧸ J ^ (n + 1) →ₗ[A] A ⧸ J ^ n),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  have hle : J • (⊤ : Submodule A ↥(J ^ n)) ≤
      Submodule.comap (J ^ n).subtype (J ^ (n + 1) : Submodule A A) := fun m hm ↦
    (mk_grPiece_eq_zero_iff A J n m).mp ((Submodule.Quotient.mk_eq_zero _).mpr hm)
  refine ⟨Submodule.mapQ _ _ (J ^ n).subtype hle,
    Submodule.factor (Ideal.pow_le_pow_right n.le_succ), ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact (mk_grPiece_eq_zero_iff A J n m).mpr hz
  · intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    constructor
    · intro h
      have ha : a ∈ J ^ n := (Submodule.Quotient.mk_eq_zero _).mp h
      exact ⟨Submodule.Quotient.mk ⟨a, ha⟩, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).mpr m.2
  · intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk a, rfl⟩

variable [IsLocalRing A] [IsNoetherianRing A] [Nontrivial (A ⧸ J)]

/-- `Jⁿ/Jⁿ⁺¹` has depth `≥ depth A/J`, for `A` normally flat along `J`. -/
theorem depth_le_depth_grPiece (hflat : IsNormallyFlat A J) (n : ℕ) :
    Module.depth A (maximalIdeal A) (A ⧸ J) ≤ Module.depth A (maximalIdeal A) (grPiece A J n) := by
  have : Module.Flat (A ⧸ J) (grPiece A J n) := hflat n
  have : Module.Finite (A ⧸ J) (grPiece A J n) := Module.Finite.of_restrictScalars_finite A _ _
  have : Module.Free (A ⧸ J) (grPiece A J n) := Module.free_of_flat_of_isLocalRing
  have hs : Function.Surjective (algebraMap A (A ⧸ J)) := Ideal.Quotient.mk_surjective
  rw [Module.depth_eq_depth_map_algebraMap hs (maximalIdeal A) (A ⧸ J),
    Module.depth_eq_depth_map_algebraMap hs (maximalIdeal A) (grPiece A J n)]
  exact AlgebraicGeometry.depth_le_depth_of_free _ _

/-- For `A` normally flat along `J`, `depth A/Jⁿ⁺¹ ≥ depth A/J`. -/
theorem depth_le_depth_quotient_pow (hflat : IsNormallyFlat A J) (n : ℕ) :
    Module.depth A (maximalIdeal A) (A ⧸ J) ≤
      Module.depth A (maximalIdeal A) (A ⧸ J ^ (n + 1)) := by
  induction n with
  | zero =>
    have e : (A ⧸ J) ≃ₗ[A] A ⧸ J ^ (0 + 1) :=
      Submodule.quotEquivOfEq _ _ (by rw [zero_add, pow_one])
    exact (Module.depth_eq_depth_of_linearEquiv _ e).le
  | succ n ih =>
    obtain ⟨f, g, hf, hfg, hg⟩ := exists_exact_grPiece A J (n + 1)
    exact (le_min (depth_le_depth_grPiece A J hflat (n + 1)) ih).trans
      (Module.min_depth_le_depth_of_exact (maximalIdeal A) hfg hf hg).1

omit [Nontrivial (A ⧸ J)] in
/-- Two elements `x, y` of the maximal ideal such that `x` is regular on `A/J` and `y` on
`(A/J)/x`. -/
theorem exists_regular_pair (hdepth : 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J)) :
    ∃ x ∈ maximalIdeal A, ∃ y ∈ maximalIdeal A,
      RingTheory.Sequence.IsWeaklyRegular (A ⧸ J) [x, y] := by
  obtain ⟨x, hx, hreg⟩ := (Module.one_le_depth_iff_exists_isSMulRegular _).mp
    (le_trans (by norm_num) hdepth)
  have h := (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append (maximalIdeal A)
    (A ⧸ J)).1 x hx hreg
  rw [← h] at hdepth
  have h1 : 1 ≤ Module.depth A (maximalIdeal A) (QuotSMulTop x (A ⧸ J)) :=
    (ENat.add_le_add_iff_right (by norm_num)).mp (show (1 : ℕ∞) + 1 ≤ _ + 1 from hdepth)
  obtain ⟨y, hy, hreg'⟩ := (Module.one_le_depth_iff_exists_isSMulRegular _).mp h1
  exact ⟨x, hx, y, hy, by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨hreg, hreg', RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩⟩

omit [IsLocalRing A] [IsNoetherianRing A] [Nontrivial (A ⧸ J)] in
/-- A sequence regular on `A/J` is regular on `Jⁿ/Jⁿ⁺¹`, for `A` normally flat along `J`. -/
theorem isWeaklyRegular_grPiece (hflat : IsNormallyFlat A J) (n : ℕ) {rs : List A}
    (h : RingTheory.Sequence.IsWeaklyRegular (A ⧸ J) rs) :
    RingTheory.Sequence.IsWeaklyRegular (grPiece A J n) rs := by
  have : Module.Flat (A ⧸ J) (grPiece A J n) := hflat n
  have h0 : RingTheory.Sequence.IsWeaklyRegular (A ⧸ J) (rs.map (algebraMap A (A ⧸ J))) :=
    (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (A ⧸ J) (A ⧸ J) rs).mpr h
  have h1 := h0.isWeaklyRegular_lTensor (M₂ := grPiece A J n)
  have h2 := ((TensorProduct.rid (A ⧸ J) (grPiece A J n)).isWeaklyRegular_congr _).mp h1
  exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (A ⧸ J) (grPiece A J n) rs).mp h2

/-- **XII.4.2, the depth of `A`, in the case needed for 4.7**: if `A` is normally flat along `J` and
`depth A/J ≥ 2`, then `depth A ≥ 2`. -/
theorem two_le_depth_of_isNormallyFlat (hflat : IsNormallyFlat A J)
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) (A ⧸ J)) :
    2 ≤ Module.depth A (maximalIdeal A) A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_regular_pair A J hdepth
  have hgr (n : ℕ) := isWeaklyRegular_grPiece A J hflat n hxy
  -- `x m ∈ Jⁿ⁺¹` with `m ∈ Jⁿ` forces `m ∈ Jⁿ⁺¹`
  have hx1 (n : ℕ) (m : A) (hm : m ∈ J ^ n) (h : x * m ∈ J ^ (n + 1)) : m ∈ J ^ (n + 1) := by
    have hreg := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp (hgr n)).1
    refine (mk_grPiece_eq_zero_iff A J n ⟨m, hm⟩).mp (hreg ?_)
    change x • (Submodule.Quotient.mk ⟨m, hm⟩ : grPiece A J n) = x • 0
    rw [smul_zero, ← Submodule.Quotient.mk_smul, mk_grPiece_eq_zero_iff]
    exact h
  have hx2 (n : ℕ) (m : A) (h : x * m ∈ J ^ n) : m ∈ J ^ n := by
    have key : ∀ k ≤ n, m ∈ J ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        exact hx1 k m (ih (by omega)) (Ideal.pow_le_pow_right hk h)
    exact key n le_rfl
  -- `y m ∈ Jⁿ⁺¹ + xA` with `m ∈ Jⁿ + xA` forces `m ∈ Jⁿ⁺¹ + xA`
  have hy1 (n : ℕ) (m : A) (hm : m ∈ J ^ n) (h : y * m ∈ J ^ (n + 1) ⊔ Ideal.span {x}) :
      m ∈ J ^ (n + 1) ⊔ Ideal.span {x} := by
    obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hc : c ∈ J ^ n := hx2 n c (by
      have : x * c = y * m - j := by rw [← hjz]; ring
      rw [this]
      exact sub_mem (Ideal.mul_mem_left _ _ hm) (Ideal.pow_le_pow_right n.le_succ hj))
    have h2 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp (hgr n)).2
    have hreg := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h2).1
    have hzero : y • (Submodule.Quotient.mk (Submodule.Quotient.mk ⟨m, hm⟩) :
        QuotSMulTop x (grPiece A J n)) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨Submodule.Quotient.mk ⟨c, hc⟩, trivial, ?_⟩
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
        ← Submodule.Quotient.mk_sub, mk_grPiece_eq_zero_iff]
      have : x * c - y * m = -j := by rw [← hjz]; ring
      change x * c - y * m ∈ _
      rw [this]
      exact neg_mem hj
    have h0 := hreg (hzero.trans (smul_zero y).symm)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h0
    obtain ⟨w, -, hw⟩ := h0
    obtain ⟨⟨d, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      mk_grPiece_eq_zero_iff] at hw
    have hw' : x * d - m ∈ J ^ (n + 1) := hw
    refine Submodule.mem_sup.mpr ⟨-(x * d - m), neg_mem hw', x * d,
      Ideal.mem_span_singleton'.mpr ⟨d, mul_comm d x⟩, by ring⟩
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  -- `x` is regular on `A`
  have hxreg : IsSMulRegular A x := by
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro m hm
    have h : m ∈ (⨅ n : ℕ, J ^ n) := Submodule.mem_iInf _ |>.mpr fun n ↦
      hx2 n m (by rw [show x * m = 0 from hm]; exact zero_mem _)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ] at h
    simpa using h
  -- `y` is regular on `A/xA`
  have hy2 (m : A) (h : y * m ∈ Ideal.span {x}) (n : ℕ) : m ∈ J ^ n ⊔ Ideal.span {x} := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨j, hj, z, hz, rfl⟩ := Submodule.mem_sup.mp ih
      refine add_mem (hy1 n j hj ?_) (Ideal.mem_sup_right hz)
      have : y * j = y * (j + z) - y * z := by ring
      rw [this]
      exact Ideal.mem_sup_right (sub_mem h (Ideal.mul_mem_left _ _ hz))
  have hxtop : Ideal.span {x} ≠ ⊤ := fun h ↦
    (mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx)) (Ideal.span_singleton_eq_top.mp h)
  have : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hxtop
  have hy3 (m : A) (h : y * m ∈ Ideal.span {x}) : m ∈ Ideal.span {x} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hJ' : J.map (Ideal.Quotient.mk (Ideal.span {x})) ≠ ⊤ := fun htop ↦ by
      have hle : J ≤ maximalIdeal A := le_maximalIdeal hJ
      have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      exact (Ideal.map_mono hle |>.trans_lt (map_maximalIdeal_lt_top _)).ne htop
    have hmem : Ideal.Quotient.mk (Ideal.span {x}) m ∈
        (⨅ n : ℕ, J.map (Ideal.Quotient.mk (Ideal.span {x})) ^ n) := by
      refine Submodule.mem_iInf _ |>.mpr fun n ↦ ?_
      obtain ⟨j, hj, z, hz, rfl⟩ := Submodule.mem_sup.mp (hy2 m h n)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hj
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hJ'] at hmem
    simpa using hmem
  have hyreg : IsSMulRegular (QuotSMulTop x A) y := by
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨c, -, hc⟩ := hz
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
      (hy3 m (Ideal.mem_span_singleton'.mpr ⟨c, (mul_comm c x).trans hc⟩))
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨d, trivial, (mul_comm x d).trans hd⟩
  have h1 : 1 ≤ Module.depth A (maximalIdeal A) (QuotSMulTop x A) :=
    (Module.one_le_depth_iff_exists_isSMulRegular _).mpr ⟨y, hy, hyreg⟩
  rw [← (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append (maximalIdeal A)
    A).1 x hx hxreg]
  exact add_le_add_left h1 1

end SGA.SGA2.ExposeXII
