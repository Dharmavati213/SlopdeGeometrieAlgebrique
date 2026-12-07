/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Artinian.Module
import StacksFrontier.LinearAlgebra.SemilinearFrobeniusFixedPoints

/-!
# SGA 4, Exposé XVII, 5.5.37: `p`-linear maps over a perfect field

Let `k` be a perfect field of characteristic `p`, `V` a finite-dimensional `k`-vector space, and
`F : V → V` a `p`-linear map: `F (a v) = a ^ p F v`. Write `V^S` for the set of `v` with `F v = v`.

5.5.37 says that `V = V₀ + V_n` in exactly one way, where `V₀` is the span of `V^S` (with
`V^S ⊗ k = V₀`), and `F` is nilpotent on `V_n`.

* This is false as printed: `not_exists_fixedPart_add_nilpotentPart`. Take `k = 𝔽₃`, `V = k` and
  `F v = 2 v`. There `V^S = 0`, but `F` is not nilpotent. The same `F` contradicts 5.5.36, with
  `n = 2` and `K = 0`.
* It is true if `k` is algebraically closed: `existsUnique_fixedPart_add_nilpotentPart`. SGA uses
  5.5.36 and 5.5.37 only in this case (5.5.25, 5.5.26).
* For every perfect `k` there is a decomposition with `F` bijective on `V₀`:
  `exists_bijectivePart_add_nilpotentPart`.
-/

open Module

namespace SGA.SGA4.ExposeXVII

/-- XVII 5.5.37 is false as printed. Over `𝔽₃`, with `V = 𝔽₃` and `F v = 2 v`, there is no
decomposition of `V` into the span of the fixed vectors and a part where `F` is nilpotent. -/
theorem not_exists_fixedPart_add_nilpotentPart :
    ∃ F : ZMod 3 →ₛₗ[frobenius (ZMod 3) 3] ZMod 3,
      ¬ ∃ V₀ Vn : Submodule (ZMod 3) (ZMod 3), IsCompl V₀ Vn ∧
        V₀ = Submodule.span (ZMod 3) {v | F v = v} ∧ (∀ v ∈ Vn, F v ∈ Vn) ∧
        ∃ m : ℕ, ∀ v ∈ Vn, F^[m] v = 0 := by
  let F : ZMod 3 →ₛₗ[frobenius (ZMod 3) 3] ZMod 3 :=
    { toFun := fun v => 2 * v
      map_add' := fun v w => mul_add _ _ _
      map_smul' := fun a v => by
        simp only [smul_eq_mul, frobenius_def, ZMod.pow_card]
        ring }
  have hF : ∀ v, F v = 2 * v := fun _ => rfl
  refine ⟨F, ?_⟩
  rintro ⟨V₀, Vn, hc, hV₀, -, m, hm⟩
  have h0 : {v : ZMod 3 | F v = v} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hF]
    revert v
    decide
  have hbot : V₀ = ⊥ := by rw [hV₀, h0, Submodule.span_zero_singleton]
  have htop : Vn = ⊤ := by
    rw [hbot] at hc
    exact bot_sup_eq Vn ▸ hc.sup_eq_top
  have hiter : ∀ n : ℕ, F^[n] 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hF, pow_succ']
  have h1 := hm 1 (by rw [htop]; trivial)
  rw [hiter] at h1
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  exact pow_ne_zero m h2 h1

section Perfect

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {V : Type*} [AddCommGroup V] [Module k V] (F : V →ₛₗ[frobenius k p] V)

/-- `F^[m]` is `p ^ m`-linear. -/
theorem iterate_map_smul (m : ℕ) (a : k) (v : V) : F^[m] (a • v) = a ^ p ^ m • F^[m] v := by
  induction m generalizing a v with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, F.map_smulₛₗ, frobenius_def, ih, ← pow_mul,
      Function.iterate_succ_apply, pow_succ']

theorem iterate_map_add (m : ℕ) (v w : V) : F^[m] (v + w) = F^[m] v + F^[m] w :=
  Function.Semiconj₂.iterate (f := F) (op := (· + ·)) (fun a b => F.map_add a b) m v w

theorem iterate_map_zero' (m : ℕ) : F^[m] (0 : V) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- The kernel of `F^[m]`. -/
def iterKer (m : ℕ) : Submodule k V where
  carrier := {v | F^[m] v = 0}
  add_mem' {v w} hv hw := by
    change F^[m] (v + w) = 0
    rw [iterate_map_add, show F^[m] v = 0 from hv, show F^[m] w = 0 from hw, add_zero]
  zero_mem' := iterate_map_zero' p F m
  smul_mem' a v hv := by
    change F^[m] (a • v) = 0
    rw [iterate_map_smul, show F^[m] v = 0 from hv, smul_zero]

/-- The image of `F^[m]`. It is a subspace since `k` is perfect. -/
def iterRange [PerfectRing k p] (m : ℕ) : Submodule k V where
  carrier := Set.range F^[m]
  add_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, iterate_map_add p F m v w⟩
  zero_mem' := ⟨0, iterate_map_zero' p F m⟩
  smul_mem' := by
    rintro a _ ⟨v, rfl⟩
    obtain ⟨b, rfl⟩ := (bijective_iterateFrobenius (R := k) (p := p) (n := m)).2 a
    exact ⟨b • v, by rw [iterate_map_smul, iterateFrobenius_def]⟩

theorem mem_iterKer {m : ℕ} {v : V} : v ∈ iterKer p F m ↔ F^[m] v = 0 := Iff.rfl

theorem mem_iterRange [PerfectRing k p] {m : ℕ} {v : V} :
    v ∈ iterRange p F m ↔ ∃ w, F^[m] w = v := Iff.rfl

/-- The kernels of `F^[m]` and the images of `F^[m]` do not change from some `n` on. -/
theorem exists_stable [PerfectRing k p] [FiniteDimensional k V] :
    ∃ n : ℕ, (∀ m, n ≤ m → iterKer p F m = iterKer p F n) ∧
      ∀ m, n ≤ m → iterRange p F m = iterRange p F n := by
  let K : ℕ →o Submodule k V := ⟨iterKer p F, monotone_nat_of_le_succ fun m v hv => by
    rw [mem_iterKer, Function.iterate_succ_apply', hv, map_zero]⟩
  let R : ℕ →o (Submodule k V)ᵒᵈ := ⟨fun m => OrderDual.toDual (iterRange p F m),
    monotone_nat_of_le_succ fun m => by
      rintro _ ⟨w, rfl⟩
      exact ⟨F w, (Function.iterate_succ_apply F m w).symm⟩⟩
  have hart : IsArtinian k V := inferInstance
  obtain ⟨a, ha⟩ := WellFoundedGT.monotone_chain_condition K
  obtain ⟨b, hb⟩ := IsArtinian.monotone_stabilizes R
  refine ⟨max a b, fun m hm => ?_, fun m hm => ?_⟩
  · exact (ha m (le_trans (le_max_left _ _) hm)).symm.trans (ha _ (le_max_left _ _))
  · exact (hb m (le_trans (le_max_right _ _) hm)).symm.trans (hb _ (le_max_right _ _))

/-- XVII 5.5.37 for any perfect field, in the form that is true: `V` is the sum of a part where `F`
is bijective and a part where `F` is nilpotent. (SGA says that the first part is spanned by
fixed vectors; that needs `k` algebraically closed.) -/
theorem exists_bijectivePart_add_nilpotentPart [PerfectRing k p] [FiniteDimensional k V] :
    ∃ V₀ Vn : Submodule k V, IsCompl V₀ Vn ∧ (∀ v ∈ V₀, F v ∈ V₀) ∧ (∀ v ∈ Vn, F v ∈ Vn) ∧
      Set.BijOn F V₀ V₀ ∧ ∃ m : ℕ, ∀ v, v ∈ Vn ↔ F^[m] v = 0 := by
  obtain ⟨n, hK, hR⟩ := exists_stable p F
  have hdisj : ∀ v ∈ iterRange p F n, F^[n] v = 0 → v = 0 := by
    rintro _ ⟨w, rfl⟩ hw
    have h1 : w ∈ iterKer p F (n + n) := by
      rw [mem_iterKer, Function.iterate_add_apply]
      exact hw
    rw [hK (n + n) (by omega)] at h1
    exact h1
  have hstab : ∀ v ∈ iterRange p F n, F v ∈ iterRange p F n := by
    rintro _ ⟨w, rfl⟩
    exact ⟨F w, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']⟩
  refine ⟨iterRange p F n, iterKer p F n, IsCompl.of_le ?_ ?_, hstab, ?_, ⟨hstab, ?_, ?_⟩, n,
    fun v => Iff.rfl⟩
  · rintro v ⟨hv, hv'⟩
    exact hdisj v hv hv'
  · intro v _
    have h1 : F^[n] v ∈ iterRange p F (n + n) := by
      rw [hR (n + n) (by omega)]
      exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := h1
    rw [Function.iterate_add_apply] at hw
    have h2 : v - F^[n] w ∈ iterKer p F n := by
      rw [mem_iterKer, sub_eq_add_neg, iterate_map_add]
      have h3 : F^[n] (-F^[n] w) = -F^[n] (F^[n] w) := by
        rw [eq_neg_iff_add_eq_zero, ← iterate_map_add, neg_add_cancel, iterate_map_zero']
      rw [h3, hw, add_neg_cancel]
    have h4 : v = F^[n] w + (v - F^[n] w) := by abel
    rw [h4]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ h2
  · intro v hv
    rw [mem_iterKer, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
      (mem_iterKer p F).1 hv, map_zero]
  · intro v hv w hw hvw
    have h1 : v - w ∈ iterRange p F n := Submodule.sub_mem _ hv hw
    have h2 : F (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have h3 : F^[n + 1] (v - w) = 0 := by
      rw [Function.iterate_succ_apply, h2, iterate_map_zero']
    have h4 : v - w ∈ iterKer p F (n + 1) := h3
    rw [hK (n + 1) (by omega)] at h4
    exact sub_eq_zero.1 (hdisj _ h1 h4)
  · intro v hv
    have h1 : v ∈ iterRange p F (n + 1) := by
      rw [hR (n + 1) (by omega)]
      exact hv
    obtain ⟨w, hw⟩ := h1
    exact ⟨F^[n] w, ⟨w, rfl⟩, by rw [← Function.iterate_succ_apply' F n w, hw]⟩

/-- XVII 5.5.37, corrected: if `k` is algebraically closed, `V` has exactly one decomposition into
the span `V₀` of the fixed vectors of `F` and a part `Vn`, stable under `F`, where `F` is
nilpotent. SGA states this for `k` perfect, where it is false. -/
theorem existsUnique_fixedPart_add_nilpotentPart [IsAlgClosed k] [FiniteDimensional k V] :
    ∃! W : Submodule k V × Submodule k V, IsCompl W.1 W.2 ∧
      W.1 = Submodule.span k {v | F v = v} ∧ (∀ v ∈ W.2, F v ∈ W.2) ∧
      ∃ m : ℕ, ∀ v ∈ W.2, F^[m] v = 0 := by
  have hperf : PerfectRing k p := inferInstance
  obtain ⟨V₀, Vn, hc, h₀, hn, hbij, m, hm⟩ := exists_bijectivePart_add_nilpotentPart p F
  have hσ : iterateFrobenius k p 1 = frobenius k p := by
    ext a
    simp [frobenius_def]
  -- the restriction of `F` to `V₀`
  let T : V₀ →ₛₗ[iterateFrobenius k p 1] V₀ :=
    { toFun := fun v => ⟨F v, h₀ v v.2⟩
      map_add' := fun v w => Subtype.ext (F.map_add v w)
      map_smul' := fun a v => Subtype.ext (by
        rw [hσ]
        exact F.map_smulₛₗ a v) }
  have hT : Function.Injective T := fun v w h =>
    Subtype.ext (hbij.injOn v.2 w.2 (congrArg Subtype.val h))
  obtain ⟨b, hb⟩ := Stacks.Lang.exists_basis_fixed p 1 one_pos T hT
  have hfix : ∀ v, F v = v → v ∈ V₀ := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := v)))
    have hxy : F x - x = y - F y := by
      rw [map_add] at hv
      rw [sub_eq_sub_iff_add_eq_add, hv, add_comm]
    have h1 : y - F y ∈ V₀ := hxy ▸ Submodule.sub_mem _ (h₀ x hx) hx
    have h2 : y - F y ∈ Vn := Submodule.sub_mem _ hy (hn y hy)
    have h3 : y - F y = 0 := Submodule.disjoint_def.1 hc.disjoint _ h1 h2
    have h4 : F y = y := (sub_eq_zero.1 h3).symm
    have h5 : F^[m] y = y := Function.iterate_fixed h4 m
    have h6 : y = 0 := by rw [← h5]; exact (hm y).1 hy
    rw [h6, add_zero]
    exact hx
  have hspan : V₀ = Submodule.span k {v | F v = v} := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 fun v hv => hfix v hv)
    have h1 : (⟨v, hv⟩ : V₀) ∈ Submodule.span k (Set.range b) := by
      rw [b.span_eq]
      trivial
    have h2 := Submodule.mem_map_of_mem (f := V₀.subtype) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact congrArg Subtype.val (hb i)
  refine ⟨(V₀, Vn), ⟨hc, hspan, hn, m, fun v hv => (hm v).1 hv⟩, ?_⟩
  rintro ⟨W₀, Wn⟩ ⟨hc', hspan', hn', m', hm'⟩
  have h0 : W₀ = V₀ := hspan'.trans hspan.symm
  subst h0
  have hle : Wn ≤ Vn := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := v)))
    have hit : ∀ j : ℕ, ∀ z ∈ W₀, F^[j] z ∈ W₀ := by
      intro j
      induction j with
      | zero => exact fun z hz => hz
      | succ j ih =>
        intro z hz
        rw [Function.iterate_succ_apply']
        exact h₀ _ (ih z hz)
    have h1 : F^[m + m'] (x + y) = 0 := by
      rw [Function.iterate_add_apply, hm' _ hv, iterate_map_zero']
    have h2 : F^[m + m'] y = 0 := by
      rw [add_comm, Function.iterate_add_apply, (hm y).1 hy, iterate_map_zero']
    rw [iterate_map_add, h2, add_zero] at h1
    have h3 : x = 0 := by
      have hinj : ∀ j : ℕ, ∀ z ∈ W₀, F^[j] z = 0 → z = 0 := by
        intro j
        induction j with
        | zero => exact fun z _ hz => hz
        | succ j ih =>
          intro z hz h
          rw [Function.iterate_succ_apply'] at h
          refine ih z hz (hbij.injOn (hit j z hz) W₀.zero_mem ?_)
          rw [h, map_zero]
      exact hinj _ x hx h1
    rw [h3, zero_add]
    exact hy
  refine Prod.ext rfl (le_antisymm hle fun v hv => ?_)
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Submodule.mem_sup.1 (hc'.sup_eq_top.ge (Submodule.mem_top (x := v)))
  have h1 : x ∈ Vn := by
    have h2 := Submodule.sub_mem _ hv (hle hy)
    rwa [add_sub_cancel_right] at h2
  have h3 : x = 0 := Submodule.disjoint_def.1 hc.disjoint _ hx h1
  rw [h3, zero_add]
  exact hy

end Perfect

end SGA.SGA4.ExposeXVII
