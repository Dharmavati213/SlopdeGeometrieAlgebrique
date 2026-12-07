/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# SGA 3, Exposé XIV, 2.1: Lie algebras with nilpotent fibres

Let `A` be a ring and `L` a Lie algebra over `A` which is a finitely generated projective module. (SGA: a finitely
presented module.) The following conditions are equivalent (`nilpotent_tfae`):

* all fibres `L ⊗ κ(s)` are nilpotent;
* all `ad(x)` are nilpotent;
* there is an `N` such that all products of `N` endomorphisms `ad(x)` are zero.

SGA reduces to noetherian rings. For projective modules this is not needed: the matrix coefficients of long words in the
`ad(x)` vanish in all residue fields, so they are nilpotent, and finitely many of them generate a nilpotent ideal.
-/

open TensorProduct Module

namespace SGA.SGA3.ExposeXIV

section Field

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

/-- The lower central series of a nilpotent Lie algebra of dimension `n` is zero after `n` steps. -/
theorem lowerCentralSeries_finrank_eq_bot [LieRing.IsNilpotent L] :
    LieModule.lowerCentralSeries K L L (finrank K L) = ⊥ := by
  have hstable (m : ℕ) (h : LieModule.lowerCentralSeries K L L (m + 1) = LieModule.lowerCentralSeries K L L m) (j : ℕ) :
      LieModule.lowerCentralSeries K L L (m + j) = LieModule.lowerCentralSeries K L L m := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, LieModule.lowerCentralSeries_succ, ih, ← LieModule.lowerCentralSeries_succ, h]
  obtain ⟨n, hn⟩ := (LieModule.isNilpotent_iff K L L).mp inferInstance
  have key (m : ℕ) : LieModule.lowerCentralSeries K L L m = ⊥ ∨
      finrank K (LieModule.lowerCentralSeries K L L m).toSubmodule + m ≤ finrank K L := by
    induction m with
    | zero => exact Or.inr (by rw [add_zero]; exact Submodule.finrank_le _)
    | succ m ih =>
      rcases ih with ih | ih
      · left
        rw [LieModule.lowerCentralSeries_succ, ih, LieSubmodule.lie_bot]
      · have hle : LieModule.lowerCentralSeries K L L (m + 1) ≤ LieModule.lowerCentralSeries K L L m :=
          LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ m)
        rcases hle.lt_or_eq with hlt | heq
        · right
          have := Submodule.finrank_lt_finrank_of_lt (show (LieModule.lowerCentralSeries K L L (m + 1)).toSubmodule <
            (LieModule.lowerCentralSeries K L L m).toSubmodule from hlt)
          omega
        · left
          have h₁ := hstable m heq n
          have h₂ : LieModule.lowerCentralSeries K L L (m + n) = ⊥ :=
            le_bot_iff.mp (hn ▸ LieModule.antitone_lowerCentralSeries K L L (Nat.le_add_left n m))
          rw [heq, ← h₁, h₂]
  rcases key (finrank K L) with h | h
  · exact h
  · have : finrank K (LieModule.lowerCentralSeries K L L (finrank K L)).toSubmodule = 0 := by omega
    exact (LieSubmodule.toSubmodule_eq_bot _).mp (Submodule.finrank_eq_zero.mp this)

end Field

variable {A L : Type*} [CommRing A] [LieRing L] [LieAlgebra A L]

/-- The endomorphisms `ad(x)`, as a submodule of the endomorphisms of `L`. -/
def adSpan (A L : Type*) [CommRing A] [LieRing L] [LieAlgebra A L] : Submodule A (End A L) :=
  LinearMap.range (LieAlgebra.ad A L : L →ₗ[A] End A L)

lemma ad_mem_adSpan (x : L) : LieAlgebra.ad A L x ∈ adSpan A L := ⟨x, rfl⟩

/-- All products of `N` endomorphisms `ad(x)` are zero iff the `N`-th power of the submodule `adSpan` is zero. -/
theorem adSpan_pow_eq_bot_iff (N : ℕ) : adSpan A L ^ N = ⊥ ↔
    ∀ l : List L, l.length = N → (l.map (LieAlgebra.ad A L)).prod = 0 := by
  constructor
  · rintro h l rfl
    have hl : (l.map (LieAlgebra.ad A L)).prod ∈ adSpan A L ^ l.length := by
      clear h
      induction l with
      | nil =>
        rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
        exact Submodule.mem_one.mpr ⟨1, map_one _⟩
      | cons x l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact Submodule.mul_mem_mul (ad_mem_adSpan x) ih
    rw [h] at hl
    exact hl
  · intro h
    rw [eq_bot_iff]
    have key (n : ℕ) (w : End A L) (hw : w ∈ adSpan A L ^ n) :
        w ∈ Submodule.span A {v | ∃ l : List L, l.length = n ∧ v = (l.map (LieAlgebra.ad A L)).prod} := by
      induction n generalizing w with
      | zero =>
        rw [pow_zero, Submodule.mem_one] at hw
        obtain ⟨a, rfl⟩ := hw
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl, rfl⟩)
      | succ n ih =>
        rw [pow_succ'] at hw
        refine Submodule.mul_induction_on hw ?_ fun _ _ ↦ Submodule.add_mem _
        rintro _ ⟨x, rfl⟩ v hv
        refine Submodule.span_induction (p := fun v _ ↦ (LieAlgebra.ad A L : L →ₗ[A] End A L) x * v ∈ _) ?_ ?_ ?_ ?_ (ih v hv)
        · rintro _ ⟨l, hl, rfl⟩
          exact Submodule.subset_span ⟨x :: l, by rw [List.length_cons, hl], rfl⟩
        · rw [mul_zero]
          exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          rw [mul_add]
          exact Submodule.add_mem _ ha hb
        · intro a b _ hb
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ _ hb
    intro w hw
    have := key N w hw
    have hz : {v : End A L | ∃ l : List L, l.length = N ∧ v = (l.map (LieAlgebra.ad A L)).prod} ⊆ {0} := by
      rintro _ ⟨l, hl, rfl⟩
      exact h l hl
    have h' := Submodule.span_mono hz this
    rwa [Submodule.span_zero_singleton] at h'

section BaseChange

variable (K : Type*) [Field K] [Algebra A K]

/-- A product of `m` endomorphisms `ad(x)` maps the fibre into the `m`-th step of its lower central series. -/
lemma baseChange_mem_lowerCentralSeries (m : ℕ) {w : End A L} (hw : w ∈ adSpan A L ^ m) (z : K ⊗[A] L) :
    w.baseChange K z ∈ LieModule.lowerCentralSeries K (K ⊗[A] L) (K ⊗[A] L) m := by
  induction m generalizing w z with
  | zero => exact LieSubmodule.mem_top _
  | succ m ih =>
    rw [pow_succ'] at hw
    refine Submodule.mul_induction_on hw ?_ fun a b ha hb ↦ ?_
    · rintro _ ⟨x, rfl⟩ v hv
      have e : (((LieAlgebra.ad A L : L →ₗ[A] End A L) x * v).baseChange K) z = ⁅(1 : K) ⊗ₜ[A] x, v.baseChange K z⁆ := by
        rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_apply]
        induction v.baseChange K z using TensorProduct.induction_on with
        | zero => rw [map_zero, lie_zero]
        | tmul a y =>
          rw [LinearMap.baseChange_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
          rfl
        | add a b ha hb => rw [map_add, lie_add, ha, hb]
      rw [e, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih hv z)
    · rw [LinearMap.baseChange_add, LinearMap.add_apply]
      exact add_mem ha hb

end BaseChange

/-- XIV 2.1, the first implication: if all `ad(x)` are nilpotent, the fibres are nilpotent. -/
theorem isNilpotent_fibre_of_forall_ad [Module.Finite A L] (h : ∀ x : L, IsNilpotent (LieAlgebra.ad A L x))
    (s : Ideal A) [s.IsPrime] : LieRing.IsNilpotent (s.ResidueField ⊗[A] L) := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := s.ResidueField)]
  intro z
  -- up to a nonzero factor, `z` comes from `L`
  have hz : ∃ (c : s.ResidueField) (x : L), c ≠ 0 ∧ c • z = 1 ⊗ₜ[A] x := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul a y =>
      obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ s)) a
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective p
      refine ⟨algebraMap _ _ (q : A ⧸ s), b • y, ?_, ?_⟩
      · rw [Ne, IsFractionRing.to_map_eq_zero_iff]
        exact nonZeroDivisors.ne_zero q.2
      · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hpq, ← hb, ← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def, mul_one]
    | add z z' hz hz' =>
      obtain ⟨c, x, hc, hx⟩ := hz
      obtain ⟨c', x', hc', hx'⟩ := hz'
      -- write `c` and `c'` as quotients
      obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ s)) c
      obtain ⟨⟨p', q'⟩, hpq'⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ s)) c'
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective p'
      obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (q : A ⧸ s)
      obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (q' : A ⧸ s)
      have ab (e : A) : algebraMap A s.ResidueField e = algebraMap (A ⧸ s) s.ResidueField (Ideal.Quotient.mk s e) := by
        rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      have e₁ : c * algebraMap A s.ResidueField d = algebraMap A s.ResidueField b := by
        rw [ab, ab, hd, hb]
        exact hpq
      have e₂ : c' * algebraMap A s.ResidueField d' = algebraMap A s.ResidueField b' := by
        rw [ab, ab, hd', hb']
        exact hpq'
      have nd : algebraMap A s.ResidueField d ≠ 0 := by
        rw [ab, hd, Ne, IsFractionRing.to_map_eq_zero_iff]
        exact nonZeroDivisors.ne_zero q.2
      have nd' : algebraMap A s.ResidueField d' ≠ 0 := by
        rw [ab, hd', Ne, IsFractionRing.to_map_eq_zero_iff]
        exact nonZeroDivisors.ne_zero q'.2
      have nb : algebraMap A s.ResidueField b ≠ 0 := by
        rw [← e₁]
        exact mul_ne_zero hc nd
      have nb' : algebraMap A s.ResidueField b' ≠ 0 := by
        rw [← e₂]
        exact mul_ne_zero hc' nd'
      refine ⟨algebraMap A s.ResidueField (b * b'), (b' * d) • x + (b * d') • x', ?_, ?_⟩
      · rw [map_mul]
        exact mul_ne_zero nb nb'
      · have t (e : A) (y : L) : (1 : s.ResidueField) ⊗ₜ[A] (e • y) = algebraMap A s.ResidueField e • (1 ⊗ₜ[A] y) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [smul_add, TensorProduct.tmul_add, t, t, ← hx, ← hx', smul_smul, smul_smul, map_mul, map_mul, map_mul]
        congr 1
        · congr 1
          rw [← e₁]
          ring
        · congr 1
          rw [← e₂]
          ring
  obtain ⟨c, x, hc, hx⟩ := hz
  have hbc : LieAlgebra.ad s.ResidueField (s.ResidueField ⊗[A] L) (1 ⊗ₜ[A] x) =
      (LieAlgebra.ad A L x).baseChange s.ResidueField := by
    ext y
    simp [LieAlgebra.ExtendScalars.bracket_tmul]
  have h₁ : IsNilpotent (LieAlgebra.ad s.ResidueField (s.ResidueField ⊗[A] L) (c • z)) := by
    rw [hx, hbc]
    exact (h x).map (Module.End.baseChangeHom A s.ResidueField L)
  rw [map_smul] at h₁
  obtain ⟨n, hn⟩ := h₁
  refine ⟨n, ?_⟩
  rw [smul_pow] at hn
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n hc)

/-- XIV 2.1, the main implication, for projective Lie algebras: if all fibres are nilpotent, then there is an `N` such
that all products of `N` endomorphisms `ad(x)` are zero. -/
theorem exists_adSpan_pow_eq_bot [Module.Finite A L] [Module.Projective A L]
    (h : ∀ (s : Ideal A) [s.IsPrime], LieRing.IsNilpotent (s.ResidueField ⊗[A] L)) : ∃ N, adSpan A L ^ N = ⊥ := by
  classical
  obtain ⟨n, p, i, -, -, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective A L
  -- the matrix coefficients of an endomorphism
  let c (a b : Fin n) : End A L →ₗ[A] A :=
    { toFun := fun w ↦ i (w (p (Pi.single a 1))) b
      map_add' := fun v w ↦ by simp
      map_smul' := fun r w ↦ by simp }
  have hp (x : L) : x = ∑ a, i x a • p (Pi.single a 1) := by
    conv_lhs => rw [← LinearMap.id_apply (R := A) x, ← hpi, LinearMap.comp_apply, pi_eq_sum_univ' (i x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
  have hc (w : End A L) (hw : ∀ a b, c a b w = 0) : w = 0 := by
    have h₁ (a) : w (p (Pi.single a 1)) = 0 := by
      rw [hp (w (p (Pi.single a 1)))]
      exact Finset.sum_eq_zero fun b _ ↦ by
        have : i (w (p (Pi.single a 1))) b = 0 := hw a b
        rw [this, zero_smul]
    ext x
    rw [hp x, map_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [map_smul, h₁, smul_zero]
  have hmul (v w : End A L) (a b : Fin n) : c a b (v * w) = ∑ d, c a d w * c d b v := by
    change i (v (w (p (Pi.single a 1)))) b = _
    conv_lhs => rw [hp (w (p (Pi.single a 1)))]
    rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, map_smul]
    rfl
  -- the coefficients of the products of `n` endomorphisms vanish in all residue fields
  have hfib (w : End A L) (hw : w ∈ adSpan A L ^ n) (s : Ideal A) [s.IsPrime] (a b : Fin n) : c a b w ∈ s := by
    have hnil := h s
    have hnt : Nontrivial A :=
      ⟨⟨0, 1, fun e ↦ ‹s.IsPrime›.ne_top ((Ideal.eq_top_iff_one s).mpr (e ▸ s.zero_mem))⟩⟩
    have hrank : finrank s.ResidueField (s.ResidueField ⊗[A] L) ≤ n := by
      have hsurj : Function.Surjective p := fun x ↦ ⟨i x, congr($hpi x)⟩
      have h₁ := LinearMap.finrank_le_finrank_of_surjective (f := p.baseChange s.ResidueField)
        (LinearMap.lTensor_surjective _ hsurj)
      refine h₁.trans ?_
      rw [finrank_baseChange, finrank_fin_fun]
    have hbot : LieModule.lowerCentralSeries s.ResidueField (s.ResidueField ⊗[A] L) (s.ResidueField ⊗[A] L) n = ⊥ :=
      le_bot_iff.mp (lowerCentralSeries_finrank_eq_bot (K := s.ResidueField) (L := s.ResidueField ⊗[A] L) ▸
        LieModule.antitone_lowerCentralSeries _ _ _ hrank)
    have h₀ : w.baseChange s.ResidueField (1 ⊗ₜ[A] p (Pi.single a 1)) = 0 := by
      have := baseChange_mem_lowerCentralSeries s.ResidueField n hw (1 ⊗ₜ[A] p (Pi.single a 1))
      rw [hbot] at this
      exact this
    have h₂ := congrArg (fun z ↦ TensorProduct.rid A s.ResidueField
      (((LinearMap.proj b).comp i).lTensor s.ResidueField z)) h₀
    simp only [LinearMap.baseChange_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h₂
    have h₃ : algebraMap A s.ResidueField (c a b w) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact h₂
    rwa [Ideal.algebraMap_residueField_eq_zero] at h₃
  let I : Ideal A := ⨆ a, ⨆ b, (adSpan A L ^ n).map (c a b)
  have hI {w : End A L} (hw : w ∈ adSpan A L ^ n) (a b : Fin n) : c a b w ∈ I :=
    (le_iSup_of_le a (le_iSup_of_le b le_rfl) : (adSpan A L ^ n).map (c a b) ≤ I) ⟨w, hw, rfl⟩
  have hfg : (adSpan A L ^ n).FG := by
    refine Submodule.FG.pow ?_ n
    rw [adSpan, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := A) (M := L)).map _
  have hIfg : I.FG := Submodule.fg_iSup _ fun a ↦ Submodule.fg_iSup _ fun b ↦ hfg.map _
  have hInil : I ≤ nilradical A := by
    refine iSup_le fun a ↦ iSup_le fun b ↦ ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [nilradical_eq_sInf, Submodule.mem_sInf]
    intro (s : Ideal A) (hs : s.IsPrime)
    exact hfib w hw s a b
  obtain ⟨m, hm⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hIfg).mpr hInil
  have key (m : ℕ) {w : End A L} (hw : w ∈ (adSpan A L ^ n) ^ (m + 1)) (a b : Fin n) : c a b w ∈ I ^ (m + 1) := by
    induction m generalizing w a b with
    | zero =>
      rw [zero_add, pow_one] at hw ⊢
      exact hI hw a b
    | succ m ih =>
      rw [pow_succ] at hw ⊢
      refine Submodule.mul_induction_on hw ?_ fun v w hv hw ↦ by rw [map_add]; exact add_mem hv hw
      intro v hv w hw
      rw [hmul, mul_comm (I ^ (m + 1)) I]
      exact Submodule.sum_mem _ fun d _ ↦ Submodule.mul_mem_mul (hI hw a d) (ih hv d b)
  refine ⟨n * (m + 1), ?_⟩
  rw [pow_mul, eq_bot_iff]
  intro w hw
  refine hc w fun a b ↦ ?_
  have := key m hw a b
  rw [pow_succ, hm, zero_mul] at this
  exact this

/-- XIV 2.1, for a Lie algebra that is a finitely generated projective module (SGA: finitely presented): the fibres are
nilpotent, iff all `ad(x)` are nilpotent, iff all products of `N` endomorphisms `ad(x)` are zero, for some `N`. -/
theorem nilpotent_tfae [Module.Finite A L] [Module.Projective A L] :
    List.TFAE [∀ (s : Ideal A) [s.IsPrime], LieRing.IsNilpotent (s.ResidueField ⊗[A] L),
      ∀ x : L, IsNilpotent (LieAlgebra.ad A L x),
      ∃ N : ℕ, ∀ l : List L, l.length = N → (l.map (LieAlgebra.ad A L)).prod = 0] := by
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨N, hN⟩ := exists_adSpan_pow_eq_bot h
    exact ⟨N, (adSpan_pow_eq_bot_iff N).mp hN⟩
  tfae_have 3 → 2 := by
    rintro ⟨N, hN⟩ x
    refine ⟨N, ?_⟩
    have := hN (List.replicate N x) List.length_replicate
    rwa [List.map_replicate, List.prod_replicate] at this
  tfae_have 2 → 1 := fun h s _ ↦ isNilpotent_fibre_of_forall_ad h s
  tfae_finish

end SGA.SGA3.ExposeXIV
