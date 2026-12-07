/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Subsystems
import SGA.SGA3.ExposeXXI.WeylDuality

/-!
# SGA 3, Exposé XXI, 2.1.2–2.1.6: indivisible roots

A root `α` is indivisible if `α / 2` is not a root.

* 2.1.2: the root data of semisimple rank one, type `A₁` and type `A₁'`.
* 2.1.4: every root is indivisible, or it is twice an indivisible root.
* 2.1.5: a multiple of an indivisible root that is a root is an integral multiple.
* 2.1.6: the indivisible roots form a reduced root datum, with the same Weyl group.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M')

/-- XXI.2.1.3: a root is indivisible if it is not twice a root. -/
def IsIndivisible (i : ι) : Prop := ∀ j, P.root i ≠ (2 : ℤ) • P.root j

variable {P}

/-- XXI.2.1.3, the last remark: the reflections (so the Weyl group) permute the indivisible roots. -/
theorem IsIndivisible.reflectionPerm {j : ι} (hj : IsIndivisible P j) (i : ι) :
    IsIndivisible P (P.reflectionPerm i j) := by
  intro k hk
  refine hj (P.reflectionPerm i k) ?_
  rw [P.root_reflectionPerm, ← map_smul, ← hk, P.root_reflectionPerm, P.reflection_same]

variable (P)

/-- The indivisible roots form a stable set. -/
theorem isStable_indivisible : IsStable P {i | IsIndivisible P i} := fun i _ _ hj ↦ hj.reflectionPerm i

/-- XXI.2.1.6: the root datum of the indivisible roots. -/
def indivisibleDatum : RootDatum {i | IsIndivisible P i} M M' := subDatum _ (isStable_indivisible P)

variable [Finite ι] [Module.Free ℤ M] [Module.Free ℤ M']

variable {P}

lemma not_linearIndependent_of_smul_eq {i j : ι} {a b : ℤ} (hb : b ≠ 0) (h : a • P.root j = b • P.root i) :
    ¬ LinearIndependent ℤ ![P.root i, P.root j] := by
  intro hl
  rw [LinearIndependent.pair_iff] at hl
  exact hb (hl b (-a) (by rw [neg_smul, h, add_neg_cancel])).1

/-- If `α` is indivisible and `β` is a proportional root, then `β` is `α`, `-α`, `2 α` or `-2 α`. -/
theorem IsIndivisible.cases {i j : ι} (hi : IsIndivisible P i) (h : ¬ LinearIndependent ℤ ![P.root i, P.root j]) :
    P.root j = P.root i ∨ P.root j = -P.root i ∨ P.root j = (2 : ℤ) • P.root i ∨ P.root j = (-2 : ℤ) • P.root i := by
  rcases proportional_cases i j h with e | e | e | e | e | e
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl (by rw [e, neg_neg]))
  · exact absurd e (hi j)
  · refine absurd ?_ (hi (P.reflectionPerm j j))
    rw [P.root_reflectionPerm, P.reflection_apply_self, e, neg_smul, smul_neg]
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))

/-- XXI.2.1.5: let `α` be indivisible, and let `β = (b / a) α` be a root. Then `β` is an integral multiple of `α`. -/
theorem IsIndivisible.exists_eq_smul {i j : ι} (hi : IsIndivisible P i) {a b : ℤ} (hb : b ≠ 0)
    (h : a • P.root j = b • P.root i) : ∃ n : ℤ, P.root j = n • P.root i := by
  rcases hi.cases (not_linearIndependent_of_smul_eq hb h) with e | e | e | e
  · exact ⟨1, by rw [e, one_smul]⟩
  · exact ⟨-1, by rw [e, neg_smul, one_smul]⟩
  · exact ⟨2, e⟩
  · exact ⟨-2, e⟩

/-- XXI.2.1.4: a root is indivisible, or it is twice an indivisible root. -/
theorem isIndivisible_or_exists (i : ι) : IsIndivisible P i ∨ ∃ k, IsIndivisible P k ∧ P.root i = (2 : ℤ) • P.root k := by
  by_cases hi : IsIndivisible P i
  · exact Or.inl hi
  · right
    simp only [IsIndivisible, not_forall, not_not] at hi
    obtain ⟨k, hk⟩ := hi
    refine ⟨k, fun l hl ↦ ?_, hk⟩
    -- otherwise `α = 4 γ`
    have h₄ : P.root i = (4 : ℤ) • P.root l := by
      rw [hk, hl, smul_smul]
      norm_num
    have hne := P.ne_zero l
    have hc (m : ℤ) (hm : P.root i = m • P.root l) : m = 4 := by
      have : (m - 4) • P.root l = 0 := by rw [sub_smul, ← hm, ← h₄, sub_self]
      have := (smul_eq_zero.mp this).resolve_right hne
      omega
    have hd (m : ℤ) (hm : P.root l = m • P.root i) : 4 * m = 1 := by
      have : (4 * m - 1) • P.root l = 0 := by
        rw [sub_smul, one_smul, mul_comm, mul_smul, ← h₄, ← hm, sub_self]
      have := (smul_eq_zero.mp this).resolve_right hne
      omega
    rcases proportional_cases i l (not_linearIndependent_of_smul_eq (P := P) (a := 4) (b := 1) one_ne_zero
      (by rw [one_smul, h₄])) with e | e | e | e | e | e
    · exact absurd (hc 1 (by rw [e, one_smul])) (by norm_num)
    · exact absurd (hc (-1) (by rw [e, neg_smul, one_smul])) (by norm_num)
    · exact absurd (hc 2 e) (by norm_num)
    · exact absurd (hc (-2) e) (by norm_num)
    · have := hd 2 e
      omega
    · have := hd (-2) e
      omega

variable (P)

/-- XXI.2.1.6: the root datum of the indivisible roots is reduced. -/
theorem isReduced_indivisibleDatum : (indivisibleDatum P).IsReduced := by
  refine ⟨fun i j hl ↦ ?_⟩
  have hl' : ¬ LinearIndependent ℤ ![P.root i.1, P.root j.1] := hl
  change P.root i.1 = P.root j.1 ∨ P.root i.1 = -P.root j.1
  rcases i.2.cases hl' with e | e | e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, neg_neg])
  · exact absurd e (j.2 i.1)
  · refine absurd ?_ (j.2 (P.reflectionPerm i.1 i.1))
    rw [P.root_reflectionPerm, P.reflection_apply_self, e, neg_smul, smul_neg]

/-- XXI.2.1.6: the Weyl group of the root datum of the indivisible roots is the Weyl group. -/
theorem reflectionGroup_indivisibleDatum : reflectionGroup (indivisibleDatum P) = reflectionGroup P := by
  have hrefl (i : {i | IsIndivisible P i}) : (indivisibleDatum P).reflection i = P.reflection i.1 :=
    LinearEquiv.ext fun x ↦ subDatum_reflection _ (isStable_indivisible P) i x
  rw [reflectionGroup, reflectionGroup]
  congr 1
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, (hrefl i).symm⟩
  · rintro ⟨i, rfl⟩
    rcases isIndivisible_or_exists (P := P) i with hi | ⟨k, hk, e⟩
    · exact ⟨⟨i, hi⟩, hrefl _⟩
    · refine ⟨⟨k, hk⟩, (hrefl _).trans (reflection_eq_of_not_linearIndependent k i ?_)⟩
      exact not_linearIndependent_of_smul_eq (a := 1) (b := 2) two_ne_zero (by rw [one_smul, e])

/-- XXI.2.1.2, on the roots: a root datum of semisimple rank one has the roots `α`, `-α` (type `A₁`), or the roots
`α`, `-α`, `2 α`, `-2 α` (type `A₁'`). -/
theorem range_root_of_semisimpleRank_eq_one [Module.Finite ℤ M] (h : semisimpleRank P = 1) :
    ∃ i, Set.range P.root = {P.root i, -P.root i} ∨
      Set.range P.root = {P.root i, -P.root i, (2 : ℤ) • P.root i, (-2 : ℤ) • P.root i} := by
  have hne : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := (semisimpleRank_eq_zero_iff P).mpr hc
    omega
  obtain ⟨i₀⟩ := hne
  obtain ⟨i, hi⟩ : ∃ i, IsIndivisible P i := by
    rcases isIndivisible_or_exists (P := P) i₀ with h₀ | ⟨k, hk, -⟩
    exacts [⟨i₀, h₀⟩, ⟨k, hk⟩]
  have hdep (j : ι) : ¬ LinearIndependent ℤ ![P.root i, P.root j] := by
    intro hl
    have hmem (a : Fin 2) : ![P.root i, P.root j] a ∈ P.rootSpan ℤ := by
      refine Submodule.subset_span ?_
      fin_cases a
      exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
    have hl' : LinearIndependent ℤ (fun a ↦ (⟨_, hmem a⟩ : P.rootSpan ℤ)) :=
      LinearIndependent.of_comp (P.rootSpan ℤ).subtype hl
    have := hl'.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    have h' : Module.finrank ℤ (P.rootSpan ℤ) = 1 := h
    omega
  have hneg (j : ι) : -P.root j ∈ Set.range P.root :=
    ⟨P.reflectionPerm j j, by rw [P.root_reflectionPerm, P.reflection_apply_self]⟩
  refine ⟨i, ?_⟩
  by_cases h₂ : ∃ j, P.root j = (2 : ℤ) • P.root i
  · right
    obtain ⟨j, hj⟩ := h₂
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨l, rfl⟩
      simpa using hi.cases (hdep l)
    · rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨i, rfl⟩
      · exact hneg i
      · exact ⟨j, hj⟩
      · rw [neg_smul, ← hj]
        exact hneg j
  · left
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨l, rfl⟩
      rcases hi.cases (hdep l) with e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ⟨l, e⟩ h₂
      · refine absurd ⟨P.reflectionPerm l l, ?_⟩ h₂
        rw [P.root_reflectionPerm, P.reflection_apply_self, e, neg_smul, neg_neg]
    · rintro x (rfl | rfl)
      · exact ⟨i, rfl⟩
      · exact hneg i

end SGA.SGA3.ExposeXXI
