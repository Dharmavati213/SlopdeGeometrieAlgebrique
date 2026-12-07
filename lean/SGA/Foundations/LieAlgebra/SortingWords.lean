/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Sorting words in the basis of a Lie algebra

Let `L` be a Lie algebra with a basis `b` whose index set `I` is totally ordered. A word is a list of indices. To sort a word, replace two neighbours
`… i j …` with `j < i` by `… j i … + … [b i, b j] …`. The result is a combination of sorted words, `LieAlgebra.PBW.sort b w`. We prove that it does
not depend on the choices (`sort_swap`). This is Jacobson's proof of the Poincaré–Birkhoff–Witt theorem, which is in the next file.

The measure of a word is its length, and then its number of inversions.
-/

namespace LieAlgebra.PBW

variable {I : Type*} [LinearOrder I]

/-- The number of inversions of a word. -/
def inversions : List I → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + inversions l

lemma inversions_swap (u v : List I) {i j : I} (h : j < i) : inversions (u ++ j :: i :: v) + 1 = inversions (u ++ i :: j :: v) := by
  induction u with
  | nil =>
    have h' : ¬ i < j := not_lt.mpr h.le
    simp only [List.nil_append, inversions, List.countP_cons, h, h', decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
    omega
  | cons a u ih =>
    have hp : (u ++ j :: i :: v).countP (· < a) = (u ++ i :: j :: v).countP (· < a) :=
      List.Perm.countP_eq _ (List.Perm.append_left u (List.Perm.swap i j v))
    simp only [List.cons_append, inversions, hp]
    omega

/-- The order of the induction: first the length, then the number of inversions. -/
def Smaller (w w' : List I) : Prop := w.length < w'.length ∨ w.length = w'.length ∧ inversions w < inversions w'

lemma wellFounded_smaller : WellFounded (Smaller (I := I)) := by
  have h : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) fun w : List I ↦ (w.length, inversions w)) :=
    InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine Subrelation.wf (fun {w w'} hw ↦ ?_) h
  rcases hw with hw | ⟨hw, hw'⟩
  · exact Prod.Lex.left _ _ hw
  · change Prod.Lex _ _ (w.length, inversions w) (w'.length, inversions w')
    rw [hw]
    exact Prod.Lex.right _ hw'

lemma smaller_swap (u v : List I) {i j : I} (h : j < i) : Smaller (u ++ j :: i :: v) (u ++ i :: j :: v) :=
  .inr ⟨by simp, by have := inversions_swap u v h; omega⟩

lemma Smaller.trans {w w' w'' : List I} (h : Smaller w w') (h' : Smaller w' w'') : Smaller w w'' := by
  unfold Smaller at *
  omega

lemma smaller_of_length {w w' : List I} (h : w.length < w'.length) : Smaller w w' := .inl h

/-- A word that is not sorted has two neighbours in the wrong order. -/
lemma exists_swap {w : List I} (h : ¬ w.Pairwise (· ≤ ·)) : ∃ u i j v, w = u ++ i :: j :: v ∧ j < i := by
  induction w with
  | nil => exact absurd List.Pairwise.nil h
  | cons a w ih =>
    by_cases hw : w.Pairwise (· ≤ ·)
    · cases w with
      | nil => exact absurd (List.pairwise_singleton _ _) h
      | cons c w =>
        refine ⟨[], a, c, w, rfl, not_le.mp fun hac ↦ h (List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hw⟩)⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hac
        · exact hac.trans ((List.pairwise_cons.mp hw).1 x hx)
    · obtain ⟨u, i, j, v, rfl, hij⟩ := ih hw
      exact ⟨a :: u, i, j, v, rfl, hij⟩

lemma not_pairwise_of_swap {u v : List I} {i j : I} (h : j < i) : ¬ (u ++ i :: j :: v).Pairwise (· ≤ ·) := fun hp ↦ by
  have := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 j List.mem_cons_self
  exact absurd this (not_le.mpr h)

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis I R L)

open Classical in
/-- The sorting of a word: a combination of sorted words. -/
noncomputable def sort (w : List I) : List I →₀ R :=
  if h : ∃ d : List I × I × I × List I, w = d.1 ++ d.2.1 :: d.2.2.1 :: d.2.2.2 ∧ d.2.2.1 < d.2.1 then
    have _h₁ : Smaller (h.choose.1 ++ h.choose.2.2.1 :: h.choose.2.1 :: h.choose.2.2.2) w := by
      have := smaller_swap h.choose.1 h.choose.2.2.2 h.choose_spec.2
      rwa [← h.choose_spec.1] at this
    have _h₂ (k : I) : Smaller (h.choose.1 ++ k :: h.choose.2.2.2) w := by
      refine smaller_of_length ?_
      conv_rhs => rw [h.choose_spec.1]
      simp
    sort (h.choose.1 ++ h.choose.2.2.1 :: h.choose.2.1 :: h.choose.2.2.2) +
      (b.repr ⁅b h.choose.2.1, b h.choose.2.2.1⁆).sum fun k c ↦ c • sort (h.choose.1 ++ k :: h.choose.2.2.2)
  else Finsupp.single w 1
termination_by wellFounded_smaller.wrap w
decreasing_by
  all_goals first | exact _h₁ | exact _h₂ _

/-- The word `u y v`, sorted, where the middle letter `y` is an element of `L`. -/
noncomputable def sortMid (u v : List I) : L →ₗ[R] List I →₀ R :=
  Finsupp.linearCombination R (fun k ↦ sort b (u ++ k :: v)) ∘ₗ b.repr.toLinearMap

lemma sortMid_basis (u v : List I) (k : I) : sortMid b u v (b k) = sort b (u ++ k :: v) := by
  rw [sortMid, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]

/-- A sorted word. -/
lemma sort_of_sorted {w : List I} (h : w.Pairwise (· ≤ ·)) : sort b w = Finsupp.single w 1 := by
  rw [sort]
  refine dite_eq_right fun ⟨d, hd, hd'⟩ ↦ ?_
  exact not_pairwise_of_swap hd' (hd ▸ h)

/-- The first step of sorting a word, for some pair of neighbours in the wrong order. -/
lemma exists_sort_eq {w : List I} (h : ¬ w.Pairwise (· ≤ ·)) : ∃ u i j v, w = u ++ i :: j :: v ∧ j < i ∧
    sort b w = sort b (u ++ j :: i :: v) + sortMid b u v ⁅b i, b j⁆ := by
  obtain ⟨u, i, j, v, hw, hij⟩ := exists_swap h
  have h' : ∃ d : List I × I × I × List I, w = d.1 ++ d.2.1 :: d.2.2.1 :: d.2.2.2 ∧ d.2.2.1 < d.2.1 := ⟨⟨u, i, j, v⟩, hw, hij⟩
  refine ⟨_, _, _, _, h'.choose_spec.1, h'.choose_spec.2, ?_⟩
  conv_lhs => rw [sort]
  rw [dite_eq_left h']
  rfl

/-- The sorting of `w` can start with any pair of neighbours in the wrong order. -/
def Good (w : List I) : Prop := ∀ u i j v, w = u ++ i :: j :: v → j < i → sort b w = sort b (u ++ j :: i :: v) + sortMid b u v ⁅b i, b j⁆

variable {b}

lemma Good.swap {u v : List I} {i j : I} (h : Good b (u ++ i :: j :: v)) (hij : j < i) :
    sort b (u ++ i :: j :: v) = sort b (u ++ j :: i :: v) + sortMid b u v ⁅b i, b j⁆ := h u i j v rfl hij

/-- The exchange of two neighbours, in any order. -/
lemma swap_of_good {u v : List I} (i j : I) (h : Good b (u ++ i :: j :: v)) (h' : Good b (u ++ j :: i :: v)) :
    sort b (u ++ i :: j :: v) = sort b (u ++ j :: i :: v) + sortMid b u v ⁅b i, b j⁆ := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [h'.swap hij, add_assoc, ← map_add, ← lie_skew (b i) (b j), add_neg_cancel, map_zero, add_zero]
  · rw [lie_self, map_zero, add_zero]
  · exact h.swap hij

/-- The exchange of a letter and of an element of `L`. -/
lemma sortMid_swap {u v : List I} (k : I) (h : ∀ w : List I, w.length = u.length + v.length + 2 → Good b w) (y : L) :
    sortMid b u (k :: v) y = sortMid b (u ++ [k]) v y + sortMid b u v ⁅y, b k⁆ := by
  have e : sortMid b u (k :: v) = sortMid b (u ++ [k]) v - sortMid b u v ∘ₗ (LieModule.toEnd R L L (b k)) := b.ext fun l ↦ by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, sortMid_basis, sortMid_basis, LieModule.toEnd_apply_apply, ← lie_skew, map_neg, sub_neg_eq_add,
      List.append_assoc, List.singleton_append]
    exact swap_of_good l k (h _ (by simp; omega)) (h _ (by simp; omega))
  rw [e, LinearMap.sub_apply, LinearMap.comp_apply, LieModule.toEnd_apply_apply, ← lie_skew, map_neg, sub_neg_eq_add]

/-- Two pairs of neighbours that overlap. -/
lemma overlap {u v : List I} {i j k : I} (hij : j < i) (hjk : k < j) (h : ∀ w, Smaller w (u ++ i :: j :: k :: v) → Good b w) :
    sort b (u ++ j :: i :: k :: v) + sortMid b u (k :: v) ⁅b i, b j⁆ =
      sort b (u ++ i :: k :: j :: v) + sortMid b (u ++ [i]) v ⁅b j, b k⁆ := by
  have hik : k < i := hjk.trans hij
  have s₁ : Smaller (u ++ j :: i :: k :: v) (u ++ i :: j :: k :: v) := smaller_swap u (k :: v) hij
  have s₂ : Smaller (u ++ j :: k :: i :: v) (u ++ j :: i :: k :: v) := by
    have := smaller_swap (u ++ [j]) v hik
    simpa using this
  have s₃ : Smaller (u ++ i :: k :: j :: v) (u ++ i :: j :: k :: v) := by
    have := smaller_swap (u ++ [i]) v hjk
    simpa using this
  have s₄ : Smaller (u ++ k :: i :: j :: v) (u ++ i :: k :: j :: v) := smaller_swap u (j :: v) hik
  have hlen : ∀ w : List I, w.length = u.length + v.length + 2 → Good b w := fun w hw ↦ h w (smaller_of_length (by simp; omega))
  have e₁ : sort b (u ++ j :: i :: k :: v) = sort b (u ++ j :: k :: i :: v) + sortMid b (u ++ [j]) v ⁅b i, b k⁆ := by
    have := (h _ s₁) (u ++ [j]) i k v (by simp) hik
    simpa using this
  have e₂ : sort b (u ++ j :: k :: i :: v) = sort b (u ++ k :: j :: i :: v) + sortMid b u (i :: v) ⁅b j, b k⁆ := (h _ (s₂.trans s₁)).swap hjk
  have e₃ : sort b (u ++ i :: k :: j :: v) = sort b (u ++ k :: i :: j :: v) + sortMid b u (j :: v) ⁅b i, b k⁆ := (h _ s₃).swap hik
  have e₄ : sort b (u ++ k :: i :: j :: v) = sort b (u ++ k :: j :: i :: v) + sortMid b (u ++ [k]) v ⁅b i, b j⁆ := by
    have := (h _ (s₄.trans s₃)) (u ++ [k]) i j v (by simp) hij
    simpa using this
  have f₁ := sortMid_swap k hlen ⁅b i, b j⁆
  have f₂ := sortMid_swap j hlen ⁅b i, b k⁆
  have f₃ := sortMid_swap i hlen ⁅b j, b k⁆
  have jac : sortMid b u v ⁅⁅b i, b j⁆, b k⁆ + sortMid b u v ⁅⁅b j, b k⁆, b i⁆ = sortMid b u v ⁅⁅b i, b k⁆, b j⁆ := by
    rw [← map_add]
    congr 1
    have := lie_jacobi (b i) (b j) (b k)
    rw [← lie_skew (b i) ⁅b j, b k⁆, ← lie_skew (b j) ⁅b k, b i⁆, ← lie_skew (b k) ⁅b i, b j⁆, ← lie_skew (b k) (b i), neg_lie, neg_neg] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  rw [e₁, e₂, e₃, e₄, f₁, f₂, f₃, ← jac]
  abel

/-- Two pairs of neighbours that do not overlap. -/
lemma disjoint {u t v : List I} {i j k l : I} (hij : j < i) (hkl : l < k) (h : ∀ w, Smaller w (u ++ i :: j :: (t ++ k :: l :: v)) → Good b w) :
    sort b (u ++ j :: i :: (t ++ k :: l :: v)) + sortMid b u (t ++ k :: l :: v) ⁅b i, b j⁆ =
      sort b (u ++ i :: j :: (t ++ l :: k :: v)) + sortMid b (u ++ i :: j :: t) v ⁅b k, b l⁆ := by
  have s₁ : Smaller (u ++ j :: i :: (t ++ k :: l :: v)) (u ++ i :: j :: (t ++ k :: l :: v)) := smaller_swap u _ hij
  have s₂ : Smaller (u ++ i :: j :: (t ++ l :: k :: v)) (u ++ i :: j :: (t ++ k :: l :: v)) := by
    have := smaller_swap (u ++ i :: j :: t) v hkl
    simpa using this
  have hlen : ∀ w : List I, w.length = u.length + t.length + v.length + 3 → Good b w := fun w hw ↦ h w (smaller_of_length (by simp; omega))
  have e₁ : sort b (u ++ j :: i :: (t ++ k :: l :: v)) = sort b (u ++ j :: i :: (t ++ l :: k :: v)) + sortMid b (u ++ j :: i :: t) v ⁅b k, b l⁆ := by
    have := (h _ s₁) (u ++ j :: i :: t) k l v (by simp) hkl
    simpa using this
  have e₂ : sort b (u ++ i :: j :: (t ++ l :: k :: v)) = sort b (u ++ j :: i :: (t ++ l :: k :: v)) + sortMid b u (t ++ l :: k :: v) ⁅b i, b j⁆ :=
    (h _ s₂).swap hij
  -- the two elements of `L` at the same time
  let A : L →ₗ[R] L →ₗ[R] List I →₀ R := Finsupp.linearCombination R (fun m ↦ sortMid b (u ++ m :: t) v) ∘ₗ b.repr.toLinearMap
  let A' : L →ₗ[R] L →ₗ[R] List I →₀ R := Finsupp.linearCombination R (fun m ↦ sortMid b u (t ++ m :: v)) ∘ₗ b.repr.toLinearMap
  have hA (m : I) : A (b m) = sortMid b (u ++ m :: t) v := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  have hA' (m : I) : A' (b m) = sortMid b u (t ++ m :: v) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  have hAA : A = A'.flip := b.ext fun m ↦ b.ext fun n ↦ by
    rw [LinearMap.flip_apply, hA, hA', sortMid_basis, sortMid_basis]
    simp
  have e₃ (y : L) : sortMid b u (t ++ k :: l :: v) y = sortMid b u (t ++ l :: k :: v) y + A y ⁅b k, b l⁆ := by
    have e : sortMid b u (t ++ k :: l :: v) = sortMid b u (t ++ l :: k :: v) + A.flip ⁅b k, b l⁆ := b.ext fun m ↦ by
      rw [LinearMap.add_apply, LinearMap.flip_apply, hA, sortMid_basis, sortMid_basis]
      have := swap_of_good (u := u ++ m :: t) (v := v) k l (hlen _ (by simp; omega)) (hlen _ (by simp; omega))
      simpa using this
    rw [e]
    rfl
  have e₄ (z : L) : sortMid b (u ++ i :: j :: t) v z = sortMid b (u ++ j :: i :: t) v z + A' z ⁅b i, b j⁆ := by
    have e : sortMid b (u ++ i :: j :: t) v = sortMid b (u ++ j :: i :: t) v + A'.flip ⁅b i, b j⁆ := b.ext fun m ↦ by
      rw [LinearMap.add_apply, LinearMap.flip_apply, hA', sortMid_basis, sortMid_basis]
      have := swap_of_good (u := u) (v := t ++ m :: v) i j (hlen _ (by simp; omega)) (hlen _ (by simp; omega))
      simpa using this
    rw [e]
    rfl
  rw [e₁, e₂, e₃, e₄, hAA, LinearMap.flip_apply]
  abel

variable (b)

/-- The sorting of a word can start with any pair of neighbours in the wrong order. -/
theorem good (w : List I) : Good b w := by
  refine wellFounded_smaller.induction (C := Good b) w fun w ih ↦ ?_
  · intro u i j v hw hij
    obtain ⟨u₀, i₀, j₀, v₀, hw₀, hij₀, e⟩ := exists_sort_eq b (w := w) (by rw [hw]; exact not_pairwise_of_swap hij)
    rw [e]
    have hww : u ++ i :: j :: v = u₀ ++ i₀ :: j₀ :: v₀ := hw.symm.trans hw₀
    rcases List.append_eq_append_iff.mp hww with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
    · -- the given pair is on the left
      match t, ht with
      | [], ht =>
        simp only [List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        rw [List.append_nil]
      | [a], ht =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        have := overlap (b := b) (u := u) (v := v₀) hij hij₀ fun w' hw' ↦ ih w' (hw ▸ hw')
        rw [this]
        simp
      | a :: c :: t, ht =>
        simp only [List.cons_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        have := disjoint (b := b) (u := u) (t := t) (v := v₀) hij hij₀ fun w' hw' ↦ ih w' (hw ▸ hw')
        rw [this]
        simp
    · match t, ht with
      | [], ht =>
        simp only [List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        rw [List.append_nil]
      | [a], ht =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        have := overlap (b := b) (u := u₀) (v := v) hij₀ hij fun w' hw' ↦ ih w' (hw₀ ▸ hw')
        rw [this]
        simp
      | a :: c :: t, ht =>
        simp only [List.cons_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        have := disjoint (b := b) (u := u₀) (t := t) (v := v) hij₀ hij fun w' hw' ↦ ih w' (hw₀ ▸ hw')
        rw [this]
        simp

/-- The exchange of two neighbours in a word. -/
theorem sort_swap (u v : List I) (i j : I) : sort b (u ++ i :: j :: v) = sort b (u ++ j :: i :: v) + sortMid b u v ⁅b i, b j⁆ :=
  swap_of_good i j (good b _) (good b _)

/-- A property of words holds for all words, if it holds for sorted words, and if it holds for a word whose reductions have it. -/
lemma sort_induction {p : List I → Prop} (h₁ : ∀ w : List I, w.Pairwise (· ≤ ·) → p w)
    (h₂ : ∀ u i j v, j < i → p (u ++ j :: i :: v) → (∀ k, p (u ++ k :: v)) → p (u ++ i :: j :: v)) (w : List I) : p w := by
  refine wellFounded_smaller.induction (C := p) w fun w ih ↦ ?_
  · by_cases hw : w.Pairwise (· ≤ ·)
    · exact h₁ w hw
    · obtain ⟨u, i, j, v, rfl, hij⟩ := exists_swap hw
      exact h₂ u i j v hij (ih _ (smaller_swap u v hij)) fun k ↦ ih _ (smaller_of_length (by simp))

end LieAlgebra.PBW
