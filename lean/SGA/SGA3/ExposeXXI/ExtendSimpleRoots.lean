/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import SGA.SGA3.ExposeXXI.ClosedSets

/-!
# SGA 3, Exposé XXI, 3.4.8, 3.5.4, 3.5.6: extending systems of simple roots

* 3.4.8: the sets `R ∩ V'`, for a subspace `V'`, are the sets `R_Δ'` (`eq_rootsOf_iff`), and simple roots of `R ∩ V'` extend to simple roots of `R`
  (`exists_base_extending`).
* 3.5.4: `exists_base_two_roots`. 3.5.6: `exists_linearOrder`.
-/

open Set

open scoped TensorProduct

namespace SGA.SGA3.ExposeXXI

section Denominators

variable {N : Type*} [AddCommGroup N]

/-- If `1 ⊗ x` is a rational combination of elements `1 ⊗ y`, for `y` in `S`, then a nonzero multiple of `x` is an integral combination of elements of
`S`. -/
lemma exists_zsmul_mem_span [Module.Free ℤ N] {S : Set N} {x : N}
    (h : (1 : ℚ) ⊗ₜ[ℤ] x ∈ Submodule.span ℚ ((fun y : N ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' S)) : ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ S := by
  have key : ∀ z ∈ Submodule.span ℚ ((fun y : N ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' S), ∃ n : ℤ, n ≠ 0 ∧ ∃ y ∈ Submodule.span ℤ S, n • z = (1 : ℚ) ⊗ₜ[ℤ] y := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨1, one_ne_zero, y, Submodule.subset_span hy, one_smul _ _⟩
    | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by rw [smul_zero, TensorProduct.tmul_zero]⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨n, hn, y, hy, e⟩ := hz
      obtain ⟨n', hn', y', hy', e'⟩ := hz'
      refine ⟨n * n', mul_ne_zero hn hn', n' • y + n • y', add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hy'), ?_⟩
      rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← e, ← e', smul_smul, smul_smul, mul_comm n' n]
    | smul q z _ hz =>
      obtain ⟨n, hn, y, hy, e⟩ := hz
      refine ⟨q.den * n, mul_ne_zero (by exact_mod_cast q.den_nz) hn, q.num • y, Submodule.smul_mem _ _ hy, ?_⟩
      rw [TensorProduct.tmul_smul, ← e, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ q.num, ← Int.cast_smul_eq_zsmul ℚ n, smul_smul,
        smul_smul]
      congr 1
      push_cast
      rw [mul_assoc, mul_comm (n : ℚ) q, ← mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
  obtain ⟨n, hn, y, hy, e⟩ := key _ h
  refine ⟨n, hn, ?_⟩
  have e' : n • x = y := RootPairing.one_tmul_injective ℤ N ℚ ((TensorProduct.tmul_smul n (1 : ℚ) x).trans e)
  rwa [e']

lemma one_tmul_mem_span {S : Set N} {x : N} (h : x ∈ Submodule.span ℤ S) :
    (1 : ℚ) ⊗ₜ[ℤ] x ∈ Submodule.span ℚ ((fun y : N ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' S) := by
  have hle : Submodule.span ℤ S ≤ ((Submodule.span ℚ ((fun y : N ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' S)).restrictScalars ℤ).comap (TensorProduct.mk ℤ ℚ N 1) := by
    rw [Submodule.span_le]
    exact fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩
  exact hle h

end Denominators

variable {ι M M' : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Extend

omit [Finite ι] in
lemma isClosedSet_of_additive {K : Type*} [AddCommGroup K] (f : M →+ K) : IsClosedSet P {i | f (P.root i) = 0} := fun i j k hi hj hk ↦ by
  change f _ = 0
  rw [hk, map_add, show f (P.root i) = 0 from hi, show f (P.root j) = 0 from hj, add_zero]

omit [Finite ι] in
lemma isSymmetricSet_of_additive {K : Type*} [AddCommGroup K] (f : M →+ K) : IsSymmetricSet P {i | f (P.root i) = 0} := fun i hi ↦ by
  change f _ = 0
  rw [root_neg, map_neg, show f (P.root i) = 0 from hi, neg_zero]

lemma isStable_of_additive {K : Type*} [AddCommGroup K] (f : M →+ K) : IsStable P {i | f (P.root i) = 0} :=
  stable_of_isClosedSet (isClosedSet_of_additive f) (isSymmetricSet_of_additive f)

variable [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- XXI.3.4.8, last part, for the zeros of a linear form `f`: every system of simple roots `Δ'` of `R' = {α | f(α) = 0}` is contained in a system of
simple roots `Δ` of `R`, and `R' = R_Δ'`. Moreover the roots with `f(α) > 0` are positive. -/
theorem exists_base_extending {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] (f : M →+ K)
    (b' : (subDatum {i | f (P.root i) = 0} (isStable_of_additive f)).Base) :
    ∃ b : P.Base, Subtype.val '' (b'.support : Set {i | f (P.root i) = 0}) ⊆ b.support ∧
      {i | f (P.root i) = 0} = rootsOf P (Subtype.val '' (b'.support : Set {i | f (P.root i) = 0})) ∧
      positive b' = Subtype.val ⁻¹' positive b ∧ ∀ i, 0 < f (P.root i) → i ∈ positive b := by
  let t : Set ι := {i | 0 < f (P.root i)} ∪ Subtype.val '' positive b'
  have hb' := isPositiveSystem_positive b'
  have hneg (i : ι) : f (P.root (P.reflectionPerm i i)) = -f (P.root i) := by rw [root_neg, map_neg]
  have hf {i : ι} (hi : i ∈ t) : 0 ≤ f (P.root i) := by
    rcases hi with hi | ⟨⟨i, hi0⟩, -, rfl⟩
    · exact le_of_lt hi
    · exact le_of_eq (Eq.symm hi0)
  have hmem {i : ι} (hi : i ∈ t) (h0 : f (P.root i) = 0) : (⟨i, h0⟩ : {i | f (P.root i) = 0}) ∈ positive b' := by
    rcases hi with hi | ⟨i', hi', rfl⟩
    · exact absurd h0 (ne_of_gt hi)
    · exact hi'
  have ht : IsPositiveSystem P t := by
    refine ⟨fun {i} hi hn ↦ ?_, fun i ↦ ?_, fun i j k hi hj hk ↦ ?_⟩
    · have h1 := hf hi
      have h2 := hf hn
      rw [hneg] at h2
      have h0 : f (P.root i) = 0 := le_antisymm (neg_nonneg.mp h2) h1
      exact hb'.notMem_neg (hmem hi h0) (hmem hn (by rw [hneg, h0, neg_zero]))
    · rcases lt_trichotomy (f (P.root i)) 0 with h | h | h
      · refine .inr (.inl ?_)
        change 0 < f _
        rw [hneg]
        exact neg_pos.mpr h
      · rcases hb'.mem_or_neg_mem ⟨i, h⟩ with hi | hi
        · exact .inl (.inr ⟨_, hi, rfl⟩)
        · exact .inr (.inr ⟨_, hi, rfl⟩)
      · exact .inl (.inl h)
    · have h1 := hf hi
      have h2 := hf hj
      have e : f (P.root k) = f (P.root i) + f (P.root j) := by rw [hk, map_add]
      by_cases h0 : f (P.root i) = 0 ∧ f (P.root j) = 0
      · have hk0 : f (P.root k) = 0 := by rw [e, h0.1, h0.2, add_zero]
        exact .inr ⟨⟨k, hk0⟩, hb'.isClosedSet (hmem hi h0.1) (hmem hj h0.2) hk, rfl⟩
      · refine .inl ?_
        change 0 < f (P.root k)
        rw [e]
        rcases h1.lt_or_eq with h1' | h1'
        · exact add_pos_of_pos_of_nonneg h1' h2
        · rcases h2.lt_or_eq with h2' | h2'
          · exact add_pos_of_nonneg_of_pos h1 h2'
          · exact absurd ⟨h1'.symm, h2'.symm⟩ h0
  obtain ⟨b, hb⟩ := exists_base_positive_eq ht
  have hsimple : Subtype.val '' (b'.support : Set {i | f (P.root i) = 0}) ⊆ b.support := by
    rintro _ ⟨i, hi, rfl⟩
    have hipos : i ∈ positive b' := RootPairing.Base.isPos_of_mem_support hi
    refine (mem_support_iff b (hb ▸ .inr ⟨i, hipos, rfl⟩)).mpr fun k hk l hl e ↦ ?_
    rw [hb] at hk hl
    have hi0 : f (P.root i.1) = 0 := i.2
    rw [e, map_add] at hi0
    have hk0 : f (P.root k) = 0 := le_antisymm (by rw [← hi0]; exact le_add_of_nonneg_right (hf hl)) (hf hk)
    have hl0 : f (P.root l) = 0 := by rwa [hk0, zero_add] at hi0
    exact (mem_support_iff b' hipos).mp hi _ (hmem hk hk0) _ (hmem hl hl0) e
  refine ⟨b, hsimple, Subset.antisymm (fun i hi ↦ ?_) (fun i hi ↦ ?_), ?_, fun i hi ↦ hb ▸ .inl hi⟩
  · have hi' := b'.root_mem_span_int ⟨i, hi⟩
    have e : (subDatum {i | f (P.root i) = 0} (isStable_of_additive f)).root '' b'.support =
        P.root '' (Subtype.val '' (b'.support : Set {i | f (P.root i) = 0})) := by
      rw [image_image]
      rfl
    rw [e] at hi'
    exact hi'
  · have hle : Submodule.span ℤ (P.root '' (Subtype.val '' (b'.support : Set {i | f (P.root i) = 0}))) ≤ LinearMap.ker f.toIntLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩
      exact j.2
    exact hle hi
  · ext i
    rw [mem_preimage, hb]
    exact ⟨fun hi ↦ .inr ⟨i, hi, rfl⟩, fun hi ↦ hmem hi i.2⟩

omit [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- A set of roots of the form `R ∩ V'` is the set of zeros of a linear form. -/
lemma exists_linear_form (V' : Submodule ℚ (ℚ ⊗[ℤ] M)) :
    ∃ f : M →+ ℚ, (∀ i, f (P.root i) = 0 ↔ (1 : ℚ) ⊗ₜ[ℤ] P.root i ∈ V') ∧ ∀ x : M, (1 : ℚ) ⊗ₜ[ℤ] x ∈ V' → f x = 0 := by
  let v : {i // (1 : ℚ) ⊗ₜ[ℤ] P.root i ∉ V'} → (ℚ ⊗[ℤ] M) ⧸ V' := fun i ↦ V'.mkQ ((1 : ℚ) ⊗ₜ[ℤ] P.root i.1)
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v fun i h ↦ i.2 ((Submodule.Quotient.mk_eq_zero V').mp h)
  let f : M →+ ℚ := ((g.comp V'.mkQ).restrictScalars ℤ ∘ₗ TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom
  have hf (x : M) (hx : (1 : ℚ) ⊗ₜ[ℤ] x ∈ V') : f x = 0 := by
    change g (V'.mkQ ((1 : ℚ) ⊗ₜ[ℤ] x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V').mpr hx, map_zero]
  exact ⟨f, fun i ↦ ⟨fun h ↦ by_contra fun hn ↦ hg ⟨i, hn⟩ h, hf _⟩, hf⟩

/-- XXI.3.4.8: the sets `R ∩ V'`, for a subspace `V'` of `V = M ⊗ ℚ`, are the sets `R_Δ'`, for a subset `Δ'` of a system of simple roots. -/
theorem eq_rootsOf_iff (t : Set ι) : (∃ V' : Submodule ℚ (ℚ ⊗[ℤ] M), t = {i | (1 : ℚ) ⊗ₜ[ℤ] P.root i ∈ V'}) ↔
    ∃ (b : P.Base) (s : Set ι), s ⊆ b.support ∧ t = rootsOf P s := by
  constructor
  · rintro ⟨V', rfl⟩
    obtain ⟨f, hf, -⟩ := exists_linear_form (P := P) V'
    obtain ⟨b, hb, e, -⟩ := exists_base_extending f (nonempty_base (P := subDatum _ (isStable_of_additive (P := P) f))).some
    exact ⟨b, _, hb, by rw [← e]; ext i; exact (hf i).symm⟩
  · rintro ⟨b, s, hs, rfl⟩
    refine ⟨Submodule.span ℚ ((fun y : M ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' (P.root '' s)), ?_⟩
    ext i
    refine ⟨fun hi ↦ one_tmul_mem_span hi, fun hi ↦ ?_⟩
    obtain ⟨n, hn, hni⟩ := exists_zsmul_mem_span hi
    refine (root_mem_span_iff b hs i).mpr fun j hj ↦ ?_
    -- the coordinate `j` of `n • α_i` is zero
    have hspan : ∀ x ∈ Submodule.span ℤ (P.root '' s), ∃ y : P.rootSpan ℤ, (y : M) = x ∧ b.toWeightBasisInt.repr y j = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        exact ⟨P.rootSpanMem ℤ k, rfl, coeff_of_ne b (i := ⟨k, hs hk⟩) fun h ↦ hj (h ▸ hk)⟩
      | zero => exact ⟨0, rfl, by rw [map_zero]; rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', rfl, hx'⟩ := hx
        obtain ⟨y', rfl, hy'⟩ := hy
        exact ⟨x' + y', rfl, by rw [map_add, Finsupp.add_apply, hx', hy', add_zero]⟩
      | smul a x _ hx =>
        obtain ⟨x', rfl, hx'⟩ := hx
        exact ⟨a • x', rfl, by rw [map_smul, Finsupp.smul_apply, hx', smul_zero]⟩
    obtain ⟨y, hy, hy0⟩ := hspan _ hni
    have e : y = n • P.rootSpanMem ℤ i := Subtype.ext hy
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero] at hy0
    exact hy0.resolve_left hn

/-- XXI.3.5.4: let `α`, `γ` be two roots which are not proportional. There is a system of simple roots which contains `α` and a root `β` with
`γ = a α + c β`, for natural numbers `a`, `c`. SGA assumes that `α` is indivisible; here the root datum is reduced. -/
theorem exists_base_two_roots {i k : ι} (hik : LinearIndependent ℤ ![P.root i, P.root k]) :
    ∃ b : P.Base, i ∈ b.support ∧ ∃ j ∈ b.support, j ≠ i ∧ ∃ a c : ℕ, P.root k = a • P.root i + c • P.root j := by
  rw [LinearIndependent.pair_iff] at hik
  -- the roots in the plane of `α` and `γ`
  obtain ⟨f, hf, -⟩ := exists_linear_form (P := P) (Submodule.span ℚ ((fun y : M ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' {P.root i, P.root k}))
  let Q := subDatum _ (isStable_of_additive (P := P) f)
  have hi : f (P.root i) = 0 := (hf i).mpr (Submodule.subset_span ⟨_, .inl rfl, rfl⟩)
  have hk : f (P.root k) = 0 := (hf k).mpr (Submodule.subset_span ⟨_, .inr rfl, rfl⟩)
  let i' : {i | f (P.root i) = 0} := ⟨i, hi⟩
  let k' : {i | f (P.root i) = 0} := ⟨k, hk⟩
  -- in the plane, the roots proportional to `α`
  obtain ⟨g, hg, -⟩ := exists_linear_form (P := Q) (Submodule.span ℚ ((fun y : M ↦ (1 : ℚ) ⊗ₜ[ℤ] y) '' {P.root i}))
  have hgi : g (Q.root i') = 0 := (hg i').mpr (Submodule.subset_span ⟨_, rfl, rfl⟩)
  have hgk : g (Q.root k') ≠ 0 := by
    intro h
    obtain ⟨n, hn, hnk⟩ := exists_zsmul_mem_span ((hg k').mp h)
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hnk
    refine hn (neg_eq_zero.mp (hik m (-n) ?_).2)
    rw [hm, neg_smul]
    exact add_neg_cancel _
  -- a linear form that is zero on `α` and positive on `γ`
  obtain ⟨g', hg'i, hg'k, hg'⟩ : ∃ g' : M →+ ℚ, g' (Q.root i') = 0 ∧ 0 < g' (Q.root k') ∧ ∀ j, g' (Q.root j) = 0 ↔ g (Q.root j) = 0 := by
    rcases lt_or_gt_of_ne hgk with h | h
    · exact ⟨-g, by rw [AddMonoidHom.neg_apply, hgi, neg_zero], by rw [AddMonoidHom.neg_apply]; exact neg_pos.mpr h, fun j ↦ by
        rw [AddMonoidHom.neg_apply, neg_eq_zero]⟩
    · exact ⟨g, hgi, h, fun _ ↦ Iff.rfl⟩
  let Q' := subDatum _ (isStable_of_additive (P := Q) g')
  let i'' : {j | g' (Q.root j) = 0} := ⟨i', hg'i⟩
  have hprop (j : {j | g' (Q.root j) = 0}) : j = i'' ∨ j = Q'.reflectionPerm i'' i'' := by
    obtain ⟨n, hn, hnj⟩ := exists_zsmul_mem_span ((hg j.1).mp ((hg' j.1).mp j.2))
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hnj
    have hdep : ¬ LinearIndependent ℤ ![Q'.root j, Q'.root i''] := by
      rw [LinearIndependent.pair_iff]
      intro h
      refine hn (h n (-m) ?_).1
      rw [neg_smul]
      exact add_neg_eq_zero.mpr hm.symm
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := Q') j i'' hdep with h | h
    · exact .inl (Q'.root.injective h)
    · exact .inr (Q'.root.injective (by rw [h, root_neg]))
  have hpos : IsPositiveSystem Q' {i''} := by
    have hne : Q'.reflectionPerm i'' i'' ≠ i'' := fun h ↦ by
      have e := root_neg (P := Q') i''
      rw [h, eq_neg_iff_add_eq_zero, ← two_smul ℤ, smul_eq_zero] at e
      exact e.elim two_ne_zero (Q'.ne_zero i'')
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · rintro _ rfl h
      exact hne h
    · rcases hprop j with h | h
      · exact .inl h
      · exact .inr (by rw [h, neg_neg_idx]; rfl)
    · rintro _ _ l rfl rfl hl
      rcases hprop l with h | h
      · exact h
      · exfalso
        have e : (3 : ℤ) • Q'.root i'' = 0 := by
          rw [h, root_neg] at hl
          rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, add_smul, add_smul, one_smul, ← hl, neg_add_cancel]
        rw [smul_eq_zero] at e
        exact e.elim (by norm_num) (Q'.ne_zero i'')
  obtain ⟨b'', hb''⟩ := exists_base_positive_eq hpos
  have hi''pos : i'' ∈ positive b'' := hb'' ▸ rfl
  have hi'' : i'' ∈ b''.support := by
    refine (mem_support_iff b'' hi''pos).mpr fun x hx y hy e ↦ ?_
    rw [hb''] at hx hy
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy] at e
    exact Q'.ne_zero i'' (left_eq_add.mp e)
  obtain ⟨b', hb', -, -, hb'pos⟩ := exists_base_extending g' b''
  have hi' : i' ∈ b'.support := hb' ⟨_, hi'', rfl⟩
  have hk' : k' ∈ positive b' := hb'pos k' hg'k
  -- every simple root of the plane is a combination of `α` and `γ`
  have hplane (j : {i | f (P.root i) = 0}) : ∃ n x y : ℤ, n ≠ 0 ∧ n • Q.root j = x • Q.root i' + y • Q.root k' := by
    obtain ⟨n, hn, hnj⟩ := exists_zsmul_mem_span ((hf j.1).mp j.2)
    obtain ⟨x, y, e⟩ := Submodule.mem_span_pair.mp hnj
    exact ⟨n, x, y, hn, e.symm⟩
  have hcoord {n x y : ℤ} {j : {i | f (P.root i) = 0}} (e : n • Q.root j = x • Q.root i' + y • Q.root k') (l : b'.support) :
      n * coeff b' l j = x * coeff b' l i' + y * coeff b' l k' := by
    have e' : n • Q.rootSpanMem ℤ j = x • Q.rootSpanMem ℤ i' + y • Q.rootSpanMem ℤ k' := Subtype.ext e
    have := DFunLike.congr_fun (congrArg b'.toWeightBasisInt.repr e') l
    rwa [map_smul, map_add, map_smul, map_smul] at this
  have htwo {j l : b'.support} (hj : j.1 ≠ i') (hl : l.1 ≠ i') : j = l := by
    by_contra hne
    obtain ⟨n, x, y, hn, e⟩ := hplane j.1
    obtain ⟨n', x', y', hn', e'⟩ := hplane l.1
    have c₁ := hcoord e j
    have c₂ := hcoord e l
    have c₃ := hcoord e' j
    have hi0 (m : b'.support) (hm : m.1 ≠ i') : coeff b' m i' = 0 := coeff_of_ne b' (i := ⟨i', hi'⟩) fun h ↦ hm (by rw [← h])
    rw [hi0 j hj, coeff_self] at c₁
    rw [hi0 l hl, coeff_of_ne b' hne] at c₂
    rw [hi0 j hj, coeff_of_ne b' (Ne.symm hne)] at c₃
    have c₄ := hcoord e' l
    rw [hi0 l hl, coeff_self] at c₄
    have hy : y ≠ 0 := by rintro rfl; apply hn; linarith
    have hkl : coeff b' l k' = 0 := by
      have : y * coeff b' l k' = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hy
    rw [hkl] at c₄
    apply hn'
    linarith
  obtain ⟨b, hb, -, -, -⟩ := exists_base_extending f b'
  refine ⟨b, hb ⟨i', hi', rfl⟩, ?_⟩
  -- a simple root different from `α`
  obtain ⟨j, hj⟩ : ∃ j : b'.support, j.1 ≠ i' := by
    by_contra! hall
    have e := root_eq_sum_coeff b' k'
    have e' : Q.root k' = (∑ j : b'.support, coeff b' j k') • Q.root i' := by
      rw [e, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hall j]
    refine one_ne_zero (neg_eq_zero.mp (hik (∑ j : b'.support, coeff b' j k') (-1) ?_).2)
    rw [neg_smul, one_smul]
    exact add_neg_eq_zero.mpr e'.symm
  refine ⟨j.1.1, hb ⟨j.1, j.2, rfl⟩, fun h ↦ hj (Subtype.ext h), (coeff b' ⟨i', hi'⟩ k').toNat, (coeff b' j k').toNat, ?_⟩
  have e := root_eq_sum_coeff b' k'
  have hne : (⟨i', hi'⟩ : b'.support) ≠ j := fun h ↦ hj (congrArg Subtype.val h).symm
  rw [Fintype.sum_eq_add ⟨i', hi'⟩ j hne] at e
  · rw [← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg (coeff_nonneg b' _ hk'), Int.toNat_of_nonneg (coeff_nonneg b' _ hk')]
    exact e
  · rintro l ⟨hl, hl'⟩
    exact absurd (htwo (fun h ↦ hl (Subtype.ext h)) hj) hl'

end Extend

omit [Finite ι] in
/-- XXI.3.5.6: for every system of simple roots there is a total order on the group `Γ₀(R)`, compatible with the addition, such that the positive roots
are the roots `> 0`, and such that the order of a root is an increasing function. -/
theorem exists_linearOrder (b : P.Base) : ∃ _ : LinearOrder (P.rootSpan ℤ), IsOrderedAddMonoid (P.rootSpan ℤ) ∧
    (∀ i, 0 < P.rootSpanMem ℤ i ↔ i ∈ positive b) ∧ ∀ i k, P.rootSpanMem ℤ i ≤ P.rootSpanMem ℤ k → b.height i ≤ b.height k := by
  let e : b.support ≃ Fin (Fintype.card b.support) := Fintype.equivFin _
  let φ : P.rootSpan ℤ →+ ℤ ×ₗ Lex (Fin (Fintype.card b.support) → ℤ) :=
    { toFun := fun x ↦ toLex (∑ j, b.toWeightBasisInt.repr x j, toLex fun k ↦ b.toWeightBasisInt.repr x (e.symm k))
      map_zero' := by
        rw [map_zero]
        simp
        rfl
      map_add' := fun x y ↦ by
        rw [map_add]
        simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        rfl }
  have hφ : Function.Injective φ := fun x y h ↦ by
    have h2 := congrArg (fun z ↦ ofLex (ofLex z).2) h
    refine b.toWeightBasisInt.repr.injective (Finsupp.ext fun j ↦ ?_)
    have h3 := congrFun h2 (e j)
    change b.toWeightBasisInt.repr x (e.symm (e j)) = b.toWeightBasisInt.repr y (e.symm (e j)) at h3
    rwa [Equiv.symm_apply_apply] at h3
  let o : LinearOrder (P.rootSpan ℤ) := LinearOrder.lift' φ hφ
  have hle (x y : P.rootSpan ℤ) : x ≤ y ↔ φ x ≤ φ y := Iff.rfl
  have hlt (x y : P.rootSpan ℤ) : x < y ↔ φ x < φ y := Iff.rfl
  have h1 (i : ι) : (ofLex (φ (P.rootSpanMem ℤ i))).1 = b.height i := (height_eq_sum_coeff b i).symm
  refine ⟨o, Function.Injective.isOrderedAddMonoid φ (map_add φ) Iff.rfl, fun i ↦ ?_, fun i k h ↦ ?_⟩
  · rw [hlt, map_zero, Prod.Lex.lt_iff, h1]
    change 0 < b.height i ∨ 0 = b.height i ∧ _ ↔ 0 < b.height i
    exact ⟨fun h ↦ h.resolve_right fun h' ↦ b.height_ne_zero i h'.1.symm, .inl⟩
  · rw [hle, Prod.Lex.le_iff, h1, h1] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le

end SGA.SGA3.ExposeXXI
