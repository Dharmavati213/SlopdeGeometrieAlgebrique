/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading by total degree on `S[t]`, for a graded ring `S`

Let `S` be a graded `k`-algebra. The polynomial ring `S[t]` is graded by `deg (s tᵐ) = deg s + m`
(`Polynomial.totalGrading`, `Polynomial.totalGradedAlgebra`). The scheme `Proj S[t]` is the
projective closure of the affine cone `Spec S` (EGA II 8.3), with the affine cone as `D₊(t)` and
`Proj S` as the hyperplane at infinity `t = 0`.

We also define the ring homomorphism `GradedRing.twist ψ a : S → D`, `s ↦ ψ(s) aᵈ` for `s` of
degree `d`, for a homomorphism `ψ : S → D` and an element `a` of `D`.
-/

open DirectSum

namespace GradedRing

section Lift

variable {k S D : Type*} [CommRing k] [CommRing S] [Algebra k S] [CommRing D]
  (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

/-- A ring homomorphism from a graded ring, given on each graded piece. -/
noncomputable def liftHom (f : ∀ d, 𝒜 d →+ D) (h1 : f 0 ⟨1, SetLike.one_mem_graded 𝒜⟩ = 1)
    (hmul : ∀ {i j} (x : 𝒜 i) (y : 𝒜 j),
      f (i + j) ⟨x * y, SetLike.mul_mem_graded x.2 y.2⟩ = f i x * f j y) : S →+* D :=
  (DirectSum.toSemiring f h1 hmul).comp (decomposeRingEquiv 𝒜 : S →+* ⨁ d, 𝒜 d)

lemma liftHom_apply (f : ∀ d, 𝒜 d →+ D) (h1) (hmul) {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    liftHom 𝒜 f h1 hmul s = f d ⟨s, hs⟩ := by
  have h : decomposeRingEquiv 𝒜 s = DirectSum.of (fun i ↦ 𝒜 i) d ⟨s, hs⟩ :=
    decompose_of_mem 𝒜 hs
  simp only [liftHom, RingHom.comp_apply, RingHom.coe_coe, h]
  exact DirectSum.toSemiring_of _ _ _ _ _

/-- Two ring homomorphisms from a graded ring agree if they agree on homogeneous elements. -/
lemma hom_ext_of_homogeneous {f g : S →+* D} (h : ∀ d, ∀ s ∈ 𝒜 d, f s = g s) : f = g := by
  ext s
  induction s using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m => exact h _ _ m.2
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The ring homomorphism `s ↦ ψ(s) aᵈ` for `s` homogeneous of degree `d`. -/
noncomputable def twist (ψ : S →+* D) (a : D) : S →+* D :=
  liftHom 𝒜 (fun d ↦ ((AddMonoidHom.mulRight (a ^ d)).comp (ψ : S →+ D)).comp
      (𝒜 d).subtype.toAddMonoidHom)
    (by simp) (fun {i j} x y ↦ by simp [pow_add]; ring)

lemma twist_apply (ψ : S →+* D) (a : D) {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    twist 𝒜 ψ a s = ψ s * a ^ d :=
  liftHom_apply 𝒜 _ _ _ hs

end Lift

end GradedRing

namespace Polynomial

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)

/-- The grading on `S[t]` by total degree: the elements `∑ s_m tᵐ` with `s_m` of degree `n - m` for
`m ≤ n` and `s_m = 0` for `m > n`. -/
def totalGrading (n : ℕ) : Submodule k S[X] where
  carrier := {p | ∀ m, (m ≤ n → p.coeff m ∈ 𝒜 (n - m)) ∧ (n < m → p.coeff m = 0)}
  add_mem' {p q} hp hq m := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [coeff_add]; exact add_mem ((hp m).1 h) ((hq m).1 h)
    · rw [coeff_add, (hp m).2 h, (hq m).2 h, add_zero]
  zero_mem' m := by simp
  smul_mem' c p hp m := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [coeff_smul]; exact Submodule.smul_mem _ _ ((hp m).1 h)
    · rw [coeff_smul, (hp m).2 h, smul_zero]

variable {𝒜}

lemma mem_totalGrading {n : ℕ} {p : S[X]} : p ∈ totalGrading 𝒜 n ↔
    ∀ m, (m ≤ n → p.coeff m ∈ 𝒜 (n - m)) ∧ (n < m → p.coeff m = 0) := Iff.rfl

lemma monomial_mem_totalGrading {d m n : ℕ} (h : d + m = n) {s : S} (hs : s ∈ 𝒜 d) :
    monomial m s ∈ totalGrading 𝒜 n := by
  intro i
  rw [coeff_monomial]
  subst h
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · split_ifs with him
    · subst him; simpa using hs
    · exact zero_mem _
  · rw [ite_eq_right (by omega)]

lemma C_mem_totalGrading {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) : C s ∈ totalGrading 𝒜 d :=
  monomial_mem_totalGrading (add_zero d) hs

lemma X_mem_totalGrading [GradedAlgebra 𝒜] : (X : S[X]) ∈ totalGrading 𝒜 1 :=
  monomial_mem_totalGrading (zero_add 1) (SetLike.one_mem_graded 𝒜)

variable (𝒜)

/-- Induction on homogeneous polynomials: they are sums of monomials `s tᵐ`. -/
lemma totalGrading_le {n : ℕ} {N : AddSubmonoid S[X]}
    (h : ∀ d m, d + m = n → ∀ s ∈ 𝒜 d, monomial m s ∈ N) {p : S[X]}
    (hp : p ∈ totalGrading 𝒜 n) : p ∈ N := by
  rw [← p.sum_monomial_eq]
  refine sum_mem fun m hm ↦ ?_
  have hmn : m ≤ n := by
    by_contra hlt
    exact mem_support_iff.mp hm ((hp m).2 (by omega))
  exact h (n - m) m (by omega) _ ((hp m).1 hmn)

variable [GradedAlgebra 𝒜]

instance totalGrading.gradedMonoid : SetLike.GradedMonoid (totalGrading 𝒜) where
  one_mem := by
    rw [← C_1]
    exact C_mem_totalGrading (SetLike.one_mem_graded 𝒜)
  mul_mem {i j p q} hp hq := by
    let N : AddSubmonoid S[X] := (totalGrading 𝒜 (i + j)).toAddSubmonoid
    refine totalGrading_le 𝒜 (N := N.comap (AddMonoidHom.mulRight q)) (fun d m hdm s hs ↦ ?_) hp
    refine totalGrading_le 𝒜 (N := N.comap (AddMonoidHom.mulLeft (monomial m s)))
      (fun d' m' hdm' s' hs' ↦ ?_) hq
    change monomial m s * monomial m' s' ∈ totalGrading 𝒜 (i + j)
    rw [monomial_mul_monomial]
    exact monomial_mem_totalGrading (by omega) (SetLike.mul_mem_graded hs hs')

/-- The homomorphism from `S[t]` to the direct sum of its graded pieces. -/
noncomputable def totalDecompose : S[X] →ₐ[k] ⨁ n, totalGrading 𝒜 n :=
  { eval₂RingHom (GradedRing.liftHom 𝒜 (D := ⨁ n, totalGrading 𝒜 n)
      (fun d ↦ (DirectSum.of (fun n ↦ totalGrading 𝒜 n) d).comp
        (AddMonoidHom.mk' (fun s : 𝒜 d ↦ (⟨C s.1, C_mem_totalGrading s.2⟩ : totalGrading 𝒜 d))
          fun a b ↦ Subtype.ext (by simp)))
      (by
        refine Eq.trans ?_ (DirectSum.one_def (fun n ↦ totalGrading 𝒜 n)).symm
        exact congrArg (DirectSum.of (fun n ↦ totalGrading 𝒜 n) 0) (Subtype.ext C_1))
      (fun {i j} x y ↦ by
        refine Eq.trans ?_ (DirectSum.of_mul_of _ _).symm
        exact congrArg (DirectSum.of (fun n ↦ totalGrading 𝒜 n) (i + j))
          (Subtype.ext (C_mul (a := x.1) (b := y.1)))))
      (DirectSum.of (fun n ↦ totalGrading 𝒜 n) 1 ⟨X, X_mem_totalGrading⟩) with
    commutes' := fun r ↦ by
      change eval₂ _ _ (algebraMap k S[X] r) = _
      rw [IsScalarTower.algebraMap_apply k S S[X], algebraMap_eq, eval₂_C,
        GradedRing.liftHom_apply 𝒜 _ _ _ (SetLike.algebraMap_mem_graded 𝒜 r),
        DirectSum.algebraMap_apply]
      exact congrArg (DirectSum.of (fun n ↦ totalGrading 𝒜 n) 0) (Subtype.ext rfl) }

lemma totalDecompose_monomial {d m n : ℕ} (h : d + m = n) {s : S} (hs : s ∈ 𝒜 d) :
    totalDecompose 𝒜 (monomial m s) =
      DirectSum.of (fun n ↦ totalGrading 𝒜 n) n ⟨_, monomial_mem_totalGrading h hs⟩ := by
  subst h
  change eval₂ _ _ (monomial m s) = _
  rw [eval₂_monomial, GradedRing.liftHom_apply 𝒜 _ _ _ hs, DirectSum.ofPow]
  refine (DirectSum.of_mul_of _ _).trans ?_
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext ?_ ?_)
  · change d + m • 1 = d + m
    rw [smul_eq_mul, mul_one]
  · exact C_mul_X_pow_eq_monomial

/-- The grading of `S[t]` by total degree. -/
noncomputable instance totalGradedAlgebra : GradedAlgebra (totalGrading 𝒜) :=
  GradedAlgebra.ofAlgHom _ (totalDecompose 𝒜)
    (by
      refine AlgHom.coe_ringHom_injective (Polynomial.ringHom_ext' ?_ ?_)
      · refine GradedRing.hom_ext_of_homogeneous 𝒜 fun d s hs ↦ ?_
        change DirectSum.coeAlgHom _ (totalDecompose 𝒜 (C s)) = C s
        rw [← monomial_zero_left, totalDecompose_monomial 𝒜 (add_zero d) hs,
          DirectSum.coeAlgHom_of]
      · change DirectSum.coeAlgHom _ (totalDecompose 𝒜 X) = X
        rw [← monomial_one_one_eq_X, totalDecompose_monomial 𝒜 (zero_add 1)
          (SetLike.one_mem_graded 𝒜), DirectSum.coeAlgHom_of])
    (by
      rintro n ⟨p, hp⟩
      let N : AddSubmonoid S[X] :=
        { carrier := {p | ∃ hp : p ∈ totalGrading 𝒜 n,
            totalDecompose 𝒜 p = DirectSum.of (fun n ↦ totalGrading 𝒜 n) n ⟨p, hp⟩}
          add_mem' := by
            rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
            refine ⟨add_mem hp hq, ?_⟩
            rw [map_add, hp', hq', ← map_add]
            rfl
          zero_mem' := ⟨zero_mem _, by
            rw [map_zero]; exact (map_zero (DirectSum.of (fun n ↦ totalGrading 𝒜 n) n)).symm⟩ }
      obtain ⟨_, h⟩ := totalGrading_le 𝒜 (N := N) (fun d m hdm s hs ↦
        ⟨monomial_mem_totalGrading hdm hs, totalDecompose_monomial 𝒜 hdm hs⟩) hp
      exact h)

end Polynomial
