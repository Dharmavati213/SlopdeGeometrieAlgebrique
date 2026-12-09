/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GradedTorsorFree
import Mathlib.RingTheory.Finiteness.NilpotentKer

/-!
# Coactions of a group algebra on an algebra

Let `B` be an algebra over `R` and `M` a commutative group. A coaction of `R[M]` on `B` is an algebra homomorphism `φ : B → B[M]` which is
counital and coassociative (`IsCoaction`). It defines a grading of `B` by `M` (written additively): `b` is of degree `m` if
`φ b = b e_m`.

* `IsCoaction.gradedAlgebra`: this is a grading of the algebra `B`.
* `IsCoaction.eq_single_one_of_nilpotent`: if `φ b` is congruent to `b` modulo a nilpotent ideal for every `b`, then `φ b = b`.
* `IsCoaction.eq_single_one_of_forall_isNilpotent`: the same for `B` of finite type and an ideal whose elements are nilpotent.

## References

* SGA 3, Exposé I, 4.7.3; Exposé IX, 2.3, 3.8.
-/

open scoped DirectSum

namespace GradedTorsor

variable {R : Type*} {B : Type*} {M : Type*} [CommRing R] [CommRing B] [Algebra R B] [CommGroup M]

/-- A coaction of `R[M]` on the algebra `B`. -/
structure IsCoaction (φ : B →ₐ[R] MonoidAlgebra B M) : Prop where
  counit : ∀ b, (φ b).coeff.sum (fun _ c ↦ c) = b
  coassoc : ∀ b m, φ ((φ b).coeff m) = MonoidAlgebra.single m ((φ b).coeff m)

/-- The elements of degree `m`. -/
def coactionWeight (φ : B →ₐ[R] MonoidAlgebra B M) (i : Additive M) : Submodule R B where
  carrier := {b | φ b = MonoidAlgebra.single i.toMul b}
  add_mem' {a b} ha hb := by
    change φ (a + b) = _
    rw [map_add, show φ a = _ from ha, show φ b = _ from hb, ← MonoidAlgebra.single_add]
  zero_mem' := by
    change φ 0 = _
    rw [map_zero, MonoidAlgebra.single_zero]
  smul_mem' r a ha := by
    change φ (r • a) = _
    rw [map_smul, show φ a = _ from ha, MonoidAlgebra.smul_single]

lemma mem_coactionWeight {φ : B →ₐ[R] MonoidAlgebra B M} {i : Additive M} {b : B} :
    b ∈ coactionWeight φ i ↔ φ b = MonoidAlgebra.single i.toMul b := Iff.rfl

/-- An element of `J • B` lies in `J' • B` for a finitely generated ideal `J' ≤ J`. -/
lemma exists_fg_le_of_mem_smul_top {J : Ideal R} {x : B} (hx : x ∈ J • (⊤ : Submodule R B)) :
    ∃ J' ≤ J, J'.FG ∧ x ∈ J' • (⊤ : Submodule R B) := by
  refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) fun x y hx hy ↦ ?_
  · exact ⟨Ideal.span {r}, (Ideal.span_singleton_le_iff_mem J).2 hr, ⟨{r}, by simp⟩,
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) trivial⟩
  · obtain ⟨J₁, h₁, hf₁, hx⟩ := hx
    obtain ⟨J₂, h₂, hf₂, hy⟩ := hy
    exact ⟨J₁ ⊔ J₂, sup_le h₁ h₂, Submodule.FG.sup hf₁ hf₂, Submodule.add_mem _
      (Submodule.smul_mono_left le_sup_left hx) (Submodule.smul_mono_left le_sup_right hy)⟩

/-- Finitely many elements of `J • B` lie in `J' • B` for a finitely generated ideal `J' ≤ J`. -/
lemma exists_fg_le_of_finset {J : Ideal R} (s : Finset B)
    (hs : ∀ x ∈ s, x ∈ J • (⊤ : Submodule R B)) :
    ∃ J' ≤ J, J'.FG ∧ ∀ x ∈ s, x ∈ J' • (⊤ : Submodule R B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, bot_le, Submodule.fg_bot, by simp⟩
  | insert a s _ ih =>
    obtain ⟨J₁, h₁, hf₁, hs₁⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨J₂, h₂, hf₂, ha⟩ := exists_fg_le_of_mem_smul_top (hs a (Finset.mem_insert_self a s))
    refine ⟨J₁ ⊔ J₂, sup_le h₁ h₂, Submodule.FG.sup hf₁ hf₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Submodule.smul_mono_left le_sup_right ha
    · exact Submodule.smul_mono_left le_sup_left (hs₁ x hx)

namespace IsCoaction

variable {φ : B →ₐ[R] MonoidAlgebra B M} (h : IsCoaction φ)

include h in
lemma coeff_mem (b : B) (m : M) : (φ b).coeff m ∈ coactionWeight φ (Additive.ofMul m) := h.coassoc b m

lemma coeff_self {i : Additive M} {b : B} (hb : b ∈ coactionWeight φ i) : (φ b).coeff i.toMul = b := by
  rw [mem_coactionWeight.mp hb]
  exact Finsupp.single_eq_same

lemma coeff_of_ne {i : Additive M} {b : B} (hb : b ∈ coactionWeight φ i) {m : M} (hm : m ≠ i.toMul) : (φ b).coeff m = 0 := by
  rw [mem_coactionWeight.mp hb]
  exact Finsupp.single_eq_of_ne hm

variable [DecidableEq M]

include h in
/-- The grading is a direct sum decomposition. -/
theorem isInternal : DirectSum.IsInternal (coactionWeight φ) := by
  classical
  have hc (x : ⨁ i, coactionWeight φ i) (m : M) :
      (φ (DirectSum.coeAddMonoidHom (coactionWeight φ) x)).coeff m = x (Additive.ofMul m) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases him : i = Additive.ofMul m
      · subst him
        have e1 : (DirectSum.of (fun i ↦ coactionWeight φ i) i x) i = x := DirectSum.of_eq_same _ _
        exact (coeff_self x.2).trans (congrArg Subtype.val e1).symm
      · rw [coeff_of_ne x.2 fun e ↦ him (by rw [e]; rfl), DirectSum.of_eq_of_ne _ _ _ (Ne.symm him)]
        rfl
    | add x y hx hy =>
      rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
      rfl
  constructor
  · intro x y hxy
    refine DFinsupp.ext fun i ↦ Subtype.ext ?_
    have h1 := hc x i.toMul
    have h2 := hc y i.toMul
    rw [hxy] at h1
    exact h1.symm.trans h2
  · intro b
    refine ⟨(φ b).coeff.sum fun m c ↦ if hm : c ∈ coactionWeight φ (Additive.ofMul m) then
      DirectSum.of (fun i ↦ coactionWeight φ i) (Additive.ofMul m) ⟨c, hm⟩ else 0, ?_⟩
    rw [Finsupp.sum, map_sum]
    conv_rhs => rw [← h.counit b]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left (h.coeff_mem b m), DirectSum.coeAddMonoidHom_of]

/-- The grading defined by a coaction. -/
@[instance_reducible]
noncomputable def gradedAlgebra : GradedAlgebra (coactionWeight φ) :=
  letI := h.isInternal.chooseDecomposition
  { one_mem := by
      change φ 1 = MonoidAlgebra.single 1 1
      rw [map_one]
      rfl
    mul_mem := fun i j a b ha hb ↦ by
      change φ (a * b) = _
      rw [map_mul, show φ a = _ from ha, show φ b = _ from hb, MonoidAlgebra.single_mul_single]
      rfl }

omit [DecidableEq M] in
include h in
/-- If `φ b` is congruent to `b` modulo a nilpotent ideal `J` of `R`, for every `b`, then `φ b = b` for every `b`. -/
theorem eq_single_one_of_nilpotent {J : Ideal R} (hJ : IsNilpotent J)
    (hφ : ∀ b m, m ≠ 1 → (φ b).coeff m ∈ J • (⊤ : Submodule R B)) (b : B) : φ b = MonoidAlgebra.single 1 b := by
  classical
  -- the projection to the part of degree `m`
  let P (m : M) : B →ₗ[R] B :=
    { toFun := fun b ↦ (φ b).coeff m
      map_add' := fun a b ↦ by rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun r a ↦ by rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]; rfl }
  have hP (m : M) (b : B) : P m (P m b) = P m b := coeff_self (h.coeff_mem b m)
  have hpow (m : M) (hm : m ≠ 1) (n : ℕ) (b : B) : P m b ∈ J ^ n • (⊤ : Submodule R B) := by
    induction n generalizing b with
    | zero => rw [pow_zero, Submodule.one_smul]; trivial
    | succ n ih =>
      have h1 : (J • (⊤ : Submodule R B)).map (P m) ≤ J ^ (n + 1) • (⊤ : Submodule R B) := by
        rw [Submodule.map_smul'']
        have h2 : (⊤ : Submodule R B).map (P m) ≤ J ^ n • (⊤ : Submodule R B) := by
          rintro _ ⟨c, -, rfl⟩
          exact ih c
        refine (Submodule.smul_mono le_rfl h2).trans ?_
        rw [← Submodule.mul_smul, ← pow_succ']
      rw [← hP m b]
      exact h1 ⟨P m b, hφ b m hm, rfl⟩
  have hzero (m : M) (hm : m ≠ 1) (b : B) : (φ b).coeff m = 0 := by
    obtain ⟨n, hn⟩ := hJ
    have := hpow m hm n b
    rw [hn, Submodule.zero_eq_bot, Submodule.bot_smul, Submodule.mem_bot] at this
    exact this
  have hsum := h.counit b
  have h1 : (φ b).coeff = Finsupp.single 1 ((φ b).coeff 1) := by
    refine Finsupp.ext fun m ↦ ?_
    by_cases hm : m = 1
    · subst hm
      rw [Finsupp.single_eq_same]
    · rw [hzero m hm b, Finsupp.single_eq_of_ne hm]
  rw [h1, Finsupp.sum_single_index rfl] at hsum
  refine MonoidAlgebra.coeff_injective ?_
  rw [h1, hsum]
  rfl

omit [DecidableEq M] in
include h in
/-- IX 3.8, the algebra, for a locally nilpotent ideal: if `B` is of finite type over `R`, and `φ b`
is congruent to `b` modulo an ideal `J` of `R` all of whose elements are nilpotent, for every `b`,
then `φ b = b` for every `b`. Only finitely many elements of `J` are involved, and they generate a
nilpotent ideal. -/
theorem eq_single_one_of_forall_isNilpotent [Algebra.FiniteType R B] {J : Ideal R}
    (hJ : ∀ r ∈ J, IsNilpotent r)
    (hφ : ∀ b m, m ≠ 1 → (φ b).coeff m ∈ J • (⊤ : Submodule R B)) (b : B) :
    φ b = MonoidAlgebra.single 1 b := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  let F : Finset B := s.biUnion fun c ↦ ((φ c).coeff.support.filter (· ≠ 1)).image (φ c).coeff
  obtain ⟨J', hJ', hfg, hF⟩ := exists_fg_le_of_finset (J := J) F fun x hx ↦ by
    simp only [F, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨c, -, m, ⟨-, hm⟩, rfl⟩ := hx
    exact hφ c m hm
  have hnil : IsNilpotent J' :=
    hfg.isNilpotent_iff_le_nilradical.2 fun r hr ↦ hJ r (hJ' hr)
  let I' : Ideal B := J'.map (algebraMap R B)
  have hI' (x : B) : x ∈ J' • (⊤ : Submodule R B) ↔ x ∈ I' := by
    rw [Ideal.smul_top_eq_map]
    rfl
  let q := Ideal.Quotient.mkₐ R I'
  let ψ : B →ₐ[R] MonoidAlgebra (B ⧸ I') M := (MonoidAlgebra.mapAlgHom M q).comp φ
  let S : Subalgebra R B := Subalgebra.comap ψ (MonoidAlgebra.singleOneAlgHom).range
  have hmem (c : B) : c ∈ S ↔ ∀ m, m ≠ 1 → (φ c).coeff m ∈ I' := by
    refine ⟨fun ⟨a, ha⟩ m hm ↦ ?_, fun hc ↦ ⟨q ((φ c).coeff 1), ?_⟩⟩
    · have ha' : (MonoidAlgebra.single 1 a : MonoidAlgebra (B ⧸ I') M) = ψ c := ha
      have h1 : (ψ c).coeff m = 0 := by
        rw [← ha']
        exact Finsupp.single_eq_of_ne hm
      have h2 : (ψ c).coeff m = q ((φ c).coeff m) := MonoidAlgebra.coeff_mapAlgHom _ _ _
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, ← h2, h1]
    · show (MonoidAlgebra.single 1 (q ((φ c).coeff 1)) : MonoidAlgebra (B ⧸ I') M) = ψ c
      refine MonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ ?_)
      rw [show (ψ c).coeff m = q ((φ c).coeff m) from MonoidAlgebra.coeff_mapAlgHom _ _ _]
      by_cases hm : m = 1
      · subst hm
        exact Finsupp.single_eq_same
      · rw [show (MonoidAlgebra.single 1 (q ((φ c).coeff 1)) :
          MonoidAlgebra (B ⧸ I') M).coeff m = 0 from Finsupp.single_eq_of_ne hm]
        exact ((Ideal.Quotient.eq_zero_iff_mem).2 (hc m hm)).symm
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro c hc
    refine (hmem c).2 fun m hm ↦ (hI' _).1 ?_
    by_cases hm' : m ∈ (φ c).coeff.support
    · exact hF _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2 ⟨m,
        Finset.mem_filter.2 ⟨hm', hm⟩, rfl⟩⟩)
    · rw [Finsupp.notMem_support_iff.1 hm']
      exact zero_mem _
  exact h.eq_single_one_of_nilpotent hnil
    (fun c m hm ↦ (hI' _).2 ((hmem c).1 (hS ▸ Algebra.mem_top) m hm)) b

end IsCoaction

end GradedTorsor
