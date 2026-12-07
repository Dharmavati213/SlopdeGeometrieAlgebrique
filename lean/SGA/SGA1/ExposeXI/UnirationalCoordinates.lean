/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalSections
import SGA.SGA1.ExposeXI.UnirationalPositivity
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Coordinates from general sections (used for XI.1.4)

Let `E ⊇ k` be a finitely generated field of transcendence degree `n + 1`. The `n + 2` general
sections of `exists_general_sections` give `n + 1` quotients `ξ_j`. They are algebraically
independent, and `E` is finite over `k(ξ₀, …, ξ_n)`:

* `secVal`: the value of a section;
* `isGood_of_div_mem`: if a section divides a good section at a valuation ring, it is good;
* `isTranscendenceBasis_quotients`: the quotients form a transcendence basis of `E`;
* `quotientAlgebra`, `finiteDimensional_quotientAlgebra`: `E` is a finite extension of
  `k(x₀, …, x_n)`.
-/

universe u

open MvPolynomial

namespace SGA.SGA1.ExposeXI

section Good

variable {k E ι : Type*} [Field k] [Field E] [Algebra k E] [Fintype ι] (P R : ι → E) (t : E)

/-- The value of the section attached to `C` and `c`. -/
def secVal (C : ι → k) (c : k) : E := linComb P C * linComb R C * (t - algebraMap k E c)

variable {P R t} {O : ValuationSubring E} (hO : ∀ a : k, algebraMap k E a ∈ O)

include hO

lemma linComb_div_mem {C C' : ι → k} (h : ∀ i, P i / linComb P C ∈ O) :
    linComb P C' / linComb P C ∈ O := by
  rw [linComb, Finset.sum_div]
  refine sum_mem fun i _ ↦ ?_
  rw [smul_div_assoc, Algebra.smul_def]
  exact mul_mem (hO _) (h i)

lemma sub_div_mem {c c' : k} (h : (t - algebraMap k E c)⁻¹ ∈ O)
    (h0 : t - algebraMap k E c ≠ 0) :
    (t - algebraMap k E c') / (t - algebraMap k E c) ∈ O := by
  have : (t - algebraMap k E c') / (t - algebraMap k E c) =
      1 + algebraMap k E (c - c') * (t - algebraMap k E c)⁻¹ := by
    rw [map_sub]
    field_simp
    ring
  rw [this]
  exact add_mem (one_mem _) (mul_mem (hO _) h)

/-- The quotient of a section by a good section lies in the valuation ring. -/
lemma secVal_div_mem {C C' : ι → k} {c c' : k} (h : IsGood P R t O C c) :
    secVal P R t C' c' / secVal P R t C c ∈ O := by
  obtain ⟨-, -, h0, hP, hR, hT⟩ := h
  rw [secVal, secVal, mul_div_mul_comm, mul_div_mul_comm]
  exact mul_mem (mul_mem (linComb_div_mem hO hP) (linComb_div_mem hO hR)) (sub_div_mem hO hT h0)

omit hO [Algebra k E] [Fintype ι] in
/-- If a product of elements of a valuation ring has its inverse in it, so do the factors. -/
lemma inv_mem_of_mul_inv_mem {x y z : E} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O)
    (h : (x * y * z)⁻¹ ∈ O) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    x⁻¹ ∈ O ∧ y⁻¹ ∈ O ∧ z⁻¹ ∈ O := by
  refine ⟨?_, ?_, ?_⟩
  · have := mul_mem (mul_mem h hy) hz
    convert this using 1
    field_simp
  · have := mul_mem (mul_mem h hx) hz
    convert this using 1
    field_simp
  · have := mul_mem (mul_mem h hx) hy
    convert this using 1
    field_simp

/-- If the quotient of a good section by another section lies in the valuation ring, the other
section is good. -/
lemma isGood_of_div_mem {C C' : ι → k} {c c' : k} (h : IsGood P R t O C c)
    (hP' : linComb P C' ≠ 0) (hR' : linComb R C' ≠ 0) (hT' : t - algebraMap k E c' ≠ 0)
    (hdiv : secVal P R t C c / secVal P R t C' c' ∈ O) : IsGood P R t O C' c' := by
  obtain ⟨hP0, hR0, hT0, hP, hR, hT⟩ := h
  have e1 : secVal P R t C c / secVal P R t C' c' =
      (linComb P C' / linComb P C * (linComb R C' / linComb R C) *
        ((t - algebraMap k E c') / (t - algebraMap k E c)))⁻¹ := by
    rw [secVal, secVal, ← mul_div_mul_comm, ← mul_div_mul_comm, inv_div]
  rw [e1] at hdiv
  obtain ⟨h1, h2, h3⟩ := inv_mem_of_mul_inv_mem (linComb_div_mem hO hP) (linComb_div_mem hO hR)
    (sub_div_mem hO hT hT0) hdiv (div_ne_zero hP' hP0) (div_ne_zero hR' hR0) (div_ne_zero hT' hT0)
  rw [inv_div] at h1 h2 h3
  refine ⟨hP', hR', hT', fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have := mul_mem (hP i) h1
    rwa [div_mul_div_cancel₀ hP0] at this
  · have := mul_mem (hR i) h2
    rwa [div_mul_div_cancel₀ hR0] at this
  · have := mul_mem hT h3
    rwa [← mul_div_assoc, inv_mul_cancel₀ hT0, one_div] at this

end Good

section Quotients

/-- The base section: the one of index `n`. -/
abbrev baseIdx (n : ℕ) : Fin (n + 2) := (Fin.last n).castSucc

variable {k E ι : Type u} [Field k] [Field E] [Algebra k E] [Fintype ι] {n : ℕ} (P R : ι → E)
  (t : E) (C : Fin (n + 2) → ι → k) (c : Fin (n + 2) → k)

/-- The quotients of the sections by the base section. -/
noncomputable def quot (j : Fin (n + 1)) : E :=
  secVal P R t (C ((baseIdx n).succAbove j)) (c ((baseIdx n).succAbove j)) /
    secVal P R t (C (baseIdx n)) (c (baseIdx n))

/-- The sections are not zero, and at each valuation ring that contains `k` at least one of them is
good. -/
structure IsGeneral : Prop where
  ne_zero_left : ∀ s, linComb P (C s) ≠ 0
  ne_zero_right : ∀ s, linComb R (C s) ≠ 0
  ne_zero_t : ∀ s, t - algebraMap k E (c s) ≠ 0
  exists_isGood : ∀ O : ValuationSubring E, (∀ a : k, algebraMap k E a ∈ O) →
    ∃ s, IsGood P R t O (C s) (c s)

variable {P R t C c} (h : IsGeneral P R t C c)

include h

lemma IsGeneral.secVal_ne_zero (s : Fin (n + 2)) : secVal P R t (C s) (c s) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (h.ne_zero_left s) (h.ne_zero_right s)) (h.ne_zero_t s)

lemma IsGeneral.quot_ne_zero (j : Fin (n + 1)) : quot P R t C c j ≠ 0 :=
  div_ne_zero (h.secVal_ne_zero _) (h.secVal_ne_zero _)

/-- If all quotients lie in the valuation ring, the base section is good. -/
lemma IsGeneral.isGood_base {O : ValuationSubring E} (hO : ∀ a : k, algebraMap k E a ∈ O)
    (hq : ∀ j, quot P R t C c j ∈ O) : IsGood P R t O (C (baseIdx n)) (c (baseIdx n)) := by
  obtain ⟨s, hs⟩ := h.exists_isGood O hO
  by_cases hsb : s = baseIdx n
  · rwa [hsb] at hs
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hsb
    exact isGood_of_div_mem hO hs (h.ne_zero_left _) (h.ne_zero_right _) (h.ne_zero_t _) (hq j)

/-- If the base section is good and a quotient is a unit, the section of the quotient is good. -/
lemma IsGeneral.isGood_of_inv_mem {O : ValuationSubring E} (hO : ∀ a : k, algebraMap k E a ∈ O)
    (hb : IsGood P R t O (C (baseIdx n)) (c (baseIdx n))) {j : Fin (n + 1)}
    (hj : (quot P R t C c j)⁻¹ ∈ O) :
    IsGood P R t O (C ((baseIdx n).succAbove j)) (c ((baseIdx n).succAbove j)) := by
  rw [quot, inv_div] at hj
  exact isGood_of_div_mem hO hb (h.ne_zero_left _) (h.ne_zero_right _) (h.ne_zero_t _) hj

/-- If the base section is not good and the quotients divide each other, all the other sections are
good. -/
lemma IsGeneral.isGood_of_not_base {O : ValuationSubring E} (hO : ∀ a : k, algebraMap k E a ∈ O)
    (hb : ¬ IsGood P R t O (C (baseIdx n)) (c (baseIdx n)))
    (hq : ∀ i j, quot P R t C c i / quot P R t C c j ∈ O) (j : Fin (n + 1)) :
    IsGood P R t O (C ((baseIdx n).succAbove j)) (c ((baseIdx n).succAbove j)) := by
  obtain ⟨s, hs⟩ := h.exists_isGood O hO
  by_cases hsb : s = baseIdx n
  · rw [hsb] at hs
    exact absurd hs hb
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hsb
    refine isGood_of_div_mem hO hs (h.ne_zero_left _) (h.ne_zero_right _) (h.ne_zero_t _) ?_
    have := hq i j
    rwa [quot, quot, div_div_div_cancel_right₀ (h.secVal_ne_zero _)] at this

/-- The quotients `Pᵢ / P`, `(t - c)⁻¹` are algebraic over the field generated by the quotients of
the sections. -/
lemma IsGeneral.isAlgebraic_of_mem {y : E}
    (hy : (∃ i, y = P i / linComb P (C (baseIdx n))) ∨ y = (t - algebraMap k E (c (baseIdx n)))⁻¹) :
    IsAlgebraic (IntermediateField.adjoin k (Set.range (quot P R t C c))) y := by
  set K₀ := IntermediateField.adjoin k (Set.range (quot P R t C c)) with hK₀
  by_contra hna
  have hni : y ∉ (integralClosure K₀ E).toSubring := fun hi ↦ hna hi.isAlgebraic
  have : IsIntegrallyClosedIn (integralClosure K₀ E).toSubring E :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure K₀ E) E)
  obtain ⟨V, hV, hyV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hni
  have hKV (x : K₀) : (x : E) ∈ V := hV ((integralClosure K₀ E).algebraMap_mem x)
  have hO (a : k) : algebraMap k E a ∈ V := hKV (algebraMap k K₀ a)
  have hb := h.isGood_base hO fun j ↦ hKV ⟨_, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  rcases hy with ⟨i, rfl⟩ | rfl
  · exact hyV (hb.2.2.2.1 i)
  · exact hyV hb.2.2.2.2.2

variable (hgen : Algebra.IsAlgebraic (IntermediateField.adjoin k
    (Set.range (fun i ↦ P i / linComb P (C (baseIdx n))) ∪
      {(t - algebraMap k E (c (baseIdx n)))⁻¹})) E)
  (htr : Algebra.trdeg k E = (n + 1 : ℕ))

include hgen

/-- `E` is algebraic over the field generated by the quotients of the sections. -/
lemma IsGeneral.isAlgebraic :
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (quot P R t C c))) E := by
  set K₀ := IntermediateField.adjoin k (Set.range (quot P R t C c)) with hK₀
  -- the elements algebraic over `K₀` form a field
  let A : IntermediateField K₀ E := algebraicClosure K₀ E
  have hle : IntermediateField.adjoin k (Set.range (fun i ↦ P i / linComb P (C (baseIdx n))) ∪
      {(t - algebraMap k E (c (baseIdx n)))⁻¹}) ≤ A.restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨i, rfl⟩ | hy)
    · exact mem_algebraicClosure_iff.2 (h.isAlgebraic_of_mem (Or.inl ⟨i, rfl⟩))
    · exact mem_algebraicClosure_iff.2 (h.isAlgebraic_of_mem (Or.inr hy))
  refine ⟨fun y ↦ ?_⟩
  have hy : IsAlgebraic (IntermediateField.adjoin k (Set.range (fun i ↦ P i / linComb P
      (C (baseIdx n))) ∪ {(t - algebraMap k E (c (baseIdx n)))⁻¹})) y := hgen.isAlgebraic y
  obtain ⟨p, hp0, hp⟩ := hy
  have hyA : IsAlgebraic A y := by
    let φ : IntermediateField.adjoin k (Set.range (fun i ↦ P i / linComb P (C (baseIdx n))) ∪
        {(t - algebraMap k E (c (baseIdx n)))⁻¹}) →+* A := (IntermediateField.inclusion hle).toRingHom
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  have : Algebra.IsAlgebraic K₀ A := inferInstanceAs (Algebra.IsAlgebraic K₀ (algebraicClosure K₀ E))
  exact hyA.restrictScalars K₀

include htr

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **The quotients of the sections form a transcendence basis of `E`.** -/
theorem IsGeneral.isTranscendenceBasis : IsTranscendenceBasis k (quot P R t C c) := by
  have h1 := h.isAlgebraic hgen
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (quot P R t C c))) E := by
    have h3 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (quot P R t C c)))
        (IntermediateField.adjoin k (Set.range (quot P R t C c))) := inferInstance
    exact Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range (quot P R t C c))) _
  refine Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k _ ?_
  rw [htr]
  simp

variable (hfg : Algebra.EssFiniteType k E)

/-- `E` as an extension of `k(x₀, …, x_n)`, through the quotients of the sections. -/
@[reducible] noncomputable def IsGeneral.quotientAlgebra : Algebra (RatN k (n + 1)) E :=
  (IsFractionRing.lift (A := PolN k (n + 1)) (K := RatN k (n + 1)) (L := E)
    (g := (aeval fun j : ULift.{u} (Fin (n + 1)) ↦ quot P R t C c j.down).toRingHom) (by
      have h1 := (h.isTranscendenceBasis hgen htr).1
      have h2 : AlgebraicIndependent k fun j : ULift.{u} (Fin (n + 1)) ↦ quot P R t C c j.down :=
        h1.comp ULift.down ULift.down_injective
      exact h2)).toAlgebra

lemma IsGeneral.quotientAlgebra_algebraMap (a : PolN k (n + 1)) :
    (h.quotientAlgebra hgen htr).algebraMap (algebraMap (PolN k (n + 1)) (RatN k (n + 1)) a) =
      aeval (fun j : ULift.{u} (Fin (n + 1)) ↦ quot P R t C c j.down) a :=
  IsFractionRing.lift_algebraMap _ _

lemma IsGeneral.isScalarTower_quotientAlgebra :
    letI := h.quotientAlgebra hgen htr
    IsScalarTower k (RatN k (n + 1)) E := by
  let _ := h.quotientAlgebra hgen htr
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  rw [IsScalarTower.algebraMap_apply k (PolN k (n + 1)) (RatN k (n + 1))]
  refine Eq.trans ?_ (h.quotientAlgebra_algebraMap hgen htr _).symm
  rw [MvPolynomial.algebraMap_eq, aeval_C]

include hfg in
/-- **`E` is a finite extension of `k(x₀, …, x_n)`.** -/
theorem IsGeneral.finiteDimensional_quotientAlgebra [CharZero k] :
    letI := h.quotientAlgebra hgen htr
    FiniteDimensional (RatN k (n + 1)) E := by
  let _ := h.quotientAlgebra hgen htr
  have := h.isScalarTower_quotientAlgebra hgen htr
  have : CharZero (RatN k (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap k (RatN k (n + 1))).injective
  have h1 := h.isAlgebraic hgen
  have halg : Algebra.IsAlgebraic (RatN k (n + 1)) E := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨p, hp0, hp⟩ := h1.isAlgebraic y
    -- the subfield generated by the quotients is the image of `k(x)`
    have hle : IntermediateField.adjoin k (Set.range (quot P R t C c)) ≤
        (⊥ : IntermediateField (RatN k (n + 1)) E).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      refine IntermediateField.mem_bot.2 ⟨algebraMap (PolN k (n + 1)) _ (X (ULift.up j)), ?_⟩
      refine (h.quotientAlgebra_algebraMap hgen htr _).trans ?_
      rw [aeval_X]
    have hy : IsAlgebraic (⊥ : IntermediateField (RatN k (n + 1)) E) y := by
      let φ : IntermediateField.adjoin k (Set.range (quot P R t C c)) →+*
          (⊥ : IntermediateField (RatN k (n + 1)) E) := (IntermediateField.inclusion hle).toRingHom
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
    exact hy.restrictScalars _
  have : Algebra.EssFiniteType (RatN k (n + 1)) E := Algebra.EssFiniteType.of_comp k _ _
  have : Algebra.IsSeparable (RatN k (n + 1)) E := inferInstance
  have : Algebra.FormallyUnramified (RatN k (n + 1)) E :=
    Algebra.FormallyUnramified.of_isSeparable _ _
  exact Algebra.FormallyUnramified.finite_of_free _ _

end Quotients

end SGA.SGA1.ExposeXI
