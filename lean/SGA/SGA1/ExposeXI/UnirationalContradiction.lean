/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalCochains

/-!
# The main computation for XI.1.4

Let `X` be a smooth projective variety of dimension `n` with function field `F`, and `E ⊇ F` a
field of transcendence degree `n + 1` with a second embedding `r : F → E` and an element `t`. The
two embeddings agree at `t = ∞`; at `t = 0` the second one is constant. `SectionData` lists what is
needed, in terms of general linear forms on `X` and of subrings of `F`.

`false_of_cocycles`: a cocycle `a` of degree `≥ 1` of `𝒪_X`, normalized to be `0` at the constant
point, and a cocycle `b` of `n`-forms cannot have a product that differs from the standard form
`dlog(ℓ₁/ℓ₀) ∧ … ∧ dlog(ℓ_n/ℓ_{n-1})` by a coboundary.
-/

universe u

open MvPolynomial WithZero KaehlerDifferential
open SGA.SGA1.ExposeXI.RegularForms

namespace SGA.SGA1.ExposeXI

section Data

-- All the statements below are about the same data.
set_option linter.unusedSectionVars false

variable {k F E ι : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [Fintype ι]

/-- Linear combinations and the embedding `F ⊆ E`. -/
lemma linComb_algebraMap (Λ : ι → F) (C : ι → k) :
    linComb (fun i ↦ algebraMap F E (Λ i)) C = algebraMap F E (linComb Λ C) := by
  rw [linComb, linComb, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

/-- Linear combinations and an embedding `r : F → E`. -/
lemma linComb_algHom (r : F →ₐ[k] E) (Λ : ι → F) (C : ι → k) :
    linComb (fun i ↦ r (Λ i)) C = r (linComb Λ C) := by
  rw [linComb, linComb, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul r _ _).symm

/-- The data of the main computation: see the header. `A I` is the ring of functions on the open
subset of `X` where the linear forms of index in `I` are not zero. -/
structure SectionData (n : ℕ) (Λ : ι → F) (r : F →ₐ[k] E) (t : E) (C : Fin (n + 2) → ι → k)
    (c : Fin (n + 2) → k) (A : Finset (Fin (n + 2)) → Subalgebra k F) : Prop where
  general : IsGeneral (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t C c
  transcendental : Transcendental F t
  trdeg_left : Algebra.trdeg k F = n
  trdeg_right : Algebra.trdeg k E = (n + 1 : ℕ)
  essFiniteType : Algebra.EssFiniteType k E
  gen : Algebra.IsAlgebraic (IntermediateField.adjoin k
    (Set.range (fun i ↦ algebraMap F E (Λ i) / linComb (fun i ↦ algebraMap F E (Λ i))
      (C (baseIdx n))) ∪ {(t - algebraMap k E (c (baseIdx n)))⁻¹})) E
  gen_left : ∀ s, Algebra.IsAlgebraic (IntermediateField.adjoin k
    (Set.range fun i ↦ Λ i / linComb Λ (C s))) F
  left : ∀ O : ValuationSubring E, (∀ a : k, algebraMap k E a ∈ O) → ∀ I : Finset (Fin (n + 2)),
    I.Nonempty → (∀ s ∈ I, ∀ i, algebraMap F E (Λ i / linComb Λ (C s)) ∈ O) →
    ∀ a ∈ A I, algebraMap F E a ∈ O
  right : ∀ O : ValuationSubring E, (∀ a : k, algebraMap k E a ∈ O) → ∀ I : Finset (Fin (n + 2)),
    I.Nonempty → (∀ s ∈ I, ∀ i, r (Λ i / linComb Λ (C s)) ∈ O) → ∀ a ∈ A I, r a ∈ O
  frac : ∀ I : Finset (Fin (n + 2)), I.Nonempty → ∀ x : F, ∃ a ∈ A I, ∃ b ∈ A I, b ≠ 0 ∧ x = a / b
  ratio : ∀ (I : Finset (Fin (n + 2))) (s s'), s ∈ I → s' ∈ I →
    linComb Λ (C s) / linComb Λ (C s') ∈ A I
  pole : ∀ v : Valuation E ℤᵐ⁰, (∀ a : k, a ≠ 0 → v (algebraMap k E a) = 1) → 1 < v t →
    (∀ x : F, v (algebraMap F E x) ≤ 1) → ∀ x : F, v (algebraMap F E x - r x) < 1

end Data

section Consequences

-- All the statements below are about the same data.
set_option linter.unusedSectionVars false

variable {k F E ι : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [Fintype ι] {n : ℕ} {Λ : ι → F} {r : F →ₐ[k] E} {t : E}
  {C : Fin (n + 2) → ι → k} {c : Fin (n + 2) → k} {A : Finset (Fin (n + 2)) → Subalgebra k F}
  (h : SectionData n Λ r t C c A)

include h

lemma SectionData.ne_zero (s : Fin (n + 2)) : linComb Λ (C s) ≠ 0 := by
  have := h.general.ne_zero_left s
  rw [linComb_algebraMap] at this
  exact fun h0 ↦ this (by rw [h0, map_zero])

lemma SectionData.sub_ne_zero (a : k) : t - algebraMap k E a ≠ 0 := by
  intro h0
  apply h.transcendental
  rw [sub_eq_zero] at h0
  rw [h0, IsScalarTower.algebraMap_apply k F E]
  exact isAlgebraic_algebraMap _

/-- The functions are integers where the sections are good, for the first embedding. -/
lemma SectionData.left_mem {O : ValuationSubring E} (hO : ∀ a : k, algebraMap k E a ∈ O)
    {I : Finset (Fin (n + 2))} (hI : I.Nonempty)
    (hgood : ∀ s ∈ I, IsGood (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t O (C s) (c s))
    {a : F} (ha : a ∈ A I) : algebraMap F E a ∈ O := by
  refine h.left O hO I hI (fun s hs i ↦ ?_) a ha
  have := (hgood s hs).2.2.2.1 i
  rwa [linComb_algebraMap, ← map_div₀] at this

/-- The functions are integers where the sections are good, for the second embedding. -/
lemma SectionData.right_mem {O : ValuationSubring E} (hO : ∀ a : k, algebraMap k E a ∈ O)
    {I : Finset (Fin (n + 2))} (hI : I.Nonempty)
    (hgood : ∀ s ∈ I, IsGood (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t O (C s) (c s))
    {a : F} (ha : a ∈ A I) : r a ∈ O := by
  refine h.right O hO I hI (fun s hs i ↦ ?_) a ha
  have := (hgood s hs).2.2.2.2.1 i
  rwa [linComb_algHom, ← map_div₀] at this

omit h in
lemma const_mem_valuationSubring {v : Valuation E ℤᵐ⁰}
    (hv : ∀ a : k, a ≠ 0 → v (algebraMap k E a) = 1) (a : k) :
    algebraMap k E a ∈ v.valuationSubring := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]; exact zero_mem _
  · exact (hv a ha).le

end Consequences

section Family

-- All the statements below are about the same data.
set_option linter.unusedSectionVars false

variable {k F E ι : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [Fintype ι] {n : ℕ} {Λ : ι → F} {r : F →ₐ[k] E} {t : E}
  {C : Fin (n + 2) → ι → k} {c : Fin (n + 2) → k} {A : Finset (Fin (n + 2)) → Subalgebra k F}
  (h : SectionData n Λ r t C c A)

/-- The linear forms `ℓ₀, …, ℓ_n`. -/
noncomputable def linForms (Λ : ι → F) (C : Fin (n + 2) → ι → k) (s : Fin (n + 1)) : F :=
  linComb Λ (C s.castSucc)

/-- The quotient `(t - c_{n+1}) / (t - c_n)`. -/
noncomputable def lastQuot (t : E) (c : Fin (n + 2) → k) : E :=
  (t - algebraMap k E (c (Fin.last (n + 1)))) / (t - algebraMap k E (c (baseIdx n)))

lemma baseIdx_succAbove_castSucc (i : Fin n) :
    (baseIdx n).succAbove i.castSucc = i.castSucc.castSucc := by
  rw [Fin.succAbove_of_castSucc_lt]
  exact Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last i)

lemma baseIdx_succAbove_last : (baseIdx n).succAbove (Fin.last n) = Fin.last (n + 1) := by
  rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last]

variable [Algebra (RatField k n) E]
  (hξ : ∀ j : Fin (n + 1), coordE k E j =
    quot (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t C c j)

include h hξ

/-- An element which lies in all valuation rings that contain the coordinates is integral. -/
lemma SectionData.isIntegralElem {x : E}
    (hx : ∀ V : ValuationSubring E, (∀ a, polToM k (n + 1) E a ∈ V) → x ∈ V) :
    (polToM k (n + 1) E).IsIntegralElem x := by
  let _ : Algebra (PolN k (n + 1)) E := (polToM k (n + 1) E).toAlgebra
  by_contra hna
  have hni : x ∉ (integralClosure (PolN k (n + 1)) E).toSubring := fun hi ↦ hna hi
  have : IsIntegrallyClosedIn (integralClosure (PolN k (n + 1)) E).toSubring E :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure (PolN k (n + 1)) E) E)
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hni
  exact hxV (hx V fun a ↦ hV ((integralClosure (PolN k (n + 1)) E).algebraMap_mem a))

variable [IsScalarTower k (RatField k n) E]

omit h hξ [Algebra F E] [IsScalarTower k F E] [Field F] [Algebra k F] in
lemma const_mem_of_polToM {V : ValuationSubring E} (hV : ∀ a, polToM k (n + 1) E a ∈ V) (a : k) :
    algebraMap k E a ∈ V := by
  have := hV (algebraMap k (PolN k (n + 1)) a)
  rw [IsScalarTower.algebraMap_apply k (RatField k n) E,
    IsScalarTower.algebraMap_apply k (PolRing k n) (RatField k n)]
  exact this

/-- At a valuation ring that contains the coordinates, the base section is good. -/
lemma SectionData.isGood_base {V : ValuationSubring E} (hV : ∀ a, polToM k (n + 1) E a ∈ V) :
    IsGood (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t V (C (baseIdx n))
      (c (baseIdx n)) :=
  h.general.isGood_base (const_mem_of_polToM hV) fun j ↦ by
    rw [← hξ]
    exact hV _

/-- The three quotients of a section by the base section are integral. -/
lemma SectionData.integral_quotients (s : Fin (n + 2)) :
    (polToM k (n + 1) E).IsIntegralElem (algebraMap F E (linComb Λ (C s) /
      linComb Λ (C (baseIdx n)))) ∧
    (polToM k (n + 1) E).IsIntegralElem (r (linComb Λ (C s) / linComb Λ (C (baseIdx n)))) ∧
    (polToM k (n + 1) E).IsIntegralElem ((t - algebraMap k E (c s)) /
      (t - algebraMap k E (c (baseIdx n)))) := by
  refine ⟨h.isIntegralElem hξ fun V hV ↦ ?_, h.isIntegralElem hξ fun V hV ↦ ?_,
    h.isIntegralElem hξ fun V hV ↦ ?_⟩
  · obtain ⟨-, -, -, hP, -, -⟩ := h.isGood_base hξ hV
    have := linComb_div_mem (const_mem_of_polToM hV) (C' := C s) hP
    rwa [linComb_algebraMap, linComb_algebraMap, ← map_div₀] at this
  · obtain ⟨-, -, -, -, hR, -⟩ := h.isGood_base hξ hV
    have := linComb_div_mem (const_mem_of_polToM hV) (C' := C s) hR
    rwa [linComb_algHom, linComb_algHom, ← map_div₀] at this
  · obtain ⟨-, -, h0, -, -, hT⟩ := h.isGood_base hξ hV
    exact sub_div_mem (const_mem_of_polToM hV) hT h0

omit h hξ in
/-- A quotient of sections, as a product of three quotients. -/
lemma quot_eq_mul (j : Fin (n + 1)) :
    quot (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t C c j =
      algebraMap F E (linComb Λ (C ((baseIdx n).succAbove j)) / linComb Λ (C (baseIdx n))) *
        r (linComb Λ (C ((baseIdx n).succAbove j)) / linComb Λ (C (baseIdx n))) *
        ((t - algebraMap k E (c ((baseIdx n).succAbove j))) /
          (t - algebraMap k E (c (baseIdx n)))) := by
  rw [quot, secVal, secVal, linComb_algebraMap, linComb_algebraMap, linComb_algHom, linComb_algHom,
    map_div₀, map_div₀, mul_div_mul_comm, mul_div_mul_comm]

/-- The family `ℓ₀/ℓ_n, …, ℓ_{n-1}/ℓ_n, (t - c_{n+1})/(t - c_n)` is admissible. -/
lemma SectionData.isAdmissible :
    IsAdmissible k (n + 1) E (logFamily (linForms Λ C) (lastQuot t c)) := by
  intro j
  have hj : coordN k (n + 1) E j =
      quot (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t C c j := hξ j
  rw [hj, quot_eq_mul]
  obtain ⟨h1, h2, h3⟩ := h.integral_quotients hξ ((baseIdx n).succAbove j)
  have hmul {x y : E} (hx : (polToM k (n + 1) E).IsIntegralElem x)
      (hy : (polToM k (n + 1) E).IsIntegralElem y) :
      (polToM k (n + 1) E).IsIntegralElem (x * y) := RingHom.IsIntegralElem.mul _ hx hy
  induction j using Fin.lastCases with
  | last =>
    rw [baseIdx_succAbove_last] at h1 h2 h3 ⊢
    have e : logFamily (linForms Λ C) (lastQuot t c) (Fin.last n) = lastQuot t c := by
      simp [logFamily]
    rw [e]
    refine ⟨div_ne_zero (h.sub_ne_zero _) (h.sub_ne_zero _), h3, _, hmul h1 h2, ?_⟩
    rw [lastQuot]
    ring
  | cast i =>
    rw [baseIdx_succAbove_castSucc] at h1 h2 h3 ⊢
    have e : logFamily (linForms Λ C) (lastQuot t c) i.castSucc =
        algebraMap F E (linComb Λ (C i.castSucc.castSucc) / linComb Λ (C (baseIdx n))) := by
      simp [logFamily, linForms]
    rw [e]
    refine ⟨?_, h1, _, hmul h2 h3, (mul_assoc _ _ _).symm⟩
    simpa using ⟨h.ne_zero _, h.ne_zero _⟩

/-- The members of the family have a common zero. -/
lemma SectionData.exists_common_zero (hn : 1 ≤ n) :
    ∃ V : ValuationSubring E, (∀ a, polToM k (n + 1) E a ∈ V) ∧
      ∀ i, logFamily (linForms Λ C) (lastQuot t c) i ∈ V.nonunits := by
  -- a valuation ring of `F` at which `ℓ₀` is not good, but divides `ℓ₁, …, ℓ_{n-1}`
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let ℓ (s : Fin (m + 1 + 2)) : F := linComb Λ (C s)
  have hℓ (s) : ℓ s ≠ 0 := h.ne_zero s
  let g (j : Fin m) : F := ℓ j.succ.castSucc.castSucc / ℓ 0
  let K₁ := IntermediateField.adjoin k (Set.range g)
  obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ IsAlgebraic K₁ (Λ i / ℓ 0) := by
    by_contra! hall
    -- then `F` is algebraic over `K₁`
    let B : IntermediateField K₁ F := algebraicClosure K₁ F
    have hle : IntermediateField.adjoin k (Set.range fun i ↦ Λ i / linComb Λ (C 0)) ≤
        B.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.2 (hall i)
    have halg : Algebra.IsAlgebraic K₁ F := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨p, hp0, hp⟩ := (h.gen_left 0).isAlgebraic y
      have hyB : IsAlgebraic B y := by
        let φ : IntermediateField.adjoin k (Set.range fun i ↦ Λ i / linComb Λ (C 0)) →+* B :=
          (IntermediateField.inclusion hle).toRingHom
        refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hp
      have : Algebra.IsAlgebraic K₁ B := inferInstanceAs (Algebra.IsAlgebraic K₁
        (algebraicClosure K₁ F))
      exact hyB.restrictScalars K₁
    have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range g)) F := by
      open scoped IntermediateField.algebraAdjoinAdjoin in
      have h3 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range g)) K₁ := inferInstance
      open scoped IntermediateField.algebraAdjoinAdjoin in
      exact Algebra.IsAlgebraic.trans _ K₁ _
    have h4 := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range g)
    rw [h.trdeg_left] at h4
    have h5 : Cardinal.mk (Set.range g) ≤ (m : Cardinal.{u}) := by
      have := Cardinal.mk_range_le_lift (f := g)
      simpa using this
    have h6 : m + 1 ≤ m := by exact_mod_cast h4.trans h5
    omega
  have hni : Λ i₀ / ℓ 0 ∉ (integralClosure K₁ F).toSubring := fun hi ↦ hi₀ hi.isAlgebraic
  have : IsIntegrallyClosedIn (integralClosure K₁ F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure K₁ F) F)
  obtain ⟨O, hO, hO'⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hni
  have hKO (x : K₁) : (x : F) ∈ O := hO ((integralClosure K₁ F).algebraMap_mem x)
  have hkO (a : k) : algebraMap k F a ∈ O := hKO (algebraMap k K₁ a)
  -- extend it to `E`, with `t ≡ c_{n + 1}`
  set d := c (Fin.last (m + 1 + 1)) with hd
  let φ : Polynomial O →+* E := Polynomial.eval₂RingHom ((algebraMap F E).comp O.subtype) t
  let ψ : Polynomial O →+* IsLocalRing.ResidueField O :=
    Polynomial.eval₂RingHom (IsLocalRing.residue O) (IsLocalRing.residue O ⟨_, hkO d⟩)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply h.transcendental
    refine ⟨p.map O.subtype, (Polynomial.map_ne_zero_iff O.subtype_injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  have hker : RingHom.ker φ.rangeRestrict ≤ RingHom.ker ψ := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    have h1 : φ p = 0 := congrArg Subtype.val hp
    rw [hφ (h1.trans (map_zero _).symm)]
    exact zero_mem _
  have hψ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hprime : (Ideal.map φ.rangeRestrict (RingHom.ker ψ)).IsPrime :=
    Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective hker
  obtain ⟨V, hVR, hVP⟩ := exists_valuationSubring_of_prime φ.range
    (Ideal.map φ.rangeRestrict (RingHom.ker ψ))
  have hVF (x : F) (hx : x ∈ O) : algebraMap F E x ∈ V :=
    hVR _ ⟨Polynomial.C ⟨x, hx⟩, by simp [φ]⟩
  have hVk (a : k) : algebraMap k E a ∈ V := by
    rw [IsScalarTower.algebraMap_apply k F E]
    exact hVF _ (hkO a)
  have hVn (x : F) (hx : x ∈ O.nonunits) : algebraMap F E x ∈ V.nonunits := by
    obtain ⟨hxO, hx'⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).1 hx
    have h1 : Polynomial.C (⟨x, hxO⟩ : O) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker]
      simpa [ψ] using (IsLocalRing.residue_eq_zero_iff _).2 hx'
    have := (hVP (φ.rangeRestrict _)).1 (Ideal.mem_map_of_mem _ h1)
    simpa [φ] using this
  have hVt : t - algebraMap k E d ∈ V.nonunits := by
    have h1 : (Polynomial.X - Polynomial.C (⟨_, hkO d⟩ : O)) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker]
      simp [ψ]
    have h2 := (hVP (φ.rangeRestrict _)).1 (Ideal.mem_map_of_mem _ h1)
    have h3 : φ (Polynomial.X - Polynomial.C (⟨_, hkO d⟩ : O)) = t - algebraMap k E d := by
      simp [φ, IsScalarTower.algebraMap_apply k F E]
    rw [← h3]
    exact h2
  -- an element of `V` which is a unit is not a non-unit
  have hnu {x : E} (hx : x ∈ V.nonunits) (hx0 : x ≠ 0) : x⁻¹ ∉ V := by
    intro hx'
    obtain ⟨hxV, hxm⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).1 hx
    exact (IsLocalRing.mem_maximalIdeal _).1 hxm
      (IsUnit.of_mul_eq_one (⟨_, hx'⟩ : V) (Subtype.ext (mul_inv_cancel₀ hx0)))
  have hnu' {x : E} (hx : x ∈ V) (hx' : x⁻¹ ∉ V) : x ∈ V.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    refine ⟨hx, (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ hx' ?_⟩
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
    have hy' : x * (y : E) = 1 := congrArg Subtype.val hy
    rw [← eq_inv_of_mul_eq_one_right hy']
    exact y.2
  -- `Λ i₀ / ℓ₀` is not in `V`
  have hΛ0 : Λ i₀ / ℓ 0 ≠ 0 := fun h0 ↦ hO' (by rw [h0]; exact zero_mem _)
  have hbad0 : algebraMap F E (Λ i₀ / ℓ 0) ∉ V := by
    intro hmem
    have hinvO : (Λ i₀ / ℓ 0)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hO'
    have h1 : (Λ i₀ / ℓ 0)⁻¹ ∈ O.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
      refine ⟨hinvO, (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ hO' ?_⟩
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
      have hy' : (Λ i₀ / ℓ 0)⁻¹ * (y : F) = 1 := congrArg Subtype.val hy
      rw [← inv_inv (Λ i₀ / ℓ 0), ← eq_inv_of_mul_eq_one_right hy']
      exact y.2
    have h2 := hnu (hVn _ h1) (by
      rw [Ne, map_eq_zero]
      exact inv_ne_zero hΛ0)
    rw [map_inv₀, inv_inv] at h2
    exact h2 hmem
  -- the quotients of `ℓ₀, …, ℓ_{n-1}` are units
  have hunit (i : Fin (m + 1)) : algebraMap F E (ℓ i.castSucc.castSucc / ℓ 0) ∈ V ∧
      algebraMap F E (ℓ 0 / ℓ i.castSucc.castSucc) ∈ V := by
    have hmemK : ℓ i.castSucc.castSucc / ℓ 0 ∈ K₁ := by
      induction i using Fin.cases with
      | zero =>
        have : ℓ (0 : Fin (m + 1)).castSucc.castSucc / ℓ 0 = 1 := div_self (hℓ 0)
        rw [this]
        exact one_mem _
      | succ j => exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
    refine ⟨hVF _ (hKO ⟨_, hmemK⟩), hVF _ ?_⟩
    have hinv : ℓ 0 / ℓ i.castSucc.castSucc ∈ K₁ := by
      rw [← inv_div]
      exact inv_mem hmemK
    exact hKO ⟨_, hinv⟩
  have hbad (i : Fin (m + 1)) : algebraMap F E (Λ i₀ / ℓ i.castSucc.castSucc) ∉ V := by
    intro hmem
    apply hbad0
    have := mul_mem hmem (hunit i).1
    rwa [← map_mul, div_mul_div_cancel₀ (hℓ _)] at this
  -- so the base section is good
  obtain ⟨s, hs⟩ := h.general.exists_isGood V hVk
  have hsb : s = baseIdx (m + 1) := by
    by_contra hne
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    induction j using Fin.lastCases with
    | last =>
      rw [baseIdx_succAbove_last] at hs
      exact hnu hVt (h.sub_ne_zero d) hs.2.2.2.2.2
    | cast i =>
      rw [baseIdx_succAbove_castSucc] at hs
      have h1 := hs.2.2.2.1 i₀
      rw [linComb_algebraMap, ← map_div₀] at h1
      exact hbad i h1
  rw [hsb] at hs
  refine ⟨V, fun a ↦ ?_, fun i ↦ ?_⟩
  · induction a using MvPolynomial.induction_on with
    | C a =>
      have : polToM k (m + 1 + 1) E (MvPolynomial.C a) = algebraMap k E a := by
        rw [IsScalarTower.algebraMap_apply k (RatField k (m + 1)) E,
          IsScalarTower.algebraMap_apply k (PolRing k (m + 1)) (RatField k (m + 1))]
        rfl
      rw [this]
      exact hVk a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      have : polToM k (m + 1 + 1) E (X j) =
          quot (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t C c j.down := hξ j.down
      rw [this]
      exact secVal_div_mem hVk hs
  · induction i using Fin.lastCases with
    | last =>
      have e : logFamily (linForms Λ C) (lastQuot t c) (Fin.last (m + 1)) = lastQuot t c := by
        simp [logFamily]
      rw [e, lastQuot]
      refine hnu' (sub_div_mem hVk hs.2.2.2.2.2 hs.2.2.1) fun hinv ↦ ?_
      apply hnu hVt (h.sub_ne_zero d)
      rw [inv_div] at hinv
      have := mul_mem hs.2.2.2.2.2 hinv
      rwa [← mul_div_assoc, inv_mul_cancel₀ hs.2.2.1, one_div] at this
    | cast i =>
      have e : logFamily (linForms Λ C) (lastQuot t c) i.castSucc =
          algebraMap F E (ℓ i.castSucc.castSucc / ℓ (baseIdx (m + 1))) := by
        simp [logFamily, linForms, ℓ]
      rw [e]
      refine hnu' ?_ fun hinv ↦ ?_
      · have := linComb_div_mem hVk (C' := C i.castSucc.castSucc) hs.2.2.2.1
        rwa [linComb_algebraMap, linComb_algebraMap, ← map_div₀] at this
      · rw [← map_inv₀, inv_div] at hinv
        apply hbad i
        have h1 := hs.2.2.2.1 i₀
        rw [linComb_algebraMap, ← map_div₀] at h1
        have := mul_mem h1 hinv
        rwa [← map_mul, div_mul_div_cancel₀ (hℓ _)] at this

end Family

section Main

variable {k F E ι : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [Fintype ι] {n q q' : ℕ} {Λ : ι → F}
  {r : F →ₐ[k] E} {t : E} {C : Fin (n + 2) → ι → k} {c : Fin (n + 2) → k}
  {A : Finset (Fin (n + 2)) → Subalgebra k F}

/-- The sections of index `≤ q + 1`, without the one of index `i`. -/
def frontSet (n q i : ℕ) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun s ↦ s.val ≤ q + 1 ∧ s.val ≠ i

/-- The sections of index `≥ q`, without the one of index `q + i`. -/
def backSet (n q i : ℕ) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun s ↦ q ≤ s.val ∧ s.val ≠ q + i

/-- The sections of index `≤ n`, without the one of index `i`. -/
def lowSet (n i : ℕ) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun s ↦ s.val ≤ n ∧ s.val ≠ i

/-- **The main computation for XI.1.4.** Let `a` be a cocycle of degree `q ≥ 1` with values in
functions, normalized at the constant point, and `b` a cocycle of degree `q'` with values in forms
of degree `n = q + q'`. Their product does not differ from the standard form by a coboundary. -/
theorem false_of_cocycles (h : SectionData n Λ r t C c A) (hn : 1 ≤ n) (hnq : n = q + q')
    (a : ℕ → F) (b γ : ℕ → ⋀[F]^n Ω[F⁄k])
    (ha0 : ∑ i ∈ Finset.range (q + 2), (-1) ^ i * a i = 0)
    (hb0 : ∑ i ∈ Finset.range (q' + 2), (-1 : ℤ) ^ i • b i = 0)
    (ha : ∀ i ≤ q + 1, a i ∈ A (frontSet n q i))
    (hb : ∀ i ≤ q' + 1, b i ∈ regForms k n (A (backSet n q i)))
    (hγ : ∀ i ≤ n, γ i ∈ regForms k n (A (lowSet n i)))
    (hrel : dlogForm (k := k) (linForms Λ C) =
      a (q + 1) • b (q' + 1) + ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • γ i)
    (hev : ∀ i ≤ q + 1, ∀ v : Valuation E ℤᵐ⁰, (∀ x : k, x ≠ 0 → v (algebraMap k E x) = 1) →
      v t < 1 → (∀ x : F, v (algebraMap F E x) ≤ 1) → v (r (a i)) < 1) : False := by
  -- coordinates
  let _ : Algebra (RatField k n) E := h.general.quotientAlgebra h.gen h.trdeg_right
  have : IsScalarTower k (RatField k n) E :=
    h.general.isScalarTower_quotientAlgebra h.gen h.trdeg_right
  have : FiniteDimensional (RatField k n) E :=
    h.general.finiteDimensional_quotientAlgebra h.gen h.trdeg_right h.essFiniteType
  have : CharZero (RatField k n) := charZero_fractionRing
  have hξ (j : Fin (n + 1)) : coordE k E j =
      quot (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t C c j := by
    refine (h.general.quotientAlgebra_algebraMap h.gen h.trdeg_right _).trans ?_
    rw [aeval_X]
  let D := partials k n E
  have htr : Algebra.trdeg k F ≤ n := h.trdeg_left.le
  have hT (s : Fin (n + 2)) : t - algebraMap k E (c s) ≠ 0 := h.sub_ne_zero _
  have ht0 : t ≠ 0 := by
    have := h.sub_ne_zero 0
    rwa [map_zero, sub_zero] at this
  let last : Fin (n + 2) := Fin.last (n + 1)
  let base : Fin (n + 2) := baseIdx n
  -- general facts at a place
  have hAle (v : Valuation E ℤᵐ⁰) (hv : ∀ x : k, x ≠ 0 → v (algebraMap k E x) = 1) {e : ℕ}
      (hgood : ∀ s : Fin (n + 2), s.val ≠ e → IsGood (fun i ↦ algebraMap F E (Λ i))
        (fun i ↦ r (Λ i)) t v.valuationSubring (C s) (c s)) (I : Finset (Fin (n + 2)))
      (hI : I.Nonempty) (hIe : ∀ s ∈ I, s.val ≠ e) (x : F) (hx : x ∈ A I) :
      v (algebraMap F E x) ≤ 1 ∧ v (r x) ≤ 1 :=
    ⟨h.left_mem (const_mem_valuationSubring hv) hI (fun s hs ↦ hgood s (hIe s hs)) hx,
      h.right_mem (const_mem_valuationSubring hv) hI (fun s hs ↦ hgood s (hIe s hs)) hx⟩
  -- the sets of indices
  have hfront (i : ℕ) : (frontSet n q i).Nonempty := by
    by_cases hi : i = 0
    · exact ⟨⟨1, by omega⟩, by simp [frontSet, hi]⟩
    · exact ⟨⟨0, by omega⟩, by simp [frontSet, Ne.symm hi]⟩
  have hback (i : ℕ) : (backSet n q i).Nonempty := by
    by_cases hi : i = 0
    · exact ⟨⟨q + 1, by omega⟩, by simp [backSet, hi]⟩
    · exact ⟨⟨q, by omega⟩, by simp [backSet, hi]⟩
  have hlow (i : ℕ) : (lowSet n i).Nonempty := by
    by_cases hi : i = 0
    · exact ⟨⟨1, by omega⟩, by simp [lowSet, hi]; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp [lowSet, Ne.symm hi]⟩
  -- regular terms with a function `η` of the index `i`, and a vector `θ`
  have hreg (η : ℕ → E) (θ : Fin (n + 2) → E) (hθ0 : ∀ s, θ s ≠ 0)
      (H : ∀ v : Valuation E ℤᵐ⁰, (∀ x : k, x ≠ 0 → v (algebraMap k E x) = 1) → ∀ s,
        IsGood (fun i ↦ algebraMap F E (Λ i)) (fun i ↦ r (Λ i)) t v.valuationSubring (C s) (c s) →
        ∀ i ≤ q + 1, (v (algebraMap F E (a i)) ≤ 1 ∧ v (r (a i)) ≤ 1) →
        v (η i) ≤ 1 ∧ v (θ s) ≤ 1 ∧
          (v (θ s) = 1 ∨ v (η i) < 1 ∨ ∃ x : F, 1 < v (algebraMap F E x)))
      (e : ℕ) (he : e < n + 2) :
      IsRegularOff k n e (cupTerm D q η b e (logVec D (θ (if e ≤ n then last else base)))) := by
    have hse : (if e ≤ n then last else base).val ≠ e := by
      split_ifs with h1
      · simp only [last, Fin.val_last]; omega
      · simp only [base, baseIdx, Fin.val_castSucc, Fin.val_last]; omega
    by_cases heq : e ≤ q
    · rw [cupTerm, ite_eq_left heq]
      refine isRegularOff_mul_formPair h.general hξ htr (h.frac _ (hback 0)) (hb 0 (by omega))
        (hθ0 _) fun v hv hgood ↦ ?_
      refine ⟨fun x hx ↦ (hAle v hv hgood _ (hback 0) (fun s hs ↦ ?_) x hx).1,
        H v hv _ (hgood _ hse) e (by omega)
          (hAle v hv hgood _ (hfront e) (fun s hs ↦ ?_) _ (ha e (by omega)))⟩
      · simp only [backSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        omega
      · simp only [frontSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact hs.2
    · rw [cupTerm, ite_eq_right heq]
      refine isRegularOff_mul_formPair h.general hξ htr (h.frac _ (hback (e - q)))
        (hb (e - q) (by omega)) (hθ0 _) fun v hv hgood ↦ ?_
      refine ⟨fun x hx ↦ (hAle v hv hgood _ (hback (e - q)) (fun s hs ↦ ?_) x hx).1,
        H v hv _ (hgood _ hse) (q + 1) le_rfl
          (hAle v hv hgood _ (hfront (q + 1)) (fun s hs ↦ ?_) _ (ha (q + 1) le_rfl))⟩
      · simp only [backSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        omega
      · simp only [frontSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        omega
  -- the two vectors
  let θ₁ (s : Fin (n + 2)) : E := (t - algebraMap k E (c s))⁻¹
  let θ₂ (s : Fin (n + 2)) : E := t / (t - algebraMap k E (c s))
  let η₁ (i : ℕ) : E := algebraMap F E (a i) - r (a i)
  let η₂ (i : ℕ) : E := r (a i)
  have hreg₁ := hreg η₁ θ₁ (fun s ↦ inv_ne_zero (hT s)) fun v hv s hs i _ ⟨hi, hi'⟩ ↦ by
    have h1 : v (θ₁ s) ≤ 1 := hs.2.2.2.2.2
    refine ⟨(v.map_sub _ _).trans (max_le hi hi'), h1, ?_⟩
    rcases h1.lt_or_eq with hlt | heq
    · by_cases hall : ∀ x : F, v (algebraMap F E x) ≤ 1
      · refine Or.inr (Or.inl (h.pole v hv ?_ hall _))
        -- `v t > 1`
        have h2 : 1 < v (t - algebraMap k E (c s)) := by
          have : v (θ₁ s) = (v (t - algebraMap k E (c s)))⁻¹ := map_inv₀ _ _
          rw [this] at hlt
          exact (inv_lt_one₀ (zero_lt_iff.2 ((v.ne_zero_iff).2 (hT s)))).1 hlt
        by_contra hle
        rw [not_lt] at hle
        exact absurd ((v.map_sub _ _).trans (max_le hle (const_mem_valuationSubring hv _)))
          (not_le.2 h2)
      · push Not at hall
        exact Or.inr (Or.inr hall)
    · exact Or.inl heq
  have hreg₂ := hreg η₂ θ₂ (fun s ↦ div_ne_zero ht0 (hT s)) fun v hv s hs i hi ⟨_, hi'⟩ ↦ by
    have hτ : v ((t - algebraMap k E (c s))⁻¹) ≤ 1 := hs.2.2.2.2.2
    have e1 : θ₂ s = 1 + algebraMap k E (c s) * (t - algebraMap k E (c s))⁻¹ := by
      have := hT s
      simp only [θ₂]
      field_simp
      ring
    have h1 : v (θ₂ s) ≤ 1 := by
      rw [e1]
      refine (v.map_add _ _).trans (max_le (map_one v).le ?_)
      rw [map_mul]
      exact mul_le_one' (const_mem_valuationSubring hv _) hτ
    refine ⟨hi', h1, ?_⟩
    rcases h1.lt_or_eq with hlt | heq
    · by_cases hall : ∀ x : F, v (algebraMap F E x) ≤ 1
      · refine Or.inr (Or.inl (hev i hi v hv ?_ hall))
        -- `v t < 1`
        have h2 : v (algebraMap k E (c s) * (t - algebraMap k E (c s))⁻¹) = 1 := by
          have e2 : algebraMap k E (c s) * (t - algebraMap k E (c s))⁻¹ = θ₂ s - 1 := by
            rw [e1]; ring
          rw [e2, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ hlt]
        have h3 : 1 ≤ v ((t - algebraMap k E (c s))⁻¹) := by
          rw [map_mul] at h2
          calc (1 : ℤᵐ⁰) = _ := h2.symm
            _ ≤ 1 * v ((t - algebraMap k E (c s))⁻¹) :=
              mul_le_mul' (const_mem_valuationSubring hv _) le_rfl
            _ = _ := one_mul _
        have h4 : v (θ₂ s) = v t * v ((t - algebraMap k E (c s))⁻¹) := by
          rw [← map_mul, ← div_eq_mul_inv]
        rw [h4] at hlt
        calc v t = v t * 1 := (mul_one _).symm
          _ ≤ v t * v ((t - algebraMap k E (c s))⁻¹) := mul_le_mul' le_rfl h3
          _ < 1 := hlt
      · push Not at hall
        exact Or.inr (Or.inr hall)
    · exact Or.inl heq
  -- terms with a unit
  have hunit (e : ℕ) (s s' : Fin (n + 2)) (hs : s.val ≠ e) (hs' : s'.val ≠ e)
      (I : Finset (Fin (n + 2))) (hI : I.Nonempty) (hIe : ∀ s ∈ I, s.val ≠ e)
      (ω : ⋀[F]^n Ω[F⁄k]) (hω : ω ∈ regForms k n (A I)) :
      IsRegularOff k n e (1 * formPair D (logVec D ((t - algebraMap k E (c s)) /
        (t - algebraMap k E (c s')))) ω) := by
    refine isRegularOff_mul_formPair h.general hξ htr (h.frac I hI) hω
      (div_ne_zero (hT s) (hT s')) fun v hv hgood ↦ ?_
    have hO := const_mem_valuationSubring (E := E) hv
    have h1 := sub_div_mem (c' := c s) hO (hgood s' hs').2.2.2.2.2 (hT s')
    have h2 := sub_div_mem (c' := c s') hO (hgood s hs).2.2.2.2.2 (hT s)
    rw [← inv_div, Valuation.mem_valuationSubring_iff, map_inv₀] at h2
    have h3 : v ((t - algebraMap k E (c s)) / (t - algebraMap k E (c s'))) ≠ 0 :=
      (v.ne_zero_iff).2 (div_ne_zero (hT s) (hT s'))
    exact ⟨fun x hx ↦ (hAle v hv hgood I hI hIe x hx).1, (map_one v).le, h1,
      Or.inl (le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2))⟩
  -- the standard form
  have hℓ (s : Fin (n + 1)) : linForms Λ C s ≠ 0 := h.ne_zero _
  let u := logVec D (lastQuot t c)
  let z₀ := formPair D u (dlogForm (k := k) (linForms Λ C))
  have hu : u = logVec D (t - algebraMap k E (c last)) - logVec D (t - algebraMap k E (c base)) :=
    logVec_div D (hT _) (hT _)
  have hu₁ : u = -logVec D (θ₁ last) - -logVec D (θ₁ base) := by
    rw [hu, logVec_inv, logVec_inv, neg_neg, neg_neg]
  have hu₂ : u = -logVec D (θ₂ last) - -logVec D (θ₂ base) := by
    rw [hu, logVec_div D ht0 (hT _), logVec_div D ht0 (hT _)]
    abel
  -- the product of cocycles, as sums of faces
  have hpair (w : Fin (n + 1) → E) (ω : ⋀[F]^n Ω[F⁄k]) :
      formPair D (-w) ω = -formPair D w ω := by
    have := map_neg (formPairHom D ω) w
    exact this
  have hcup (η : ℕ → E) (hη : ∑ i ∈ Finset.range (q + 2), (-1) ^ i * η i = 0)
      (w w' : Fin (n + 1) → E) : η (q + 1) * formPair D (-w - -w') (b (q' + 1)) =
      ∑ e ∈ Finset.range (n + 2), (-1) ^ n * ((-1) ^ e *
        -cupTerm D q η b e (if e ≤ n then w else w')) := by
    have h1 := cupTerm_sub_eq_sum D q q' η b hη hb0 (-w) (-w')
    rw [← hnq] at h1
    have h2 (w : Fin (n + 1) → E) : cupTerm D q η b (n + 1) w =
        η (q + 1) * formPair D w (b (q' + 1)) := by
      rw [cupTerm, ite_eq_right (by omega), show n + 1 - q = q' + 1 by omega]
    rw [h2, h2, ← mul_sub] at h1
    have h3 : formPair D (-w - -w') (b (q' + 1)) =
        formPair D (-w) (b (q' + 1)) - formPair D (-w') (b (q' + 1)) :=
      map_sub (formPairHom D (b (q' + 1))) (-w) (-w')
    rw [h3, h1]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 2
    have h4 (w : Fin (n + 1) → E) : cupTerm D q η b e (-w) = -cupTerm D q η b e w := by
      unfold cupTerm
      split_ifs <;> rw [hpair, mul_neg]
    split_ifs
    · exact h4 w
    · exact h4 w'
  have hη₁ : ∑ i ∈ Finset.range (q + 2), (-1) ^ i * η₁ i = 0 := by
    have e1 := congrArg (algebraMap F E) ha0
    have e2 := congrArg r ha0
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero] at e1 e2
    simp only [η₁, mul_sub, Finset.sum_sub_distrib, e1, e2, sub_zero]
  have hη₂ : ∑ i ∈ Finset.range (q + 2), (-1) ^ i * η₂ i = 0 := by
    have e2 := congrArg r ha0
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero] using e2
  have hz1 := hcup η₁ hη₁ (logVec D (θ₁ last)) (logVec D (θ₁ base))
  have hz2 := hcup η₂ hη₂ (logVec D (θ₂ last)) (logVec D (θ₂ base))
  rw [← hu₁] at hz1
  rw [← hu₂] at hz2
  -- the coboundary
  let prev : Fin (n + 2) := ⟨n - 1, by omega⟩
  let Y₃ (e : ℕ) : E := (-1) ^ e * (if e < n then 1 * formPair D u (γ e) else
    if e = n then 1 * formPair D (logVec D ((t - algebraMap k E (c last)) /
      (t - algebraMap k E (c prev)))) (γ n) else
      1 * formPair D (logVec D ((t - algebraMap k E (c base)) /
        (t - algebraMap k E (c prev)))) (γ n))
  have hz3 : ∑ i ∈ Finset.range (n + 1), (-1) ^ i * formPair D u (γ i) =
      ∑ e ∈ Finset.range (n + 2), Y₃ e := by
    rw [Finset.sum_range_succ _ n, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n]
    have e1 : ∑ e ∈ Finset.range n, Y₃ e = ∑ i ∈ Finset.range n, (-1) ^ i * formPair D u (γ i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Y₃, ite_eq_left (Finset.mem_range.1 hi), one_mul]
    have e2 : Y₃ n = (-1) ^ n * formPair D (logVec D ((t - algebraMap k E (c last)) /
        (t - algebraMap k E (c prev)))) (γ n) := by
      simp only [Y₃, lt_irrefl, ite_false, ite_true, one_mul]
    have e3 : Y₃ (n + 1) = (-1) ^ (n + 1) * formPair D (logVec D ((t - algebraMap k E (c base)) /
        (t - algebraMap k E (c prev)))) (γ n) := by
      simp only [Y₃, one_mul]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e4 : formPair D u (γ n) = formPair D (logVec D ((t - algebraMap k E (c last)) /
        (t - algebraMap k E (c prev)))) (γ n) - formPair D (logVec D
          ((t - algebraMap k E (c base)) / (t - algebraMap k E (c prev)))) (γ n) := by
      rw [hu, logVec_div D (hT _) (hT _), logVec_div D (hT _) (hT _)]
      have := map_sub (formPairHom D (γ n)) (logVec D (t - algebraMap k E (c last)) -
        logVec D (t - algebraMap k E (c prev))) (logVec D (t - algebraMap k E (c base)) -
        logVec D (t - algebraMap k E (c prev)))
      simp only [formPairHom_apply] at this
      rw [← this]
      congr 2
      abel
    rw [e1, e2, e3, e4, pow_succ]
    ring
  -- the sum of all the terms
  let Y (e : ℕ) : E := (-1) ^ n * ((-1) ^ e *
      -cupTerm D q η₁ b e (if e ≤ n then logVec D (θ₁ last) else logVec D (θ₁ base))) +
    (-1) ^ n * ((-1) ^ e *
      -cupTerm D q η₂ b e (if e ≤ n then logVec D (θ₂ last) else logVec D (θ₂ base))) + Y₃ e
  have hzsum : z₀ = ∑ e ∈ Finset.range (n + 2), Y e := by
    have e0 : z₀ = algebraMap F E (a (q + 1)) * formPair D u (b (q' + 1)) +
        ∑ i ∈ Finset.range (n + 1), (-1) ^ i * formPair D u (γ i) := by
      simp only [z₀]
      rw [hrel, map_add, map_smul, Algebra.smul_def, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    have e5 : algebraMap F E (a (q + 1)) = η₁ (q + 1) + η₂ (q + 1) := by
      simp only [η₁, η₂, sub_add_cancel]
    rw [e0, e5, add_mul, hz1, hz2, hz3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hYreg (e : ℕ) (he : e < n + 2) : IsRegularOff k n e (Y e) := by
    have hite (θ : Fin (n + 2) → E) : (if e ≤ n then logVec D (θ last) else logVec D (θ base)) =
        logVec D (θ (if e ≤ n then last else base)) := by
      split_ifs <;> rfl
    refine ((((hite θ₁ ▸ hreg₁ e he).neg.sign e).sign n).add
      (((hite θ₂ ▸ hreg₂ e he).neg.sign e).sign n)).add ?_
    refine IsRegularOff.sign ?_ e
    have hlast : last.val = n + 1 := rfl
    have hbase : base.val = n := rfl
    have hprev : prev.val = n - 1 := rfl
    split_ifs with h1 h2
    · exact hunit e last base (by omega) (by omega) _ (hlow e) (fun s hs ↦ by
        simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact hs.2) _ (hγ e (by omega))
    · rw [h2]
      exact hunit n last prev (by omega) (by omega) _ (hlow n) (fun s hs ↦ by
        simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact hs.2) _ (hγ n (by omega))
    · exact hunit e base prev (by omega) (by omega) _ (hlow n) (fun s hs ↦ by
        simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        omega) _ (hγ n (by omega))
  -- the trace of the standard form is a constant
  have hz₀ : z₀ = (-1) ^ n * logDet D (logFamily (linForms Λ C) (lastQuot t c)) :=
    formPair_dlogForm D (linForms Λ C) hℓ _
  set y := logFamily (linForms Λ C) (lastQuot t c) with hy
  have hlogN : logDetN k (n + 1) E y = logDet D y * ∏ j : Fin (n + 1), coordE k E j :=
    logDet_logPartial y
  have hprod : ∏ j : Fin (n + 1), coordE k E j =
      algebraMap (RatField k n) E (algebraMap (PolRing k n) (RatField k n) (prodX k n)) := by
    rw [prodX, map_prod, map_prod]
  have hsign : ((-1 : RatField k n) ^ n) * (-1) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have htrN : algebraMap (PolRing k n) (RatField k n) (prodX k n) *
      Algebra.trace (RatField k n) E z₀ =
      (-1) ^ n * Algebra.trace (RatField k n) E (logDetN k (n + 1) E y) := by
    have e1 : z₀ = ((-1 : RatField k n) ^ n) • logDet D y := by
      rw [hz₀, Algebra.smul_def, map_pow, map_neg, map_one]
    have e2 : logDetN k (n + 1) E y =
        algebraMap (PolRing k n) (RatField k n) (prodX k n) • logDet D y := by
      rw [hlogN, hprod, mul_comm, Algebra.smul_def]
    have e3 : Algebra.trace (RatField k n) E z₀ =
        (-1) ^ n * Algebra.trace (RatField k n) E (logDet D y) := by
      rw [e1]
      exact (Algebra.trace (RatField k n) E).map_smul _ _
    have e4 : Algebra.trace (RatField k n) E (logDetN k (n + 1) E y) =
        algebraMap (PolRing k n) (RatField k n) (prodX k n) *
          Algebra.trace (RatField k n) E (logDet D y) := by
      rw [e2]
      exact (Algebra.trace (RatField k n) E).map_smul _ _
    rw [e3, e4]
    ring
  -- regularity along all primes
  have hdlogmem : dlogForm (k := k) (linForms Λ C) ∈ regForms k n (A Finset.univ) := by
    rw [dlogForm_eq_smul]
    refine AddSubgroup.subset_closure ⟨_, ?_, _, fun i ↦ ?_, rfl⟩
    · refine prod_mem fun i _ ↦ ?_
      rw [inv_div]
      exact h.ratio _ _ _ (Finset.mem_univ _) (Finset.mem_univ _)
    · exact h.ratio _ _ _ (Finset.mem_univ _) (Finset.mem_univ _)
  have hregz : IsRegularOff k n (n + 2) (1 * z₀) :=
    hunit (n + 2) last base (by simp only [last, Fin.val_last]; omega)
      (by simp only [base, baseIdx, Fin.val_castSucc, Fin.val_last]; omega) Finset.univ
      Finset.univ_nonempty (fun s _ ↦ by have := s.2; omega) _ hdlogmem
  rw [one_mul] at hregz
  have hmemP (π : PolRing k n) (hπ : Prime π) :
      algebraMap (PolRing k n) (RatField k n) (prodX k n) * Algebra.trace (RatField k n) E z₀ ∈
        primeValuationSubring π hπ := by
    by_cases hass : ∃ j : Fin (n + 1), Associated π (X (ULift.up j))
    · obtain ⟨j, hj⟩ := hass
      refine mem_primeValuationSubring_of_associated (prime_coord j) hπ hj.symm ?_
      rw [htrN]
      have := (isDiscreteValuationRing_primeValuationSubring _ (prime_coord (k := k) j)).1
      have h1 : Algebra.trace (RatField k n) E (logDetN k (n + 1) E y) ∈
          primeValuationSubring (X (ULift.up j)) (prime_coord (k := k) j) :=
        trace_mem_of_integral _
          (isDiscreteValuationRing_primeValuationSubring _ (prime_coord (k := k) j)).2
          fun v hv ↦ by
            rw [hlogN]
            exact valuation_logDet_le_one (valuation_logPartial_prime j (prime_coord j) hv) y
      exact mul_mem (pow_mem (neg_mem (one_mem _)) _) h1
    · push Not at hass
      exact mul_mem (algebraMap_mem_primeValuationSubring _ _ _)
        (hregz.prime hπ fun j hj ↦ absurd hj (hass j))
  have hmemI : algebraMap (PolRing k n) (RatField k n) (prodX k n) *
      Algebra.trace (RatField k n) E z₀ ∈ infinityValuationSubring (k := k) (σ := RatVar n) := by
    rw [htrN]
    have := (isDiscreteValuationRing_infinityValuationSubring (k := k) (ULift.up 0 : RatVar n)).1
    have h1 : Algebra.trace (RatField k n) E (logDetN k (n + 1) E y) ∈
        infinityValuationSubring (k := k) (σ := RatVar n) :=
      trace_mem_of_integral _
        (isDiscreteValuationRing_infinityValuationSubring (k := k) (ULift.up 0 : RatVar n)).2
        fun v hv ↦ by
          rw [hlogN]
          exact valuation_logDet_le_one (valuation_logPartial_infinity hv) y
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) h1
  obtain ⟨x, hx⟩ := exists_constant_of_forall_mem _ hmemP hmemI
  -- the constant is zero, and it is not zero
  have hx0 : x = 0 := constant_eq_zero z₀ x hx Y hYreg hzsum
  have hxne : (-1) ^ n * x ≠ 0 := by
    refine constant_ne_zero_of_trace_logDetN (h.isAdmissible hξ) (h.exists_common_zero hξ hn) ?_
    rw [map_mul, ← hx, htrN, map_pow, map_neg, map_one, ← mul_assoc, hsign, one_mul]
  rw [hx0, mul_zero] at hxne
  exact hxne rfl

end Main

end SGA.SGA1.ExposeXI
