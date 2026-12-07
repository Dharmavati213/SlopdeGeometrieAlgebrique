/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalSectionData
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Cocycles on a unirational variety (used for XI.1.4)

Let `F ⊇ k` be a field of transcendence degree `n ≥ 1`, `k` algebraically closed of characteristic
`0`, embedded in `W = k(w₁, …, w_n)` with `W` algebraic over `F` (a unirational field), and `(Λᵢ)` a
finite family whose quotients generate `F`. The main result, `exists_linearForms_no_cocycles`, gives
linear forms `ℓ₀, …, ℓ_{n+1}` in the `Λᵢ` such that

* at each valuation ring of `F` some `ℓ_s` divides all the `Λᵢ`: the open sets `ℓ_s ≠ 0` cover the
  projective model of `F`;
* if `α` is a Čech cocycle of degree `q ≥ 1` of functions and `β` one of degree `n - q` of `n`-forms,
  for these open sets, the product `α β` does not differ from the standard form
  `dlog(ℓ₁/ℓ₀) ∧ … ∧ dlog(ℓ_n/ℓ_{n-1})` by a coboundary.

By Serre duality this means that the cohomology of `𝒪` in degree `q` vanishes, if the projective
model is smooth.
-/

universe u

open MvPolynomial WithZero KaehlerDifferential

namespace SGA.SGA1.ExposeXI

section Skip

/-- The map `ℕ → ℕ` that omits `j`. -/
def skipIdx (j i : ℕ) : ℕ := if i < j then i else i + 1

lemma val_succAbove {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (j.succAbove i).val = skipIdx j.val i.val := by
  unfold skipIdx
  by_cases h : i.val < j.val
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ (by exact h), Fin.val_castSucc]
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h),
      Fin.val_succ]

/-- The index `m`, as an element of `Fin (n + 2)`. -/
def finIdx (n m : ℕ) : Fin (n + 2) := ⟨min m (n + 1), by omega⟩

lemma val_finIdx {n m : ℕ} (h : m ≤ n + 1) : (finIdx n m).val = m := by
  simp [finIdx, h]

end Skip

section Cech

variable {k F ι : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [Fintype ι] {n : ℕ}

/-- The Čech differential of a cochain on tuples, at one tuple. -/
def cechAt {G : Type*} [AddCommGroup G] {m : ℕ} {T : Type*} (f : (Fin m → T) → G)
    (x : Fin (m + 1) → T) : G :=
  ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • f (x ∘ i.succAbove)

omit [IsAlgClosed k] [CharZero k] in
/-- The elements of a chart ring have a value at a point where the linear forms do not vanish. -/
lemma exists_hasValueAt (φ : F →ₐ[k] RatN k n) {Λ : ι → F} {g : ι → PolN k n} {h : PolN k n}
    (hg : ∀ i, φ (Λ i) * algebraMap (PolN k n) (RatN k n) h = algebraMap (PolN k n) (RatN k n) (g i))
    {v : Fin n → k} (hh : aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) h ≠ 0)
    {C : Fin (n + 2) → ι → k}
    (hC : ∀ s, ∑ i, C s i * aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) (g i) ≠ 0)
    {I : Finset (Fin (n + 2))} {x : F} (hx : x ∈ chartRing Λ C I) :
    ∃ c, HasValueAt v (φ x) c := by
  have hh0 : algebraMap (PolN k n) (RatN k n) h ≠ 0 := by
    have : h ≠ 0 := by
      rintro rfl
      exact hh (map_zero _)
    simpa using this
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, -, i, rfl⟩ := hx
    set G : PolN k n := ∑ i, C s i • g i with hG
    have hGv : aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) G =
        ∑ i, C s i * aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) (g i) := by
      rw [hG, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hG0 : algebraMap (PolN k n) (RatN k n) G ≠ 0 := by
      have : G ≠ 0 := by
        intro h0
        apply hC s
        rw [← hGv, h0, map_zero]
      simpa using this
    have h1 : φ (linComb Λ (C s)) * algebraMap (PolN k n) (RatN k n) h =
        algebraMap (PolN k n) (RatN k n) G := by
      rw [linComb, map_sum, Finset.sum_mul, hG, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_mul_assoc, hg, Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) (g i) /
      aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) G, g i, G, ?_, ?_, ?_⟩
    · rw [hGv]
      exact hC s
    · have hl : φ (linComb Λ (C s)) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact hG0 h1.symm
      rw [map_div₀, ← h1, ← hg i]
      field_simp
    · rw [div_mul_cancel₀]
      rw [hGv]
      exact hC s
  | algebraMap a => exact ⟨a, by rw [AlgHom.commutes]; exact HasValueAt.const a⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add]; exact hc.add hd⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c * d, by rw [map_mul]; exact hc.mul hd⟩

/-- `x` is an image point of the parametrization: the statement for one set of data. -/
theorem false_of_cech (φ : F →ₐ[k] RatN k n)
    (halg : letI := φ.toRingHom.toAlgebra; Algebra.IsAlgebraic F (RatN k n))
    {Λ : ι → F} {g : ι → PolN k n} {h : PolN k n}
    (hg : ∀ i, φ (Λ i) * algebraMap (PolN k n) (RatN k n) h = algebraMap (PolN k n) (RatN k n) (g i))
    {v : Fin n → k} (hh : aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) h ≠ 0)
    {C : Fin (n + 2) → ι → k} {c : Fin (n + 2) → k}
    (hC : ∀ s, ∑ i, C s i * aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) (g i) ≠ 0)
    (hdata : letI := familyAlgebra φ
      SectionData (E := FamilyField k n) n Λ (familyMap φ v) (famParam k n) C c (chartRing Λ C))
    {q q' : ℕ} (hnq : n = (q + 1) + q') (α : (Fin (q + 2) → Fin (n + 2)) → F)
    (hα : ∀ x, α x ∈ chartRing Λ C (Finset.univ.image x))
    (hdα : ∀ x, cechAt α x = 0)
    (β : (Fin (q' + 1) → Fin (n + 2)) → ⋀[F]^n Ω[F⁄k])
    (hβ : ∀ x, β x ∈ regForms k n (chartRing Λ C (Finset.univ.image x)))
    (hdβ : ∀ x, cechAt β x = 0)
    (γ : (Fin n → Fin (n + 2)) → ⋀[F]^n Ω[F⁄k])
    (hγ : ∀ x, γ x ∈ regForms k n (chartRing Λ C (Finset.univ.image x)))
    (hrel : dlogForm (k := k) (linForms Λ C) =
      α (fun i ↦ finIdx n i) • β (fun i ↦ finIdx n (q + 1 + i)) +
        cechAt γ fun i : Fin (n + 1) ↦ finIdx n i) : False := by
  classical
  let _ := familyAlgebra φ
  have := familyAlgebra_isScalarTower φ
  have hreg_mono {I J : Finset (Fin (n + 2))} (hIJ : I ⊆ J) :
      regForms k n (chartRing Λ C I) ≤ regForms k n (chartRing Λ C J) := by
    refine AddSubgroup.closure_mono ?_
    rintro ω ⟨x, hx, z, hz, rfl⟩
    exact ⟨x, chartRing_mono hIJ hx, z, fun i ↦ chartRing_mono hIJ (hz i), rfl⟩
  have hreg_smul {I : Finset (Fin (n + 2))} (a : k) {ω : ⋀[F]^n Ω[F⁄k]}
      (hω : ω ∈ regForms k n (chartRing Λ C I)) :
      algebraMap k F a • ω ∈ regForms k n (chartRing Λ C I) := by
    induction hω using AddSubgroup.closure_induction with
    | mem ω hω =>
      obtain ⟨x, hx, z, hz, rfl⟩ := hω
      refine AddSubgroup.subset_closure ⟨algebraMap k F a * x, mul_mem
        (Subalgebra.algebraMap_mem _ _) hx, z, hz, ?_⟩
      rw [mul_smul]
    | zero => rw [smul_zero]; exact zero_mem _
    | add ω ω' _ _ h1 h2 => rw [smul_add]; exact add_mem h1 h2
    | neg ω _ h1 => rw [smul_neg]; exact neg_mem h1
  -- the values at the point
  choose e he using fun x ↦ exists_hasValueAt φ hg hh hC (hα x)
  have hde (x) : cechAt (T := Fin (n + 2)) e x = 0 := by
    -- the value of a sum is the sum of the values
    have hsum : ∀ t : Finset (Fin (q + 2 + 1)), HasValueAt v
        (∑ i ∈ t, (-1) ^ (i : ℕ) * φ (α (x ∘ i.succAbove)))
        (∑ i ∈ t, (-1) ^ (i : ℕ) * e (x ∘ i.succAbove)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using HasValueAt.const (v := v) (0 : k)
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        refine HasValueAt.add ?_ ih
        have h1 := HasValueAt.const (v := v) ((-1 : k) ^ (i : ℕ))
        rw [map_pow, map_neg, map_one] at h1
        exact h1.mul (he _)
    have h1 := hsum Finset.univ
    have h2 : ∑ i : Fin (q + 2 + 1), (-1) ^ (i : ℕ) * φ (α (x ∘ i.succAbove)) = 0 := by
      have := congrArg φ (hdα x)
      rw [cechAt, map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    rw [h2] at h1
    have h3 := h1.unique (by simpa using HasValueAt.const (v := v) (0 : k))
    rw [cechAt, ← h3]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul]
    push_cast
    rfl
  -- tuples of consecutive indices with one omitted
  let X (j : ℕ) : Fin (q + 2) → Fin (n + 2) := fun i ↦ finIdx n (skipIdx j i)
  let Y (j : ℕ) : Fin (q' + 1) → Fin (n + 2) := fun i ↦ finIdx n (q + 1 + skipIdx j i)
  let Y' (j : ℕ) : Fin (q' + 1) → Fin (n + 2) := fun i ↦ finIdx n (q + skipIdx j i)
  let Z (j : ℕ) : Fin n → Fin (n + 2) := fun i ↦ finIdx n (skipIdx j i)
  let κ (y : Fin (q + 1) → Fin (n + 2)) : k := e (Fin.cons (finIdx n 0) y)
  let K (j : ℕ) : Fin (q + 1) → Fin (n + 2) := fun i ↦ finIdx n (skipIdx j i)
  -- sums
  have hrange {G : Type u} [AddCommGroup G] {m : ℕ} (f : (Fin m → Fin (n + 2)) → G)
      (x : Fin (m + 1) → Fin (n + 2)) (x' : ℕ → Fin m → Fin (n + 2))
      (hx : ∀ i : Fin (m + 1), x ∘ i.succAbove = x' i) :
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i • f (x' i) = cechAt f x := by
    rw [Finset.sum_range, cechAt]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx]
  have hX (i : Fin (q + 2 + 1)) : (fun i : Fin (q + 2 + 1) ↦ finIdx n i) ∘ i.succAbove = X i := by
    funext l
    simp only [Function.comp_apply, X, val_succAbove]
  have hY (i : Fin (q' + 1 + 1)) :
      (fun i : Fin (q' + 1 + 1) ↦ finIdx n (q + 1 + i)) ∘ i.succAbove = Y i := by
    funext l
    simp only [Function.comp_apply, Y, val_succAbove]
  have hY' (i : Fin (q' + 1 + 1)) :
      (fun i : Fin (q' + 1 + 1) ↦ finIdx n (q + i)) ∘ i.succAbove = Y' i := by
    funext l
    simp only [Function.comp_apply, Y', val_succAbove]
  have hZ (i : Fin (n + 1)) : (fun i : Fin (n + 1) ↦ finIdx n i) ∘ i.succAbove = Z i := by
    funext l
    simp only [Function.comp_apply, Z, val_succAbove]
  have hK (i : Fin (q + 1 + 1)) : (fun i : Fin (q + 1 + 1) ↦ finIdx n i) ∘ i.succAbove = K i := by
    funext l
    simp only [Function.comp_apply, K, val_succAbove]
  -- the value on the first simplex is a coboundary of constants
  have hκ : e (fun i ↦ finIdx n i) =
      ∑ i ∈ Finset.range (q + 2), (-1 : ℤ) ^ i • κ (K i) := by
    have h1 := hde (Fin.cons (finIdx n 0) fun i : Fin (q + 2) ↦ finIdx n i)
    rw [cechAt, Fin.sum_univ_succ] at h1
    have h2 : (Fin.cons (finIdx n 0) fun i : Fin (q + 2) ↦ finIdx n i : Fin (q + 2 + 1) →
        Fin (n + 2)) ∘ (0 : Fin (q + 2 + 1)).succAbove = fun i : Fin (q + 2) ↦ finIdx n i := by
      funext l
      simp
    have h3 (i : Fin (q + 2)) : (Fin.cons (finIdx n 0) fun i : Fin (q + 2) ↦ finIdx n i :
        Fin (q + 2 + 1) → Fin (n + 2)) ∘ i.succ.succAbove =
        Fin.cons (finIdx n 0) (K i) := by
      funext l
      induction l using Fin.cases with
      | zero => simp
      | succ l =>
        rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
        change finIdx n (i.succAbove l) = _
        rw [val_succAbove]
    rw [h2] at h1
    simp only [Fin.val_zero, pow_zero, one_smul, h3, Fin.val_succ] at h1
    rw [eq_neg_of_add_eq_zero_left h1, ← Finset.sum_neg_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_smul, neg_neg]
  -- the sequences of the main computation
  let a (j : ℕ) : F := α (X j) - algebraMap k F (e (X j))
  let b (j : ℕ) : ⋀[F]^n Ω[F⁄k] := β (Y j)
  let Γ (j : ℕ) : ⋀[F]^n Ω[F⁄k] := γ (Z j) +
    if j ≤ q then algebraMap k F (κ (K j)) • β (Y (q' + 1))
    else algebraMap k F (κ (K (q + 1))) • β (Y' (j - q))
  -- supports
  have hsuppX (j : ℕ) (hj : j ≤ q + 2) : Finset.univ.image (X j) ⊆ frontSet n (q + 1) j := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have hi := i.2
    simp only [frontSet, Finset.mem_filter, Finset.mem_univ, true_and, X]
    have h1 : skipIdx j i ≤ q + 2 := by unfold skipIdx; split_ifs <;> omega
    have h2 : skipIdx j i ≠ j := by unfold skipIdx; split_ifs <;> omega
    rw [val_finIdx (by omega)]
    omega
  have hsuppY (j : ℕ) (hj : j ≤ q' + 1) : Finset.univ.image (Y j) ⊆ backSet n (q + 1) j := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have hi := i.2
    simp only [backSet, Finset.mem_filter, Finset.mem_univ, true_and, Y]
    have h1 : skipIdx j i ≤ q' + 1 := by unfold skipIdx; split_ifs <;> omega
    have h2 : skipIdx j i ≠ j := by unfold skipIdx; split_ifs <;> omega
    rw [val_finIdx (by omega)]
    omega
  have hsuppZ (j : ℕ) (hj : j ≤ n) : Finset.univ.image (Z j) ⊆ lowSet n j := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have hi := i.2
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Z]
    have h1 : skipIdx j i ≤ n := by unfold skipIdx; split_ifs <;> omega
    have h2 : skipIdx j i ≠ j := by unfold skipIdx; split_ifs <;> omega
    rw [val_finIdx (by omega)]
    omega
  have hsuppYl (j : ℕ) (hj : j ≤ q) : Finset.univ.image (Y (q' + 1)) ⊆ lowSet n j := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have hi := i.2
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Y]
    have h1 : skipIdx (q' + 1) i ≤ q' := by unfold skipIdx; split_ifs <;> omega
    rw [val_finIdx (by omega)]
    omega
  have hsuppY'l (j : ℕ) (hj : q < j) (hjn : j ≤ n) : Finset.univ.image (Y' (j - q)) ⊆ lowSet n j := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have hi := i.2
    simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Y']
    have h1 : skipIdx (j - q) i ≤ q' + 1 := by unfold skipIdx; split_ifs <;> omega
    have h2 : skipIdx (j - q) i ≠ j - q := by unfold skipIdx; split_ifs <;> omega
    rw [val_finIdx (by omega)]
    omega
  refine false_of_cocycles (q := q + 1) (q' := q') hdata (by omega) hnq a b Γ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `a` is a cocycle
    have h1 := hrange α (fun i : Fin (q + 2 + 1) ↦ finIdx n i) X hX
    have h2 := hrange e (fun i : Fin (q + 2 + 1) ↦ finIdx n i) X hX
    rw [hdα] at h1
    rw [hde] at h2
    have h3 := congrArg (algebraMap k F) h2
    rw [map_sum, map_zero] at h3
    have h4 : ∑ i ∈ Finset.range (q + 1 + 2), (-1 : F) ^ i * a i =
        ∑ i ∈ Finset.range (q + 2 + 1), (-1 : ℤ) ^ i • α (X i) -
          ∑ i ∈ Finset.range (q + 2 + 1), algebraMap k F ((-1 : ℤ) ^ i • e (X i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
      push_cast
      ring
    rw [h4, h1, h3, sub_zero]
  · -- `b` is a cocycle
    have h1 := hrange β (fun i : Fin (q' + 1 + 1) ↦ finIdx n (q + 1 + i)) Y hY
    rw [hdβ] at h1
    exact h1
  · intro i hi
    exact sub_mem (chartRing_mono (hsuppX i (by omega)) (hα _)) (Subalgebra.algebraMap_mem _ _)
  · intro i hi
    exact hreg_mono (hsuppY i hi) (hβ _)
  · intro i hi
    refine add_mem (hreg_mono (hsuppZ i hi) (hγ _)) ?_
    split_ifs with h1
    · exact hreg_smul _ (hreg_mono (hsuppYl i h1) (hβ _))
    · exact hreg_smul _ (hreg_mono (hsuppY'l i (by omega) hi) (hβ _))
  · -- the relation
    have hXl : X (q + 1 + 1) = fun i : Fin (q + 2) ↦ finIdx n i := by
      funext i
      have hi := i.2
      simp only [X, skipIdx]
      rw [ite_eq_left (by omega)]
    have hYl : Y (q' + 1) = fun i : Fin (q' + 1) ↦ finIdx n (q + 1 + i) := by
      funext i
      have hi := i.2
      simp only [Y, skipIdx]
      rw [ite_eq_left (by omega)]
    have hsumγ := hrange γ (fun i : Fin (n + 1) ↦ finIdx n i) Z hZ
    -- the part with the constants
    have hβ' := hrange β (fun i : Fin (q' + 1 + 1) ↦ finIdx n (q + i)) Y' hY'
    rw [hdβ, Finset.sum_range_succ'] at hβ'
    have hY'0 : Y' 0 = Y (q' + 1) := by
      funext i
      have hi := i.2
      simp only [Y', Y, skipIdx]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
    simp only [pow_zero, one_smul, hY'0] at hβ'
    have hconst : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i •
        (if i ≤ q then algebraMap k F (κ (K i)) • β (Y (q' + 1))
          else algebraMap k F (κ (K (q + 1))) • β (Y' (i - q))) =
        algebraMap k F (e (fun i ↦ finIdx n i)) • β (Y (q' + 1)) := by
      have e1 : n + 1 = (q + 1) + (q' + 1) := by omega
      rw [e1, Finset.sum_range_add]
      have h1 : ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ i •
          (if i ≤ q then algebraMap k F (κ (K i)) • β (Y (q' + 1))
            else algebraMap k F (κ (K (q + 1))) • β (Y' (i - q))) =
          (∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ i • algebraMap k F (κ (K i))) •
            β (Y (q' + 1)) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ite_eq_left (by have := Finset.mem_range.1 hi; omega), smul_assoc]
      have h2 : ∑ i ∈ Finset.range (q' + 1), (-1 : ℤ) ^ (q + 1 + i) •
          (if q + 1 + i ≤ q then algebraMap k F (κ (K (q + 1 + i))) • β (Y (q' + 1))
            else algebraMap k F (κ (K (q + 1))) • β (Y' (q + 1 + i - q))) =
          (-1 : ℤ) ^ q • algebraMap k F (κ (K (q + 1))) •
            ∑ i ∈ Finset.range (q' + 1), (-1 : ℤ) ^ (i + 1) • β (Y' (i + 1)) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ite_eq_right (by omega), show q + 1 + i - q = i + 1 by omega,
          show q + 1 + i = q + (i + 1) by omega, pow_add, mul_smul]
        congr 1
        exact smul_comm _ _ _
      rw [h1, h2, eq_neg_of_add_eq_zero_left hβ', hκ, map_sum, Finset.sum_range_succ _ (q + 1),
        add_smul]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).symm
      · rw [smul_neg, smul_neg, map_zsmul, smul_assoc, pow_succ, mul_neg_one, neg_smul]
    rw [hrel, ← hsumγ]
    simp only [Γ, smul_add, Finset.sum_add_distrib, hconst]
    change α _ • β _ + _ = (α (X (q + 1 + 1)) - algebraMap k F (e (X (q + 1 + 1)))) •
      β (Y (q' + 1)) + _
    rw [hXl, hYl, sub_smul]
    abel
  · -- the values at `T = 0`
    intro i _ w hw ht hF
    have hWle := valuation_rat_le_one_of_forall φ halg hF
    have hT := valuation_famT_lt_one (k := k) (n := n) (w := w) ht
    have h1 := valuation_scaling_sub_const_lt_one hWle hT (he (X i))
    have h2 : familyMap φ v (a i) = scaling v (φ (α (X i))) -
        algebraMap k (FamilyField k n) (e (X i)) := by
      change familyMap φ v (α (X i) - algebraMap k F (e (X i))) = _
      rw [map_sub, AlgHom.commutes]
      rfl
    rw [h2]
    exact h1

/-- A valuation ring of `F` is dominated by a valuation ring of an extension `E`. -/
lemma exists_valuationSubring_extension {E : Type u} [Field E] [Algebra F E]
    (O : ValuationSubring F) : ∃ V : ValuationSubring E, (∀ x ∈ O, algebraMap F E x ∈ V) ∧
      ∀ x : F, algebraMap F E x ∈ V → x ∈ O := by
  let e : O →+* E := (algebraMap F E).comp O.subtype
  have he : Function.Injective e := (algebraMap F E).injective.comp O.subtype_injective
  have hker : RingHom.ker e.rangeRestrict ≤ IsLocalRing.maximalIdeal O := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 : e x = 0 := congrArg Subtype.val hx
    rw [he (h1.trans (map_zero _).symm)]
    exact zero_mem _
  have hP : (Ideal.map e.rangeRestrict (IsLocalRing.maximalIdeal O)).IsPrime :=
    Ideal.map_isPrime_of_surjective e.rangeRestrict_surjective hker
  obtain ⟨V, hVR, hVP⟩ := exists_valuationSubring_of_prime e.range
    (Ideal.map e.rangeRestrict (IsLocalRing.maximalIdeal O))
  refine ⟨V, fun x hx ↦ hVR _ ⟨⟨x, hx⟩, rfl⟩, fun x hx ↦ ?_⟩
  by_contra hxO
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
  have hx0 : x ≠ 0 := fun h0 ↦ hxO (h0 ▸ zero_mem _)
  have hnu : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    refine (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ hxO ?_
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hu
    have hy' : x⁻¹ * (y : F) = 1 := congrArg Subtype.val hy
    rw [← inv_inv x, ← eq_inv_of_mul_eq_one_right hy']
    exact y.2
  have h1 : algebraMap F E x⁻¹ ∈ V.nonunits :=
    (hVP (e.rangeRestrict ⟨x⁻¹, hinv⟩)).1 (Ideal.mem_map_of_mem _ hnu)
  obtain ⟨h1V, h1m⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).1 h1
  refine (IsLocalRing.mem_maximalIdeal _).1 h1m
    (IsUnit.of_mul_eq_one (⟨algebraMap F E x, hx⟩ : V) (Subtype.ext ?_))
  change algebraMap F E x⁻¹ * algebraMap F E x = 1
  rw [← map_mul, inv_mul_cancel₀ hx0, map_one]

/-- **Cocycles on a unirational variety.** Let `F` be a unirational field of transcendence degree
`n ≥ 1`, and `(Λᵢ)` a finite family whose quotients generate `F`. There are linear forms
`ℓ₀, …, ℓ_{n+1}` in the `Λᵢ`, without common zero at the valuation rings of `F`, such that the
product of a Čech cocycle of functions of degree `q + 1 ≥ 1` and one of `n`-forms of degree
`n - q - 1` never differs from the standard form by a coboundary. -/
theorem exists_linearForms_no_cocycles (hn : 1 ≤ n) (φ : F →ₐ[k] RatN k n)
    (halg : letI := φ.toRingHom.toAlgebra; Algebra.IsAlgebraic F (RatN k n))
    (htr : Algebra.trdeg k F = n) {Λ : ι → F} (hΛ : ∃ i, Λ i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun p : ι × ι ↦ Λ p.1 / Λ p.2) = ⊤) :
    ∃ C : Fin (n + 2) → ι → k, (∀ s, linComb Λ (C s) ≠ 0) ∧
      (∀ O : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ O) →
        ∃ s, ∀ i, Λ i / linComb Λ (C s) ∈ O) ∧
      ∀ (q q' : ℕ), n = (q + 1) + q' → ∀ (α : (Fin (q + 2) → Fin (n + 2)) → F)
        (β : (Fin (q' + 1) → Fin (n + 2)) → ⋀[F]^n Ω[F⁄k])
        (γ : (Fin n → Fin (n + 2)) → ⋀[F]^n Ω[F⁄k]),
        (∀ x, α x ∈ chartRing Λ C (Finset.univ.image x)) → (∀ x, cechAt α x = 0) →
        (∀ x, β x ∈ regForms k n (chartRing Λ C (Finset.univ.image x))) →
        (∀ x, cechAt β x = 0) →
        (∀ x, γ x ∈ regForms k n (chartRing Λ C (Finset.univ.image x))) →
        dlogForm (k := k) (linForms Λ C) ≠
          α (fun i ↦ finIdx n i) • β (fun i ↦ finIdx n (q + 1 + i)) +
            cechAt γ fun i : Fin (n + 1) ↦ finIdx n i := by
  classical
  -- a common denominator
  obtain ⟨⟨h, hh⟩, hden⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (PolN k n))
    Finset.univ fun i ↦ φ (Λ i)
  choose g hg' using fun i ↦ hden i (Finset.mem_univ i)
  have hg (i : ι) : φ (Λ i) * algebraMap (PolN k n) (RatN k n) h =
      algebraMap (PolN k n) (RatN k n) (g i) := by
    rw [hg' i, Algebra.smul_def, mul_comm]
  have hh0 : h ≠ 0 := nonZeroDivisors.ne_zero hh
  obtain ⟨i₀, hi₀⟩ := hΛ
  have hgi₀ : g i₀ ≠ 0 := by
    intro h0
    have h1 := hg i₀
    rw [h0, map_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hi₀ (by simpa using h1)
    · exact hh0 (by simpa using h1)
  -- a point where the denominator and one numerator do not vanish
  obtain ⟨v', hv'⟩ : ∃ v' : ULift.{u} (Fin n) → k, MvPolynomial.eval v' (h * g i₀) ≠ 0 := by
    by_contra! hall
    exact mul_ne_zero hh0 hgi₀ (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  let v (j : Fin n) : k := v' (ULift.up j)
  have hev (p : PolN k n) : aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) p =
      MvPolynomial.eval v' p := by
    rw [MvPolynomial.aeval_eq_eval]
  rw [map_mul] at hv'
  have hvh : aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) h ≠ 0 := by
    rw [hev]
    exact left_ne_zero_of_mul hv'
  have hvg : ∃ i, aeval (fun j : ULift.{u} (Fin n) ↦ v j.down) (g i) ≠ 0 := by
    refine ⟨i₀, ?_⟩
    rw [hev]
    exact right_ne_zero_of_mul hv'
  obtain ⟨C, c, hdata, hC⟩ := exists_sectionData φ halg htr hgen hg hvh hvg
  let _ := familyAlgebra φ
  have := familyAlgebra_isScalarTower φ
  refine ⟨C, hdata.ne_zero, fun O hO ↦ ?_, fun q q' hnq α β γ hα hdα hβ hdβ hγ hrel ↦
    false_of_cech φ halg hg hvh hC hdata hnq α hα hdα β hβ hdβ γ hγ hrel⟩
  -- the covering
  obtain ⟨V, hV, hV'⟩ := exists_valuationSubring_extension (E := FamilyField k n) O
  obtain ⟨s, hs⟩ := hdata.general.exists_isGood V fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F (FamilyField k n)]
    exact hV _ (hO a)
  refine ⟨s, fun i ↦ hV' _ ?_⟩
  have h1 := hs.2.2.2.1 i
  rwa [linComb_algebraMap, ← map_div₀] at h1

end Cech

end SGA.SGA1.ExposeXI
