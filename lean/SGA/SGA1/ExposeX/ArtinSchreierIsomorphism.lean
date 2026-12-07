/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.ArtinSchreier

/-!
# SGA 1, X.1.10: which Artin–Schreier coverings of the line are isomorphic

X.1.10 says that the coverings `x^p - x = s t` of the line `Spec k[t]`, for `s ∈ k`, are pairwise
non-isomorphic. Here is the exact rule, over any field `k` of characteristic `p`
(`nonempty_algEquiv_artinSchreierCovering_iff`): the coverings `x^p - x = c t` and `x^p - x = c' t`
are isomorphic over `k[t]` if and only if `c' = j c` for some `j ≠ 0` of the prime field
(`j ^ p = j`). So SGA's claim holds for `p = 2` (`artinSchreierCovering_pairwise_of_two`), and it
fails for every odd `p`: `c` and `-c` give the same covering (`algEquivNeg`).

The proof: for `c ≠ 0`, the covering `x^p - x = c t` is the line `Spec k[x]`, with
`t = c⁻¹ (x^p - x)` (`coveringEquivLine`). An isomorphism of two such coverings is then a
substitution `x ↦ y(x)` with `y^p - y = (c / c') (x^p - x)`. Comparing degrees gives `y = α x + β`,
and comparing coefficients gives `α = c / c'` and `α ^ p = α`.
-/

open Polynomial

namespace SGA.SGA1.ExposeX

variable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] [CharP k p] in
lemma root_pow_sub_root (c : k) :
    AdjoinRoot.root (artinSchreier k[X] p (C c * X)) ^ p -
      AdjoinRoot.root (artinSchreier k[X] p (C c * X)) =
        AdjoinRoot.of (artinSchreier k[X] p (C c * X)) (C c * X) := by
  have := AdjoinRoot.eval₂_root (artinSchreier k[X] p (C c * X))
  simp only [artinSchreier, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at this
  exact sub_eq_zero.mp this

omit [Fact p.Prime] [CharP k p] in
/-- If `u ^ p = u` and `u c' = c`, then `x ↦ u x` maps a root of `x^p - x = c t` to a root of
`x^p - x = c' t`. -/
lemma aeval_scale_root {c c' u : k} (hu : u ^ p = u) (h : u * c' = c) :
    aeval (algebraMap k[X] (artinSchreierCovering k p c') (C u) *
      AdjoinRoot.root (artinSchreier k[X] p (C c' * X))) (artinSchreier k[X] p (C c * X)) = 0 := by
  simp only [artinSchreier, map_sub, map_pow, aeval_X, aeval_C, AdjoinRoot.algebraMap_eq]
  rw [mul_pow, ← map_pow, ← C_pow, hu, ← mul_sub, root_pow_sub_root, ← map_mul, ← map_sub]
  rw [show C u * (C c' * X) - C c * X = 0 by rw [← mul_assoc, ← C_mul, h, sub_self]]
  exact map_zero _

/-- The map `x ↦ u x` from the covering `x^p - x = c t` to the covering `x^p - x = c' t`, if
`u ^ p = u` and `u c' = c`. -/
noncomputable def scaleHom {c c' u : k} (hu : u ^ p = u) (h : u * c' = c) :
    artinSchreierCovering k p c →ₐ[k[X]] artinSchreierCovering k p c' :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) _
    (by rw [← aeval_scale_root k p hu h, aeval_def]; rfl)

omit [Fact p.Prime] [CharP k p] in
lemma scaleHom_root {c c' u : k} (hu : u ^ p = u) (h : u * c' = c) :
    scaleHom k p hu h (AdjoinRoot.root _) =
      algebraMap k[X] (artinSchreierCovering k p c') (C u) * AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

omit [Fact p.Prime] [CharP k p] in
lemma scaleHom_comp_scaleHom {c c' u v : k} (hu : u ^ p = u) (hv : v ^ p = v)
    (h : u * c' = c) (h' : v * c = c') (huv : u * v = 1) :
    (scaleHom k p hv h').comp (scaleHom k p hu h) = AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, scaleHom_root, map_mul, AlgHom.commutes, scaleHom_root, ← mul_assoc,
    ← map_mul, ← C_mul, huv, C_1, map_one, one_mul, AlgHom.id_apply]

/-- The members `c` and `j c` of the family are isomorphic, if `j ≠ 0` is in the prime field:
`x ↦ j⁻¹ x`. -/
noncomputable def algEquivMul {j : k} (hj : j ≠ 0) (hjp : j ^ p = j) (c : k) :
    artinSchreierCovering k p c ≃ₐ[k[X]] artinSchreierCovering k p (j * c) :=
  have hinv : j⁻¹ ^ p = j⁻¹ := by rw [inv_pow, hjp]
  have h : j⁻¹ * (j * c) = c := by rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
  AlgEquiv.ofAlgHom (scaleHom k p hinv h) (scaleHom k p hjp rfl)
    (scaleHom_comp_scaleHom k p hjp hinv rfl h (mul_inv_cancel₀ hj))
    (scaleHom_comp_scaleHom k p hinv hjp h rfl (inv_mul_cancel₀ hj))

/-- The map `k[t] → k[x]`, `t ↦ c⁻¹ (x^p - x)`. -/
noncomputable def artinSchreierLineMap (c : k) : k[X] →+* k[X] :=
  (aeval (C c⁻¹ * (X ^ p - X) : k[X])).toRingHom

omit [Fact p.Prime] [CharP k p] in
@[simp] lemma artinSchreierLineMap_C (c a : k) : artinSchreierLineMap k p c (C a) = C a := by
  simp [artinSchreierLineMap]

omit [Fact p.Prime] [CharP k p] in
@[simp] lemma artinSchreierLineMap_X (c : k) :
    artinSchreierLineMap k p c X = C c⁻¹ * (X ^ p - X) := by
  simp [artinSchreierLineMap]

/-- For `c ≠ 0`, the map from the covering `x^p - x = c t` to the line `Spec k[x]`. -/
noncomputable def coveringToLine {c : k} (hc : c ≠ 0) : artinSchreierCovering k p c →+* k[X] :=
  AdjoinRoot.lift (artinSchreierLineMap k p c) X (by
    simp only [artinSchreier, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    rw [map_mul, artinSchreierLineMap_C, artinSchreierLineMap_X, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hc, C_1, one_mul, sub_self])

/-- The map from the line `Spec k[x]` to the covering `x^p - x = c t`: `x ↦ x`. -/
noncomputable def lineToCovering (c : k) : k[X] →+* artinSchreierCovering k p c :=
  (aeval (AdjoinRoot.root (artinSchreier k[X] p (C c * X)))).toRingHom

omit [Fact p.Prime] [CharP k p] in
lemma lineToCovering_C (c a : k) :
    lineToCovering k p c (C a) = AdjoinRoot.of (artinSchreier k[X] p (C c * X)) (C a) := by
  simp [lineToCovering, AdjoinRoot.algebraMap_eq']

omit [Fact p.Prime] [CharP k p] in
lemma coveringToLine_of {c : k} (hc : c ≠ 0) (q : k[X]) :
    coveringToLine k p hc (AdjoinRoot.of _ q) = artinSchreierLineMap k p c q :=
  AdjoinRoot.lift_of _

omit [Fact p.Prime] [CharP k p] in
lemma coveringToLine_comp_lineToCovering {c : k} (hc : c ≠ 0) :
    (coveringToLine k p hc).comp (lineToCovering k p c) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [lineToCovering_C, coveringToLine_of]
  · simp [lineToCovering, coveringToLine]

omit [Fact p.Prime] [CharP k p] in
lemma lineToCovering_artinSchreierLineMap {c : k} (hc : c ≠ 0) (q : k[X]) :
    lineToCovering k p c (artinSchreierLineMap k p c q) = AdjoinRoot.of _ q := by
  have : (lineToCovering k p c).comp (artinSchreierLineMap k p c) = AdjoinRoot.of _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [lineToCovering_C]
    · have h := root_pow_sub_root k p c
      simp only [RingHom.comp_apply, artinSchreierLineMap_X, map_mul, map_sub, map_pow,
        lineToCovering_C]
      rw [show lineToCovering k p c X = AdjoinRoot.root _ by simp [lineToCovering], h,
        ← map_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  exact congr($this q)

omit [Fact p.Prime] [CharP k p] in
lemma lineToCovering_comp_coveringToLine {c : k} (hc : c ≠ 0) :
    (lineToCovering k p c).comp (coveringToLine k p hc) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun q ↦ ?_
    simp only [RingHom.comp_apply, coveringToLine_of, RingHom.id_apply]
    exact lineToCovering_artinSchreierLineMap k p hc q
  · simp [lineToCovering, coveringToLine]

/-- For `c ≠ 0`, the covering `x^p - x = c t` is the line `Spec k[x]`, with `t = c⁻¹ (x^p - x)`. -/
noncomputable def coveringEquivLine {c : k} (hc : c ≠ 0) : artinSchreierCovering k p c ≃+* k[X] :=
  RingEquiv.ofRingHom (coveringToLine k p hc) (lineToCovering k p c)
    (coveringToLine_comp_lineToCovering k p hc) (lineToCovering_comp_coveringToLine k p hc)

omit [Fact p.Prime] [CharP k p] in
theorem isDomain_artinSchreierCovering {c : k} (hc : c ≠ 0) :
    IsDomain (artinSchreierCovering k p c) :=
  (coveringEquivLine k p hc).toMulEquiv.isDomain

omit [CharP k p] in
lemma natDegree_X_pow_sub_X : (X ^ p - X : k[X]).natDegree = p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp]

/-- In characteristic `p`, if `y ^ p - y = d (x ^ p - x)` in `k[x]` with `d ≠ 0`, then `d` is in the
prime field: `d ^ p = d`. -/
theorem pow_eq_self_of_sub_eq {y : k[X]} {d : k} (hd : d ≠ 0)
    (h : y ^ p - y = C d * (X ^ p - X)) : d ^ p = d := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hR : (C d * (X ^ p - X)).natDegree = p := by
    rw [natDegree_C_mul hd, natDegree_X_pow_sub_X]
  have hy1 : y.natDegree = 1 := by
    rcases Nat.eq_zero_or_pos y.natDegree with h0 | hpos
    · exfalso
      rw [eq_C_of_natDegree_eq_zero h0, ← C_pow, ← C_sub] at h
      have := congr_arg natDegree h
      rw [natDegree_C, hR] at this
      omega
    · have hpow : (y ^ p).natDegree = p * y.natDegree := natDegree_pow y p
      have hlt : y.natDegree < (y ^ p).natDegree := by
        rw [hpow]
        nlinarith
      have := natDegree_sub_eq_left_of_natDegree_lt hlt
      rw [h, hR, hpow] at this
      have h' : p * y.natDegree = p * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have hy : y = C (y.coeff 1) * X + C (y.coeff 0) := eq_X_add_C_of_natDegree_le_one hy1.le
  have hyp : y.coeff p = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hpow : y ^ p = C (y.coeff 1 ^ p) * X ^ p + C (y.coeff 0 ^ p) := by
    conv_lhs => rw [hy]
    rw [add_pow_char, mul_pow, C_pow, C_pow]
  have h1 := congr_arg (coeff · 1) h
  have h2 := congr_arg (coeff · p) h
  have h1p : (1 : ℕ) ≠ p := by omega
  have hp0 : p ≠ 0 := by omega
  simp only [coeff_sub, hpow, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at h1 h2
  simp only [h1p, ↓reduceIte, mul_zero, one_ne_zero, add_zero, zero_sub, mul_neg, mul_one,
    neg_inj] at h1
  simp only [↓reduceIte, mul_one, hp0, add_zero, hyp, sub_zero, h1p] at h2
  have hα : y.coeff 1 = d := h1
  rw [← hα] at h2 ⊢
  simpa using h2

/-- X.1.10, the exact rule: over a field `k` of characteristic `p`, the coverings
`x^p - x = c t` and `x^p - x = c' t` of the line `Spec k[t]` are isomorphic if and only if
`c' = j c` for some `j ≠ 0` of the prime field `𝔽_p` (`j ^ p = j`). SGA says that they are
pairwise non-isomorphic; this is true for `p = 2` only. SGA takes `k` algebraically closed. -/
theorem nonempty_algEquiv_artinSchreierCovering_iff (c c' : k) :
    Nonempty (artinSchreierCovering k p c ≃ₐ[k[X]] artinSchreierCovering k p c') ↔
      ∃ j : k, j ≠ 0 ∧ j ^ p = j ∧ c' = j * c := by
  constructor
  · rintro ⟨e⟩
    by_cases hc : c = 0
    · by_cases hc' : c' = 0
      · exact ⟨1, one_ne_zero, one_pow p, by rw [hc, hc', mul_zero]⟩
      · exfalso
        have := isDomain_artinSchreierCovering k p hc'
        subst hc
        exact not_isDomain_artinSchreierCovering_zero k p
          (e.toRingEquiv.injective.isDomain e.toRingEquiv.toRingHom)
    by_cases hc' : c' = 0
    · exfalso
      have := isDomain_artinSchreierCovering k p hc
      subst hc'
      exact not_isDomain_artinSchreierCovering_zero k p
        (e.symm.toRingEquiv.injective.isDomain e.symm.toRingEquiv.toRingHom)
    -- the substitution `θ : k[x] → k[x]` given by `e`
    let θ : k[X] →+* k[X] :=
      (coveringToLine k p hc').comp (e.toRingEquiv.toRingHom.comp (lineToCovering k p c))
    have he (q : k[X]) : e (AdjoinRoot.of _ q) = AdjoinRoot.of _ q := by
      rw [show AdjoinRoot.of (artinSchreier k[X] p (C c * X)) q = algebraMap k[X] _ q from rfl,
        AlgEquiv.commutes]
      rfl
    have hθ (q : k[X]) : θ (artinSchreierLineMap k p c q) = artinSchreierLineMap k p c' q := by
      simp only [θ, RingHom.comp_apply, lineToCovering_artinSchreierLineMap k p hc,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, he,
        coveringToLine_of]
    have hθC (a : k) : θ (C a) = C a := by
      calc θ (C a) = θ (artinSchreierLineMap k p c (C a)) := by rw [artinSchreierLineMap_C]
        _ = C a := by rw [hθ, artinSchreierLineMap_C]
    have key := hθ X
    rw [artinSchreierLineMap_X, artinSchreierLineMap_X, map_mul, hθC, map_sub, map_pow] at key
    have h : θ X ^ p - θ X = C (c * c'⁻¹) * (X ^ p - X) := by
      have := congr_arg (C c * ·) key
      simp only [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul] at this
      rw [this, mul_comm c]
    have hd : c * c'⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hc')
    have hdp := pow_eq_self_of_sub_eq k p hd h
    refine ⟨(c * c'⁻¹)⁻¹, inv_ne_zero hd, by rw [inv_pow, hdp], ?_⟩
    rw [mul_inv, inv_inv, mul_comm c⁻¹ c', mul_assoc, inv_mul_cancel₀ hc, mul_one]
  · rintro ⟨j, hj, hjp, rfl⟩
    exact ⟨algEquivMul k p hj hjp c⟩

/-- X.1.10 for `p = 2`: as SGA says, the coverings `x^2 - x = c t` of the line `Spec k[t]` are
pairwise non-isomorphic. -/
theorem artinSchreierCovering_pairwise_of_two [CharP k 2] [Fact (Nat.Prime 2)] {c c' : k}
    (h : c ≠ c') : IsEmpty (artinSchreierCovering k 2 c ≃ₐ[k[X]] artinSchreierCovering k 2 c') := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨j, hj, hjp, rfl⟩ := (nonempty_algEquiv_artinSchreierCovering_iff k 2 c c').mp ⟨e⟩
  have hj1 : j = 1 := by
    have : j * (j - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hjp, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hj
    · exact sub_eq_zero.mp h1
  exact h (by rw [hj1, one_mul])

end SGA.SGA1.ExposeX
